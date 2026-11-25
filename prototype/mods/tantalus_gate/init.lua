-- TANTALUS Sigma-gate for Luanti (prototype).
--
-- The gate sits at the engine's write paths and admits a write only when it
-- keeps the economy's provenance invariants:
--   provenance(node)   a value node (one that drops itself as an item, e.g. a
--                      chest) may appear at a position only by changing state
--                      within its own family (closed <-> open) or by an item
--                      placement that consumes the item;
--   provenance(ghost)  stacks in configuration lists (filter slots holding
--                      ghost copies) carry no ledger entry and may not leave
--                      them as real items.
-- A rejected write is not performed; the gate records the violated
-- constraint and flags the acting account. The acting account follows the
-- request scope across deferred callbacks (core.after), as rho does in the
-- paper's model.

tantalus = {
  enabled = true,
  actor = nil,          -- account whose request is executing
  placing = 0,          -- >0 inside an item placement (consumes the item)
  admin = 0,            -- >0 inside ledgered operator grants (fixtures)
  rejects = {},
  flagged = {},
  checks = 0,
  check_us = 0,
}

local function read_conf()
  local f = io.open(core.get_worldpath() .. "/tantalus.conf", "r")
  if not f then return end
  for line in f:lines() do
    local k, v = line:match("^(%S+)%s*=%s*(%S+)")
    if k == "gate" then tantalus.enabled = (v == "on") end
  end
  f:close()
end
read_conf()

-- value-node families: every member drops the same item
local FAMILY = {
  ["default:chest"] = "chest", ["default:chest_open"] = "chest",
  ["default:chest_locked"] = "chest_locked", ["default:chest_locked_open"] = "chest_locked",
}
tantalus.FAMILY = FAMILY

-- configuration (ghost) lists: their stacks are copies, not owned items
local function is_ghost_list(listname)
  return listname ~= nil and listname:match("^line%d$") ~= nil
end
tantalus.is_ghost_list = is_ghost_list

local function reject(constraint, detail)
  local who = tantalus.actor or "?"
  table.insert(tantalus.rejects, {constraint = constraint, actor = who, detail = detail})
  tantalus.flagged[who] = true
  core.log("action", "[tantalus] REJECT " .. constraint .. " by " .. who .. " " .. (detail or ""))
end

-- ---------------------------------------------------------------- scope
local real_after = core.after
core.after = function(t, f, ...)
  local actor = tantalus.actor
  return real_after(t, function(...)
    local prev = tantalus.actor
    tantalus.actor = actor
    local ok, err = pcall(f, ...)
    tantalus.actor = prev
    if not ok then error(err, 0) end
  end, ...)
end

-- ---------------------------------------------------------------- node writes
-- Conservation of value nodes: within one server step, a value node of a
-- family may appear at a position only where one of that family left a
-- position (a move, e.g. a piston push), by a state change inside the family
-- (closed <-> open), or by an item placement that consumes the item.
local credit = {}  -- family -> nodes of that family removed this step and not yet re-placed
core.register_globalstep(function() credit = {} end)

local function node_write_ok(pos, newname)
  if not tantalus.enabled then return true end
  local t0 = core.get_us_time()
  local cur = core.get_node(pos).name
  local fam_new, fam_cur = FAMILY[newname], FAMILY[cur]
  local ok = true
  if fam_cur and fam_new ~= fam_cur then
    credit[fam_cur] = (credit[fam_cur] or 0) + 1  -- a value node leaves this position
  end
  if fam_new and fam_cur ~= fam_new and tantalus.admin == 0 and tantalus.placing == 0 then
    if (credit[fam_new] or 0) > 0 then
      credit[fam_new] = credit[fam_new] - 1        -- the same node arrives elsewhere
    else
      ok = false
      reject("provenance(node)", newname .. " over " .. cur .. " at " .. core.pos_to_string(pos))
    end
  end
  tantalus.checks = tantalus.checks + 1
  tantalus.check_us = tantalus.check_us + (core.get_us_time() - t0)
  return ok
end

for _, fname in ipairs({"swap_node", "set_node", "add_node"}) do
  local real = core[fname]
  core[fname] = function(pos, node, ...)
    if not node_write_ok(pos, node.name) then return end
    return real(pos, node, ...)
  end
end
local real_remove = core.remove_node
core.remove_node = function(pos, ...)
  node_write_ok(pos, "air")
  return real_remove(pos, ...)
end

local real_place = core.item_place_node
core.item_place_node = function(...)
  tantalus.placing = tantalus.placing + 1
  local r = {pcall(real_place, ...)}
  tantalus.placing = tantalus.placing - 1
  if not r[1] then error(r[2], 0) end
  return unpack(r, 2)
end

-- ---------------------------------------------------------------- inventory takes
-- Wrap every node's allow_metadata_inventory_take / _move, so every
-- player-initiated move out of a node inventory passes the gate.
core.register_on_mods_loaded(function()
  for name, def in pairs(core.registered_nodes) do
    local take, move = def.allow_metadata_inventory_take, def.allow_metadata_inventory_move
    core.override_item(name, {
      allow_metadata_inventory_take = function(pos, listname, index, stack, player)
        local n = take and take(pos, listname, index, stack, player) or stack:get_count()
        if tantalus.enabled and n > 0 then
          local t0 = core.get_us_time()
          tantalus.checks = tantalus.checks + 1
          if is_ghost_list(listname) then
            reject("provenance(ghost)", stack:get_name() .. " from " .. listname .. " of " .. name)
            -- with a shadow world the account is contained and the take is
            -- admitted in S only (deceptive repair); otherwise it is refused
            local contained = tshadow and tshadow.on_reject(tantalus.actor, player and player:get_inventory())
            if not contained then n = 0 end
          end
          tantalus.check_us = tantalus.check_us + (core.get_us_time() - t0)
        end
        return n
      end,
      allow_metadata_inventory_move = function(pos, from_list, from_index, to_list, to_index, count, player)
        local n = move and move(pos, from_list, from_index, to_list, to_index, count, player) or count
        if tantalus.enabled and n > 0 and is_ghost_list(from_list) and not is_ghost_list(to_list) then
          reject("provenance(ghost)", from_list .. " -> " .. to_list .. " of " .. name)
          n = 0
        end
        return n
      end,
    })
  end
end)
