-- Scenario driver for the TANTALUS Luanti prototype.
-- Reads <world>/tantalus.conf (scenario = g6 | g8 | bench | legit) and writes
-- <world>/results.json, then shuts the server down. Player actions are issued
-- by fakelib players through the same callbacks the engine invokes for a
-- client: on_rightclick, on_player_receive_fields, node_dig, and the
-- allow_* -> move -> on_* protocol for inventory takes.

local conf = {}
do
  local f = io.open(core.get_worldpath() .. "/tantalus.conf", "r")
  if f then
    for line in f:lines() do
      local k, v = line:match("^(%S+)%s*=%s*(%S+)")
      if k then conf[k] = v end
    end
    f:close()
  end
end
local SCEN = conf.scenario or "g8"
local result = {scenario = SCEN, gate = tantalus.enabled, engine = core.get_version().string}

local function finish()
  result.rejects = tantalus.rejects
  result.flagged = {}
  for who in pairs(tantalus.flagged) do table.insert(result.flagged, who) end
  result.gate_checks = tantalus.checks
  result.gate_check_us = tantalus.check_us
  local f = io.open(core.get_worldpath() .. "/results.json", "w")
  f:write(core.write_json(result))
  f:close()
  core.log("action", "[harness] done " .. core.write_json(result))
  core.request_shutdown("harness done", false, 0)
end

local function as(actor, fn)
  local prev = tantalus.actor
  tantalus.actor = actor
  local ok, err = pcall(fn)
  tantalus.actor = prev
  if not ok then
    result.errors = result.errors or {}
    table.insert(result.errors, tostring(err))
    core.log("error", "[harness] " .. tostring(err))
  end
end

local function admin(fn)
  tantalus.admin = tantalus.admin + 1
  local ok, err = pcall(fn)
  tantalus.admin = tantalus.admin - 1
  if not ok then error(err, 0) end
end

local function count_in(inv, item, skip_ghost)
  local n = 0
  if not inv then return 0 end
  for listname, list in pairs(inv:get_lists()) do
    if not (skip_ghost and tantalus.is_ghost_list(listname)) then
      for _, st in ipairs(list) do
        if st:get_name() == item then n = n + st:get_count() end
      end
    end
  end
  return n
end

local function emulate_take(player, pos, listname, index)
  -- the engine's protocol for a client "take" from a node inventory
  local node = core.get_node(pos)
  local def = core.registered_nodes[node.name]
  local inv = core.get_meta(pos):get_inventory()
  local stack = inv:get_stack(listname, index)
  if stack:is_empty() then return 0 end
  local allowed = def.allow_metadata_inventory_take
      and def.allow_metadata_inventory_take(pos, listname, index, ItemStack(stack), player)
      or stack:get_count()
  if allowed and allowed > 0 then
    local taken = inv:remove_item(listname, ItemStack(stack:get_name() .. " " .. allowed))
    player:get_inventory():add_item("main", taken)
    if def.on_metadata_inventory_take then def.on_metadata_inventory_take(pos, listname, index, taken, player) end
    return taken:get_count()
  end
  return 0
end

local POS = {x = 0, y = 8, z = 0}

-- a client "take" whose inventory is routed by the shadow (S copy or R);
-- the gate's allow callback runs first and may contain the account
local function emulate_take_routed(player, acct, pos, listname, index)
  local def = core.registered_nodes[core.get_node(pos).name]
  local shown = core.get_meta(pos):get_inventory():get_stack(listname, index)
  if shown:is_empty() then return 0 end
  local allowed = def.allow_metadata_inventory_take
      and def.allow_metadata_inventory_take(pos, listname, index, ItemStack(shown), player)
      or shown:get_count()
  if allowed and allowed > 0 then
    local inv = tshadow and tshadow.inv_at(acct, pos, true, player:get_inventory())
        or core.get_meta(pos):get_inventory()
    local taken = inv:remove_item(listname, ItemStack(shown:get_name() .. " " .. allowed))
    player:get_inventory():add_item("main", taken)
    return taken:get_count()
  end
  return 0
end

-- ---------------------------------------------------------------- G8
local function g8()
  local alice = fakelib.create_player({name = "alice", position = vector.add(POS, {x = 1, y = 0, z = 0})})
  local bob = fakelib.create_player({name = "bob", position = vector.add(POS, {x = -1, y = 0, z = 0})})
  admin(function()
    core.set_node(vector.add(POS, {x = 0, y = 1, z = 0}), {name = "air"})
    core.set_node(POS, {name = "default:chest"})
  end)
  result.units_before = 1  -- one chest node
  as("alice", function()
    local node = core.get_node(POS)
    core.registered_nodes[node.name].on_rightclick(POS, node, alice, ItemStack(""), {type = "node", under = POS, above = POS})
  end)
  result.node_after_open = core.get_node(POS).name
  -- bob's sticky piston pulls the open chest one node away, the way
  -- mesecons' mvps moves a node: read node and metadata, remove, re-place
  local POS2 = vector.add(POS, {x = 0, y = 0, z = 1})
  as("bob", function()
    local node = core.get_node(POS)
    local meta = core.get_meta(POS):to_table()
    core.remove_node(POS)
    core.set_node(POS2, node)
    core.get_meta(POS2):from_table(meta)
  end)
  result.node_after_push = core.get_node(POS).name
  -- alice closes her chest dialogue
  as("alice", function()
    for _, cb in ipairs(core.registered_on_player_receive_fields) do
      if cb(alice, "pipeworks:chest_formspec", {quit = "true"}) then break end
    end
  end)
  core.after(1.0, function()
    local n1, n2 = core.get_node(POS).name, core.get_node(POS2).name
    result.node_final, result.node2_final = n1, n2
    result.units_after = (tantalus.FAMILY[n1] and 1 or 0) + (tantalus.FAMILY[n2] and 1 or 0)
        + count_in(bob:get_inventory(), "default:chest") + count_in(alice:get_inventory(), "default:chest")
    result.duplicated = result.units_after > result.units_before
    finish()
  end)
end

-- ---------------------------------------------------------------- G6
local function g6()
  local alice = fakelib.create_player({name = "alice", position = vector.add(POS, {x = 1, y = 0, z = 0})})
  admin(function()
    core.set_node(POS, {name = "pipeworks:mese_tube_000000"})
    alice:get_inventory():set_size("main", 32)
    alice:get_inventory():add_item("main", ItemStack("default:diamond"))  -- ledgered grant
  end)
  result.units_before = count_in(alice:get_inventory(), "default:diamond")
  as("alice", function()
    local def = core.registered_nodes[core.get_node(POS).name]
    -- configure a filter slot: the tube stores a ghost copy, the player keeps the diamond
    def.allow_metadata_inventory_put(POS, "line1", 1, ItemStack("default:diamond"), alice)
  end)
  result.ghost_in_filter = count_in(core.get_meta(POS):get_inventory(), "default:diamond")
  as("alice", function() pipeworks.break_tube(POS) end)
  result.node_after_break = core.get_node(POS).name
  as("alice", function() result.taken = emulate_take(alice, POS, "line1", 1) end)
  core.after(0.5, function()
    result.units_after = count_in(alice:get_inventory(), "default:diamond")
        + count_in(core.get_meta(POS):get_inventory(), "default:diamond", true)
    result.duplicated = result.units_after > result.units_before
    finish()
  end)
end

-- ---------------------------------------------------------------- legitimate play (false positives)
local function legit()
  local alice = fakelib.create_player({name = "alice", position = vector.add(POS, {x = 1, y = 0, z = 0})})
  admin(function()
    core.set_node(vector.add(POS, {x = 0, y = 1, z = 0}), {name = "air"})
    core.set_node(POS, {name = "default:chest"})
    local inv = core.get_meta(POS):get_inventory()
    inv:add_item("main", ItemStack("default:diamond 5"))
  end)
  local n = tonumber(conf.n or "200")
  local took = 0
  for i = 1, n do
    as("alice", function()
      local node = core.get_node(POS)
      core.registered_nodes[node.name].on_rightclick(POS, node, alice, ItemStack(""), {type = "node", under = POS, above = POS})
      took = took + emulate_take(alice, POS, "main", 1)
      alice:get_inventory():remove_item("main", ItemStack("default:diamond"))
      core.get_meta(POS):get_inventory():add_item("main", ItemStack("default:diamond"))
      for _, cb in ipairs(core.registered_on_player_receive_fields) do
        if cb(alice, "pipeworks:chest_formspec", {quit = "true"}) then break end
      end
    end)
  end
  result.actions = n
  result.took = took
  core.after(1.0, function()
    result.node_final = core.get_node(POS).name
    finish()
  end)
end

-- ---------------------------------------------------------------- overhead
local function bench()
  local n = tonumber(conf.n or "20000")
  admin(function() core.set_node(POS, {name = "default:chest"}) end)
  local t0 = core.get_us_time()
  as("alice", function()
    for i = 1, n do
      core.swap_node(POS, {name = (i % 2 == 0) and "default:chest" or "default:chest_open"})
    end
  end)
  local t1 = core.get_us_time()
  local alice = fakelib.create_player({name = "alice"})
  local def = core.registered_nodes["default:chest"]
  local st = ItemStack("default:diamond")
  as("alice", function()
    for i = 1, n do def.allow_metadata_inventory_take(POS, "main", 1, st, alice) end
  end)
  local t2 = core.get_us_time()
  result.n = n
  result.swap_us = (t1 - t0) / n
  result.allow_take_us = (t2 - t1) / n
  finish()
end

core.register_on_mods_loaded(function()
  core.after(0.5, function()
    core.emerge_area(vector.subtract(POS, 8), vector.add(POS, 8), function(_, _, remaining)
      if remaining > 0 then return end
      core.after(0.2, function()
        local scenarios = {g8 = g8, g6 = g6, legit = legit, bench = bench}
        if SCEN == "coalition" then
          local H = {conf = conf, as = as, admin = admin, result = result, finish = finish, POS = POS,
                     emulate_take_routed = emulate_take_routed}
          scenarios.coalition = assert(loadfile(core.get_modpath("tantalus_harness") .. "/coalition.lua"))(H)
        end
        local run = scenarios[SCEN]
        local ok, err = pcall(run)
        if not ok then
          result.errors = {tostring(err)}
          finish()
        end
      end)
    end)
  end)
end)
