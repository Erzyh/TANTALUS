-- TANTALUS shadow world for Luanti's inventory economy (prototype).
--
-- S is a copy-on-write overlay of R. A chest inventory is copied into a
-- detached inventory the first time a contained account writes it; every
-- other key of S falls through to R, so R's writes reach S as they happen
-- (the mirror). Modes:
--   "off"        no containment (the gate, if on, only rejects)
--   "isolation"  the flagged account plays in S; everyone else stays in R
--                (Liu-Jajodia isolation)
--   "tantalus"   as isolation, plus copy-on-write migration: an account that
--                reads or writes a key S already holds differently moves into
--                S first (Definition 2, applied per object). Routing happens
--                when the access executes, so a deferred write is routed by
--                the membership at that moment (Definition 3).
-- Node appearance is broadcast to every client by the engine, so the
-- prototype contains the inventory economy only.

tshadow = {
  mode = "off",
  C = {},            -- contained accounts
  overlay = {},      -- pos string -> detached InvRef (S copy of a chest inventory)
  frozen = {},       -- account -> R inventory at containment (for audits and merge-back)
  migrations = 0,
  depth = {},        -- account -> migration depth (0 for flagged accounts)
  odepth = {},       -- pos string -> depth of the shallowest contained writer of that S copy
  hops = nil,        -- migration bound h (nil = unbounded)
  oplog = {},        -- S moves of migrated accounts, in order, for merge-back
}

tshadow.SERVER_ONLY = ":server"

local function read_conf()
  local f = io.open(core.get_worldpath() .. "/tantalus.conf", "r")
  if not f then return end
  for line in f:lines() do
    local k, v = line:match("^(%S+)%s*=%s*(%S+)")
    if k == "shadow" then tshadow.mode = v end
    if k == "hops" and v ~= "inf" then tshadow.hops = tonumber(v) end
  end
  f:close()
end
read_conf()

local function key(pos) return core.pos_to_string(pos) end

local function copy_lists(src, dst)
  for listname, list in pairs(src:get_lists()) do
    dst:set_size(listname, #list)
    dst:set_list(listname, list)
  end
end

local function snapshot(inv)
  local t = {}
  for listname, list in pairs(inv:get_lists()) do
    t[listname] = {}
    for i, st in ipairs(list) do t[listname][i] = st:to_string() end
  end
  return t
end

function tshadow.reset()
  for k in pairs(tshadow.overlay) do core.remove_detached_inventory("tshadow" .. k) end
  tshadow.C, tshadow.overlay, tshadow.frozen, tshadow.migrations = {}, {}, {}, 0
  tshadow.depth, tshadow.odepth, tshadow.oplog = {}, {}, {}
end

function tshadow.contained(name) return tshadow.C[name] == true end

-- account moves into S; its R state is frozen at this moment
function tshadow.contain(name, inv, reason, depth)
  if tshadow.C[name] then return end
  tshadow.C[name] = true
  tshadow.depth[name] = depth or 0
  tshadow.frozen[name] = inv and snapshot(inv) or {}
  if reason == "migrate" then tshadow.migrations = tshadow.migrations + 1 end
end

local function S_copy(pos, depth)
  local k = key(pos)
  local d = tshadow.overlay[k]
  if not d then
    -- owned by a name no client can hold: without an owner the engine sends a
    -- detached inventory to every client, which would announce the shadow copy
    d = core.create_detached_inventory("tshadow" .. k, {}, tshadow.SERVER_ONLY)
    copy_lists(core.get_meta(pos):get_inventory(), d)
    tshadow.overlay[k] = d
  end
  tshadow.odepth[k] = math.min(tshadow.odepth[k] or math.huge, depth or 0)
  return d
end
tshadow.key = key

-- The inventory an account sees (and writes) at pos.
-- player_inv: the account's own inventory, for freezing on migration.
function tshadow.inv_at(name, pos, writing, player_inv)
  local R = core.get_meta(pos):get_inventory()
  if tshadow.mode == "off" then return R, "R" end
  local diverged = tshadow.overlay[key(pos)] ~= nil
  if tshadow.C[name] then
    if writing then return S_copy(pos, tshadow.depth[name]), "S" end
    return diverged and tshadow.overlay[key(pos)] or R, "S"
  end
  if diverged and tshadow.mode == "tantalus" then
    local d = tshadow.odepth[key(pos)] or 0
    if tshadow.hops and d >= tshadow.hops then return R, "R" end   -- bounded migration: stay in R
    tshadow.contain(name, player_inv, "migrate", d + 1)  -- Definition 2: the reader moves into S
    return tshadow.overlay[key(pos)], "S"
  end
  return R, "R"
end

-- What an account would read at pos, without moving it: the audit of the
-- harness reads every chest as every account (the pooled reading of any
-- coalition) and must not change who is contained.
function tshadow.peek(name, pos)
  local R = core.get_meta(pos):get_inventory()
  local ov = tshadow.overlay[key(pos)]
  if tshadow.mode == "off" or not ov then return R, "R" end
  if tshadow.C[name] then return ov, "S" end
  if tshadow.mode == "tantalus" then
    local d = tshadow.odepth[key(pos)] or 0
    if tshadow.hops and d >= tshadow.hops then return R, "R" end
    return ov, "S"  -- inv_at would move the reader into S and serve the S copy
  end
  return R, "R"
end

-- gate hook: a rejected request flags its account; with a shadow, the
-- account is contained and the request is admitted in S (deceptive repair)
function tshadow.on_reject(who, player_inv)
  if tshadow.mode == "off" or not who or who == "?" then return false end
  tshadow.contain(who, player_inv, "flag")
  return true
end
