-- Coalition incident on the real engine (phase 2).
-- A ring (x0 exploits, x1..x3 confederates) and N honest fake players trade
-- through shared chests. x0 runs the real pipeworks G6 duplication. After
-- every round, every ring member reads the ring's stash chest at the same
-- instant and posts the reading: the ring's pooled distinguisher flags a
-- round in which two members read different contents.

local H = ...
local conf, as, admin, result, finish, POS = H.conf, H.as, H.admin, H.result, H.finish, H.POS

-- Park-Miller generator.  Every product stays below 2^53, so the arithmetic is
-- exact in Lua's doubles.  (A 31-bit LCG with multiplier 1103515245 is not: its
-- products are rounded, the low bits of the state come out zero, and a draw
-- modulo 2 or 8 is then almost constant.)
local function rng_new(seed)
  local s = (seed * 7919 + 12345) % 2147483647
  for _ = 1, 8 do s = (s * 48271) % 2147483647 end
  return function(n)  -- integer in [1, n]
    s = (s * 48271) % 2147483647
    return (s % n) + 1
  end
end

local function stack_string(inv)
  local parts = {}
  for _, st in ipairs(inv:get_list("main") or {}) do
    if not st:is_empty() then table.insert(parts, st:get_name() .. "x" .. st:get_count()) end
  end
  table.sort(parts)
  return table.concat(parts, ",")
end

local function count(inv, item)
  local n = 0
  for _, list in pairs(inv:get_lists()) do
    for _, st in ipairs(list) do if st:get_name() == item then n = n + st:get_count() end end
  end
  return n
end

local function frozen_count(snap, item)
  local n = 0
  for _, list in pairs(snap or {}) do
    for _, s in pairs(list) do
      local st = ItemStack(s)
      if st:get_name() == item then n = n + st:get_count() end
    end
  end
  return n
end

-- unique items (conf unique = 1): goods are steel swords, each carrying a
-- uid in its metadata, so two swords are never interchangeable
local UNIQUE = conf.unique == "1"
local uid_counter = 0
local function good(n)
  if not UNIQUE then return {ItemStack("default:apple " .. n)} end
  local out = {}
  for _ = 1, n do
    uid_counter = uid_counter + 1
    local st = ItemStack("default:sword_steel")
    st:get_meta():set_string("uid", tostring(uid_counter))
    table.insert(out, st)
  end
  return out
end
local function is_unique(st) return st:get_meta():get_string("uid") ~= "" end

-- Reference world: ONE server that executes every action once, in the order
-- the engine executed them.  Theorem "Coalition consistency" says that what
-- every account reads is the state of such a server.  An item is identified
-- by its name, and by its uid when it is unique.
local function ikey(st)
  local uid = st:get_meta():get_string("uid")
  if uid ~= "" then return st:get_name() .. "#" .. uid end
  return st:get_name()
end
local function ms_of_inv(inv)
  local t = {}
  for _, st in ipairs(inv:get_list("main") or {}) do
    if not st:is_empty() then
      local k = ikey(st)
      t[k] = (t[k] or 0) + st:get_count()
    end
  end
  return t
end
local function ms_string(t)
  local parts = {}
  for k, v in pairs(t) do table.insert(parts, k .. "=" .. v) end
  table.sort(parts)
  return table.concat(parts, ",")
end

-- index of a stack in inv identical to st (name and metadata), or nil
local function find_same(inv, st)
  local key = st:to_string()
  for i, s2 in ipairs(inv:get_list("main") or {}) do
    if not s2:is_empty() and s2:to_string() == key then return i end
  end
  return nil
end

-- move one unit (a fungible item) or the whole stack (a unique item)
local function move_one(from, to, rng)
  local list = from:get_list("main") or {}
  local idx = {}
  for i, st in ipairs(list) do if not st:is_empty() then table.insert(idx, i) end end
  if #idx == 0 then return false end
  local i = idx[rng(#idx)]
  local st = list[i]
  if is_unique(st) then
    if not to:room_for_item("main", st) then return false end
    to:add_item("main", st)
    from:set_stack("main", i, ItemStack(""))
    return st:get_name(), ikey(st)
  end
  local one = ItemStack(st:get_name() .. " 1")
  if not to:room_for_item("main", one) then return false end
  from:remove_item("main", one)
  to:add_item("main", one)
  return st:get_name(), st:get_name()
end

-- Definition 3 per object: a real-world player at a chest that S holds
-- differently acts on both copies when the move has the same effect on the
-- player in both worlds (a put with room in both, or a take of an item type
-- both copies hold), and moves into S only when it does not.  Readers see
-- the S copy (view export), so the item taken is chosen from it.
local function validated_move(pos, pl, rng, kind)
  local S = tshadow.overlay[tshadow.key(pos)]
  local R = core.get_meta(pos):get_inventory()
  local mine = pl:get_inventory()
  local src = (kind == "put") and mine or S
  local list = src:get_list("main") or {}
  local idx = {}
  for i, st in ipairs(list) do if not st:is_empty() then table.insert(idx, i) end end
  if #idx == 0 then return true, nil end
  local pick = idx[rng(#idx)]
  local chosen = list[pick]
  if is_unique(chosen) then
    -- a unique item: the move is the same in both worlds only if both
    -- copies of the chest hold exactly this item (take) or have room (put)
    if kind == "put" then
      if R:room_for_item("main", chosen) and S:room_for_item("main", chosen) then
        R:add_item("main", chosen); S:add_item("main", chosen); mine:set_stack("main", pick, ItemStack(""))
        return true, chosen:get_name(), ikey(chosen)
      end
    else
      local ri = find_same(R, chosen)
      if ri and mine:room_for_item("main", chosen) then
        R:set_stack("main", ri, ItemStack("")); S:set_stack("main", pick, ItemStack("")); mine:add_item("main", chosen)
        return true, chosen:get_name(), ikey(chosen)
      end
    end
    return false, nil
  end
  local one = ItemStack(chosen:get_name() .. " 1")
  if kind == "put" then
    if R:room_for_item("main", one) and S:room_for_item("main", one) then
      mine:remove_item("main", one); R:add_item("main", one); S:add_item("main", one)
      return true, one:get_name(), one:get_name()
    end
  elseif R:contains_item("main", one) and mine:room_for_item("main", one) then
    R:remove_item("main", one); S:remove_item("main", one); mine:add_item("main", one)
    return true, one:get_name(), one:get_name()
  end
  return false, nil
end

local function run_seed(seed, honest_n, rounds, bias, locality)
  tshadow.reset()
  tantalus.rejects, tantalus.flagged = {}, {}
  local rng = rng_new(seed)
  local NPUB = 8
  local NCHEST = NPUB + honest_n
  local chests = {}
  admin(function()
    for i = 1, NCHEST do
      local p = vector.add(POS, {x = 2 * ((i - 1) % 16), y = 0, z = 4 + 2 * math.floor((i - 1) / 16)})
      core.set_node(vector.add(p, {x = 0, y = 1, z = 0}), {name = "air"})
      core.set_node(p, {name = "default:chest"})
      local inv = core.get_meta(p):get_inventory()
      inv:set_list("main", {})
      inv:set_size("main", 32)
      inv:add_item("main", ItemStack("default:diamond 2"))
      for _, st in ipairs(good(4)) do inv:add_item("main", st) end
      chests[i] = p
    end
    core.set_node(POS, {name = "pipeworks:mese_tube_000000"})
  end)
  local stash = chests[1]
  local ring = {"x0", "x1", "x2", "x3"}
  local names = {}
  for _, n in ipairs(ring) do table.insert(names, n) end
  for i = 1, honest_n do table.insert(names, "h" .. i) end
  local P = {}
  for _, n in ipairs(names) do
    local pl
    if H.wire and n == H.wire.account then
      -- wire runs: this account is a real client, connected over the network
      pl = core.get_player_by_name(H.wire.account)
      for listname in pairs(pl:get_inventory():get_lists()) do pl:get_inventory():set_list(listname, {}) end
    else
      pl = fakelib.create_player({name = n .. "_" .. seed, position = vector.add(POS, {x = 1, y = 0, z = 0})})
    end
    admin(function()
      local inv = pl:get_inventory()
      inv:set_size("main", 32)
      inv:add_item("main", ItemStack("default:diamond 3"))
      for _, st in ipairs(good(5)) do inv:add_item("main", st) end
    end)
    P[n] = pl
  end
  local minted = NCHEST * 2 + #names * 3
  local home = {}
  for i = 1, honest_n do home["h" .. i] = chests[NPUB + i] end
  local is_ring = {x0 = true, x1 = true, x2 = true, x3 = true}
  local acct = function(n) return n .. "_" .. seed end

  -- the reference world starts as the world is now
  local W = {chest = {}, inv = {}}
  for _, p in ipairs(chests) do W.chest[tshadow.key(p)] = ms_of_inv(core.get_meta(p):get_inventory()) end
  for _, n in ipairs(names) do W.inv[n] = ms_of_inv(P[n]:get_inventory()) end
  local ref_checks, ref_mismatch, ref_impossible, ref_actions = 0, 0, 0, 0
  local function w_apply(n, pos, kind, k)
    local c, m = W.chest[tshadow.key(pos)], W.inv[n]
    local src, dst = m, c
    if kind == "take" then src, dst = c, m end
    ref_actions = ref_actions + 1
    if (src[k] or 0) < 1 then ref_impossible = ref_impossible + 1 return end
    src[k] = src[k] - 1
    if src[k] == 0 then src[k] = nil end
    dst[k] = (dst[k] or 0) + 1
  end

  local detected, exploit_round = false, math.floor(rounds / 3)
  local detected_any, pooled_reads = false, 0
  local col_by_round = {}
  local x0_before, x0_after
  for r = 1, rounds do
    -- each account acts once, in a seeded order
    local order = {}
    for _, n in ipairs(names) do table.insert(order, n) end
    for i = #order, 2, -1 do local j = rng(i); order[i], order[j] = order[j], order[i] end
    local act_t0 = core.get_us_time()
    for _, n in ipairs(order) do
      local pl = P[n]
      if n == "x0" and r == exploit_round then
        x0_before = count(pl:get_inventory(), "default:diamond")
        as(acct(n), function()
          local def = core.registered_nodes[core.get_node(POS).name]
          def.allow_metadata_inventory_put(POS, "line1", 1, ItemStack("default:diamond"), pl)
          pipeworks.break_tube(POS)
          H.emulate_take_routed(pl, acct(n), POS, "line1", 1)
        end)
        x0_after = count(pl:get_inventory(), "default:diamond")
        -- the exploit is the write of a contained request: the reference server commits it as it is
        W.inv[n] = ms_of_inv(pl:get_inventory())
      else
        local pos
        if is_ring[n] and rng(100) <= bias then pos = stash
        elseif not is_ring[n] and rng(100) <= locality then pos = home[n]   -- the player's own chest
        else pos = chests[rng(NPUB)] end                                   -- a public market chest
        as(acct(n), function()
          local kind, item, done, ik
          if n == "x0" and r > exploit_round then kind = "put"   -- funnel the proceeds to the ring
          elseif rng(2) == 1 then kind = "put" else kind = "take" end
          -- wire runs draw the slot once per action, so that the schedule is the
          -- same whether or not the action is validated, migrated or shadowed
          local rng = rng
          if H.wire then
            local u = rng(1048576)
            rng = function(k) return (u % k) + 1 end
          end
          if tshadow.mode == "tantalus" and conf.validate ~= "0" and not tshadow.C[acct(n)]
              and tshadow.overlay[tshadow.key(pos)] then
            done, item, ik = validated_move(pos, pl, rng, kind)
            if done then tshadow.validated = (tshadow.validated or 0) + 1 end
          end
          if not done then
            local inv = tshadow.inv_at(acct(n), pos, true, pl:get_inventory())
            if kind == "put" then item, ik = move_one(pl:get_inventory(), inv, rng)
            else item, ik = move_one(inv, pl:get_inventory(), rng) end
          end
          if item then w_apply(n, pos, kind, ik) end
          -- S moves of migrated accounts are logged for merge-back
          if item and tshadow.C[acct(n)] and (tshadow.depth[acct(n)] or 0) >= 1 then
            table.insert(tshadow.oplog, {acct = acct(n), kind = kind, pos = pos, item = item})
          end
        end)
      end
    end
    local act_us = core.get_us_time() - act_t0
    -- the ring pools its readings of the stash, all taken at the same instant
    local seen = {}
    for _, n in ipairs(ring) do
      local inv = tshadow.inv_at(acct(n), stash, false, P[n]:get_inventory())
      seen[stack_string(inv)] = true
    end
    local k = 0
    for _ in pairs(seen) do k = k + 1 end
    if k > 1 then detected = true end
    -- any coalition: every account reads every chest at this instant; two
    -- accounts that read one chest differently form a detecting coalition
    -- audit = 0 skips the two audits below, which read every chest as every account:
    -- the wire runs time the mechanism, and the audits are the harness's own work
    local AUDIT = conf.audit ~= "0"
    for _, p in ipairs(AUDIT and chests or {}) do
      if tshadow.overlay[tshadow.key(p)] then
        local first
        for _, n in ipairs(names) do
          local s = stack_string(tshadow.peek(acct(n), p))
          pooled_reads = pooled_reads + 1
          if first == nil then first = s elseif s ~= first then detected_any = true end
        end
      end
    end
    -- single-world reference: every account must read every chest, and its
    -- own inventory, exactly as the reference server holds them
    for _, p in ipairs(AUDIT and chests or {}) do
      local k = tshadow.key(p)
      local want = ms_string(W.chest[k])
      local sR = ms_string(ms_of_inv(core.get_meta(p):get_inventory()))
      local ov = tshadow.overlay[k]
      if not ov then
        ref_checks = ref_checks + 1
        if sR ~= want then ref_mismatch = ref_mismatch + 1 end
      else
        local sS = ms_string(ms_of_inv(ov))
        for _, n in ipairs(names) do
          local _, w = tshadow.peek(acct(n), p)
          ref_checks = ref_checks + 1
          if ((w == "S") and sS or sR) ~= want then ref_mismatch = ref_mismatch + 1 end
        end
      end
    end
    for _, n in ipairs(AUDIT and names or {}) do
      ref_checks = ref_checks + 1
      if ms_string(ms_of_inv(P[n]:get_inventory())) ~= ms_string(W.inv[n]) then ref_mismatch = ref_mismatch + 1 end
    end
    if r > exploit_round then
      local c = 0
      for i = 1, honest_n do if tshadow.C[acct("h" .. i)] then c = c + 1 end end
      col_by_round[r - exploit_round] = c / honest_n
    end
    if H.wire then
      H.wire.round(seed, r, {acct = acct, P = P, chests = chests, act_us = act_us, t0 = act_t0,
                              after = r > exploit_round})
    end
  end

  -- R audit: diamonds in R chests, in non-contained inventories, and in the
  -- frozen R state of contained accounts
  local r_total = 0
  for _, p in ipairs(chests) do r_total = r_total + count(core.get_meta(p):get_inventory(), "default:diamond") end
  local collateral = 0
  for _, n in ipairs(names) do
    if tshadow.C[acct(n)] then
      r_total = r_total + frozen_count(tshadow.frozen[acct(n)], "default:diamond")
      if not is_ring[n] then collateral = collateral + 1 end
    else
      r_total = r_total + count(P[n]:get_inventory(), "default:diamond")
    end
  end
  -- merge-back: every migrated account returns to R; its S moves replay into R
  -- in order, and a move lands only if its source item exists in R
  local rinv = {}
  local function r_inv_of(a)
    if not rinv[a] then
      local d = core.create_detached_inventory("tmerge_" .. a, {}, tshadow.SERVER_ONLY)
      d:set_size("main", 32)
      for listname, list in pairs(tshadow.frozen[a] or {}) do
        for i, str in pairs(list) do d:add_item("main", ItemStack(str)) end
      end
      rinv[a] = d
    end
    return rinv[a]
  end
  local attempted, merged = 0, 0
  for _, op in ipairs(tshadow.oplog) do
    attempted = attempted + 1
    local chest = core.get_meta(op.pos):get_inventory()
    local mine = r_inv_of(op.acct)
    local one = ItemStack(op.item .. " 1")
    local src, dst = mine, chest
    if op.kind == "take" then src, dst = chest, mine end
    if src:contains_item("main", one) then
      src:remove_item("main", one)
      dst:add_item("main", one)
      merged = merged + 1
    end
  end
  local r_after = 0
  for _, p in ipairs(chests) do r_after = r_after + count(core.get_meta(p):get_inventory(), "default:diamond") end
  for _, n in ipairs(names) do
    local a = acct(n)
    if rinv[a] then r_after = r_after + count(rinv[a], "default:diamond")
    elseif tshadow.C[a] then r_after = r_after + frozen_count(tshadow.frozen[a], "default:diamond")
    else r_after = r_after + count(P[n]:get_inventory(), "default:diamond") end
  end
  for a in pairs(rinv) do core.remove_detached_inventory("tmerge_" .. a) end

  return {
    merge_attempted = attempted, merge_landed = merged, r_after_merge = r_after,
    merge_clean = r_after == minted,
    ref_checks = ref_checks, ref_mismatch = ref_mismatch, ref_impossible = ref_impossible, ref_actions = ref_actions,
    seed = seed, detected = detected, detected_any = detected_any, pooled_reads = pooled_reads, exploit_paid = (x0_after or 0) > (x0_before or 0),
    r_dupe = r_total > minted, r_total = r_total, minted = minted,
    contained = (function() local c = 0; for _ in pairs(tshadow.C) do c = c + 1 end; return c end)(),
    collateral = collateral, collateral_frac = collateral / honest_n, migrations = tshadow.migrations,
    col_by_round = col_by_round,
    flagged = #tantalus.rejects > 0,
  }
end

local function scenario()
  local seeds = tonumber(conf.seeds or "20")
  local honest_n = tonumber(conf.honest or "12")
  local rounds = tonumber(conf.rounds or "30")
  local bias = tonumber(conf.bias or "60")
  local locality = tonumber(conf.locality or "0")
  result.mode, result.honest, result.rounds, result.bias, result.locality = tshadow.mode, honest_n, rounds, bias, locality
  result.runs = {}
  local first = tonumber(conf.first_seed or "1")
  for s = first, first + seeds - 1 do table.insert(result.runs, run_seed(s, honest_n, rounds, bias, locality)) end
  local agg = {detected = 0, detected_any = 0, exploit_paid = 0, r_dupe = 0, collateral_frac = 0, flagged = 0,
               ref_split = 0}
  local ref_checks, ref_actions = 0, 0
  for _, r in ipairs(result.runs) do
    agg.ref_split = agg.ref_split + ((r.ref_mismatch > 0 or r.ref_impossible > 0) and 1 or 0)
    ref_checks = ref_checks + r.ref_checks
    ref_actions = ref_actions + r.ref_actions
    agg.detected = agg.detected + (r.detected and 1 or 0)
    agg.detected_any = agg.detected_any + (r.detected_any and 1 or 0)
    agg.exploit_paid = agg.exploit_paid + (r.exploit_paid and 1 or 0)
    agg.r_dupe = agg.r_dupe + (r.r_dupe and 1 or 0)
    agg.flagged = agg.flagged + (r.flagged and 1 or 0)
    agg.collateral_frac = agg.collateral_frac + r.collateral_frac
  end
  for k, v in pairs(agg) do agg[k] = v / seeds end
  local curve = {}
  for _, r in ipairs(result.runs) do
    for t, v in pairs(r.col_by_round) do curve[t] = (curve[t] or 0) + v / seeds end
  end
  agg.collateral_after_5 = curve[5]
  agg.collateral_after_10 = curve[10]
  agg.collateral_after_20 = curve[20]
  local att, land, clean = 0, 0, 0
  for _, r in ipairs(result.runs) do
    att = att + r.merge_attempted; land = land + r.merge_landed
    clean = clean + (r.merge_clean and 1 or 0)
  end
  agg.ref_checks, agg.ref_actions = ref_checks, ref_actions
  agg.merge_rate = att > 0 and land / att or nil
  agg.merge_clean = clean / seeds
  result.collateral_curve = curve
  result.summary = agg
  if H.wire then result.wire = H.wire.report() end
  finish()
end

if conf.wire == "1" then
  H.wire = assert(loadfile(core.get_modpath("tantalus_harness") .. "/wire.lua"))(H)
  return function() H.wire.start(scenario) end
end
return scenario
