-- Wire runs: one account of the ring incident is a real, unmodified Luanti
-- client connected over the network (through the recording relay of
-- run_wire.py).  The incident advances one round per server step.  After
-- every round the account reads the ring's stash and the public market
-- chests through the shadow, exactly as its chest dialogue would, and the
-- engine sends what it reads to the client: the chest contents as a detached
-- inventory visible to that client only, and the account's own inventory as
-- the engine's ordinary inventory update.  The name of the detached
-- inventory is the same whether the account reads R or S, so the location
-- of a list never tells the client which world it is in.

local H = ...
local conf = H.conf
local W = {account = conf.wire_account or "x1", rounds = {}}
local NVIEW = 9   -- the eight market chests (chest 1 is also the ring's stash) and the first home chest
local view

-- the account exists before the client connects; the password is a fixed test value
do
  local auth = core.get_auth_handler()
  if not auth.get_auth(W.account) then
    auth.create_auth(W.account, core.get_password_hash(W.account, "wire"))
  end
end

core.register_on_joinplayer(function(player)
  if player:get_player_name() ~= W.account then return end
  player:set_physics_override({gravity = 0, speed = 0, jump = 0})
  -- The engine sends node metadata, chest inventories included, to every client in
  -- range of a map block, whatever world the account is in.  The wire runs therefore
  -- keep the client out of range and serve chest contents only through the view
  -- above; wire_near = 1 puts it next to the chests to measure that broadcast.
  local off = (conf.wire_near == "1") and {x = 1, y = 2, z = -3} or {x = 0, y = 2, z = 400}
  player:set_pos(vector.add(H.POS, off))
end)

function W.round(seed, r, ctx)
  local pl = ctx.P[W.account]
  local a = ctx.acct(W.account)
  for i = 1, NVIEW do
    local inv = tshadow.inv_at(a, ctx.chests[i], false, pl:get_inventory())
    view:set_list("c" .. i, inv:get_list("main"))
  end
  core.chat_send_player(W.account, "r " .. seed .. " " .. r)
  table.insert(W.rounds, {seed = seed, round = r, act_us = ctx.act_us, after = ctx.after,
                          round_us = core.get_us_time() - ctx.t0, contained = tshadow.contained(a)})
  coroutine.yield()
end

function W.report() return {account = W.account, rounds = W.rounds} end

function W.start(body)
  local co, waited, done = nil, 0, false
  core.register_globalstep(function(dtime)
    if done then return end
    local pl = core.get_player_by_name(W.account)
    if not pl then return end
    if not co then
      waited = waited + dtime
      if waited < 5 then return end   -- let the client finish loading
      view = core.create_detached_inventory("tview", {
        allow_move = function() return 0 end,
        allow_put = function() return 0 end,
        allow_take = function() return 0 end,
      }, W.account)
      for i = 1, NVIEW do view:set_size("c" .. i, 32) end
      core.chat_send_player(W.account, "wire start")
      co = coroutine.create(body)
      return
    end
    local ok, err = coroutine.resume(co)
    if not ok then
      done = true
      H.result.errors = {tostring(err)}
      H.finish()
    elseif coroutine.status(co) == "dead" then
      done = true
    end
  end)
end

return W
