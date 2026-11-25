# TANTALUS on a real engine (Luanti prototype)

The Σ-gate runs as a Luanti mod at the engine's write paths and blocks two real
pipeworks duplication bugs on the unmodified engine and game, with no
per-bug code.

| Case | pipeworks | Gate off | Gate on |
|---|---|---|---|
| G6, PR #92 (broken tube) | b6ae50b (before fix) | 1 → 2 diamonds | blocked, `provenance(ghost)`, player flagged |
| | ab0713d (fix) | no duplication | no rejection |
| G8, PR #119 (chest race) | 1577af7 (before fix) | 1 → 2 chests | blocked, `provenance(node)`, player flagged |
| | 1b79084 (fix) | no duplication | no rejection |
| Legitimate chest use, 200 cycles | both | – | 0 rejections |

Overhead (20,000 operations): a node write goes from 1.88 to 2.08 µs, and an
inventory-take check from 0.03 to 0.13 µs.

## Phase 2: the shadow on the engine (inventory economy)

`mods/tantalus_shadow` builds S as a copy-on-write overlay of R.
- **Copying:** a chest inventory is copied into a detached inventory the first time a contained account writes it.
- **Reading:** every other read falls through to R.
- **Migration:** an account that touches a diverged chest migrates first. This is Definition 2 applied per object.
- **Containment:** when the gate rejects the G6 ghost take inside a ring incident, it contains the taker and admits the take in S. This is the deceptive repair, and the taker is not told (admission of the first violation).
- **Relation to the testbed router:** a real player's move at a diverged chest runs on both copies and commits when both have the same effect (execution in step). The prototype does not try a contained account's move in R (the commit in both worlds of Definition 2), so a contained account's write always diverges the chest. Its collateral is therefore an upper bound for the full rule. The exploit happens in round 10 of 30, and collateral is reported 5, 10 and 20 rounds after it.

The setup is a ring of 4 (x0 exploits) plus 12 or 48 honest fake players, with 8 market chests and 1 home chest per honest player. Each incident runs 30 rounds, and the ring reads its stash at one instant after every round. There are 20 seeds per cell.

| Mechanism | Ring detection | Exploit looks paid | Real economy corrupted | Honest collateral after 5 / 10 / 20 rounds (locality 90%) |
|---|---|---|---|---|
| no gate | 0.00 | yes | 1.00 | 0 |
| gate only (reject) | 0.00 | **no** | 0.00 | 0 |
| isolation | 1.00 | yes | 0.00 | 0 |
| **TANTALUS** | **0.00** | yes | **0.00** | 0.005–0.008 / 0.017 / 0.033–0.046 |

With market-only trading (locality 0), TANTALUS collateral is 0.34–0.40 after twenty rounds here and
0.12–0.16 with 192 to 384 honest players (`coalition_scale`); the per-object rule without validation
reaches 1.00 within five rounds, the dense-market closure of Theorem 6.

The harness draws its schedule from a Park-Miller generator. An earlier 31-bit LCG lost its low bits in
Lua's double arithmetic, so that almost every action was a put; results from before that fix are not comparable.

The engine broadcasts node appearance to every client, so the node half of G8
cannot be shadowed per player without engine changes. The prototype shadows
inventories only.

## Phase 3: what a real client receives (wire runs)

`run_wire.py` makes one account of the ring incident a real, unmodified Luanti client. It connects through a
UDP relay on 127.0.0.1 that records every datagram. After every round the server sends the account what it
reads (its own inventory and nine chests, under one inventory name in R and in S). The same seeds run in the
null world (no gate), under TANTALUS and under isolation, and `wire_analyse.py` compares the commands the
server sent, with transport framing removed.

| Account | Incidents | Commands | Null vs TANTALUS | Null vs isolation | Timing classifier AUC (null vs null) |
|---|---|---|---|---|---|
| x1, confederate | 80 | 7,136 | byte-identical | differs in 10/10 | 0.55 (0.49) |
| x0, flagged | 40 | 3,186 | byte-identical | differs in 10/10 | 0.47 (0.63) |
| h1, honest | 40 | 3,566 | byte-identical | differs in 10/10 | 0.51 (0.48) |

- **Timing:** the classifier uses the arrival times of the round updates and is tested on session blocks it has
  not seen. A round's actions take a median of 0.27–0.28 ms in the null world and 0.31–0.32 ms under TANTALUS;
  the server step is 90 ms. With the harness audits left on (`audit = 1`, extra work under TANTALUS only) the
  same classifier reaches 0.90–0.96 (`wire_results_audit_on.json`).
- **Leak found and fixed:** shadow copies were detached inventories without an owner, which the engine sends to
  every client. They are now owned by a name no client can hold.
- **Engine limit:** node metadata, chest inventories included, is sent to every client in range of a map block.
  With the client next to the chests (`wire_near = 1`) the last broadcast chest contents are equal in 19 of 20
  null-null pairs and in 0 of 20 null-TANTALUS pairs. The wire runs keep the client out of range.
- **Harness notes:** wire runs keep map blocks loaded (`server_unload_unused_data_timeout`); an unload in the
  middle of an incident loses writes. Each action draws its slot once, so the schedule is the same in every world.

```
python prototype/wire_all.py            # about 35 minutes; a small client window opens for each session
python prototype/run_wire.py analyse    # writes wire_results.json
```

The captures (`wire/*.pkl`) are not committed.

## Layout

- `mods/tantalus_gate`: the gate. It enforces two rules.
  - Value-node conservation within a server step, which catches the chest race.
  - Ghost configuration lists carry no provenance, which catches the broken tube.
  - The acting account follows deferred callbacks (`core.after`), as the request scope does.
- `mods/tantalus_shadow`: the copy-on-write shadow for the inventory economy.
- `mods/tantalus_harness`: the scenario driver, with `coalition.lua` for the ring incidents. Fake players act through the
  engine's own callbacks.
  In the ring incidents the harness also keeps a reference world: one server that executes every action once, in the
  order the engine executed them. After each round every account's reading of every chest and of its own inventory
  must equal that server's state (`ref_checks`, `ref_split` in the results).
- `run_prototype.py`: for each scenario, pipeworks commit and gate setting, it
  builds a fresh world, runs the headless server and collects `results.json`
  into `prototype_results.json`.
- `vendor/` (not committed): Luanti 5.18.0 win64 from the official GitHub
  release (sha256 `bebce52b…d641835`), plus git checkouts of minetest_game,
  pipeworks, basic_materials, xcompat and fakelib.

## Run

```
python prototype/run_prototype.py                 # g6, g8, legit, bench
python prototype/run_prototype.py coalition       # phase 2: ring incidents
```

The server binds to 127.0.0.1 only. No person connects; in the wire runs the stock client connects from the same
machine with a fixed test password and sends no input.

## Licences

| Component | Code | Media |
|---|---|---|
| Luanti engine | LGPL 2.1+ | – |
| minetest_game | LGPL 2.1+ | CC BY-SA 3.0 |
| pipeworks, basic_materials | LGPL 3.0 | CC BY-SA 4.0 |
| xcompat, fakelib | MIT | – |

The prototype mods are original code. Third-party sources are used
unmodified and are not redistributed.

## Not reproduced

- **G7 (vacuum-tube pickup race):** its fix is not in the pipeworks history.
- **The chest move:** the harness moves the chest in the order mesecons' node
  mover (mvps) uses, rather than loading mesecons.
- **Node changes** (the chest of G8) are not shadowed on the engine. See Phase 2.
