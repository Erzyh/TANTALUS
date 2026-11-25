# AEGIS economy testbed

A small, deterministic MMO economy back end for reproducing known economy
exploit classes and for measuring a state-transition gate against them.
Pure Python (3.10+), no dependencies beyond `pytest` for the tests.

```
python -m aegis_testbed --seeds 200 --workload 50 --bench --shadow 100 --deception 200 --closure 30 --baselines --chat 200 --json results.json
python -m pytest -q
```

## Current mechanism (the version the paper reports)

The router in `shadow.py` implements the mechanism of the paper. Four options,
all on by default, distinguish it from the earlier rule that the later sections
of this file describe:

| Option | What it does | Without it |
|---|---|---|
| `admit_first` | The gate's refusal is not returned. R rolls back, S forks from that state, and the same transaction commits in S under the deceptive gate. | The first exploit attempt fails, which no unmonitored server shows. |
| `twin` | A request of a caller outside C runs in R and in S as paired coroutines with the same suspension points. R commits a step only if the run in S committed the same writes. | One execution in S at commit serializes requests that raced in R, and racing probes see it. |
| `dual` | A request served from S is also executed in R at commit through the strict gate. If it writes the same, it commits in both worlds and nobody moves. | Every account a contained account writes moves (the write closure). |
| `sync_reroute` | A reroute adds no scheduler step. | A rerouted request finishes one step late. |

A honeytoken records the identifier it duplicates (`World.set_alias`) and merges
with it in a bag, as the unmonitored server would.

The null world of every experiment is the unmonitored server (no gate), run from
the same seed. `equiv.py` compares the two runs of each seed.

```
python -m aegis_testbed.equiv            # paired incidents, racing probes, claw-back, spray -> equiv_results.json
python scripts/rerun_sweeps.py           # every sweep that needs no paid API -> *_results.json
python scripts/rerun_mc.py [full] [seeded]   # exhaustive checks -> modelcheck_twin[_seeded][_full].json
                                         # seeded: x starts with gold and an item that exist only in S; without it
                                         # (and with patched services) every request commits in both worlds
python scripts/conformance_run.py stress|incidents|mc|mcfull --verified   # Lean-checked router transitions
```

Headline results with the final code (details in the paper):

- Paired incidents: the ring's readings, all request outcomes and the final
  state equal the unmonitored server's in 800/800 pairs, in 800/800 pairs with
  racing probes (17,877 races) and in 200/200 long incidents. With
  `twin=False` the probe outcomes are equal in only 46–58% of incidents.
- Honest collateral with 12–48 honest players is 1–6% (68–53% with
  `dual=False`); about one account per incident from 48 to 3,072 players.
- An attacker that mails shadow-only gold to everyone raises collateral to
  11–19%; a mail delay of 100 requests brings it back to 2–4%.
- Claw-back at close (`equiv.clawback_study`) affects fewer honest players than
  containment in most cells, but leaves duplicated value in the real world in
  every incident.

The language-model runs (`llm_eval_paid*.json`, `agent_eval.json`,
`cross_chat*.json`) were made with the earlier rule and were not repeated.
`results_reject_first/` keeps the result files of the earlier rule. The
sections below were written during development, and their numbers and theorem
numbers refer to that earlier rule (`admit_first=False, twin=False, dual=False`).

## Design

| Module | Role |
|---|---|
| `world.py` | Persistent stores split the way real back ends split them: per-shard character DBs, mail, auction, item registry, and an economy **ledger** of sources/sinks. Every write goes through `World.txn()`, which logs undo entries and calls an optional **gate** on the op log and post-state. |
| `sched.py` | Cooperative scheduler. A service op is a generator; each `yield` is an I/O boundary. Interleavings come from an explicit script (exact reproduction) or a seed (search), and a task can be **crashed** at a yield (committed writes stay). |
| `economy.py` | Trade, vendor, mail, auction, shard transfer, crash recovery. Each of 8 **flaws** switches one service to its buggy shape; with the flaw off the service runs its patched form (validate and write in one transaction after the last yield). |
| `oracle.py` | Independent invariant audit over stores + ledger only (item uniqueness/conservation, sink-once, gold conservation, int32 range, character uniqueness). A test checks it imports no service code. |
| `scenarios.py` | One scenario per flaw (E1–E8): minimal world, attacker's concurrent requests, the triggering interleaving. |
| `workload.py` | Honest concurrent players; calibrates false positives (patched) and shows flaws firing under ordinary load. A failed request is reported to the player, who carries on. |
| `gate.py` | Σ-gate, incremental and full-rescan modes (below). |
| `bench.py` | Gate check cost vs world size. |
| `shadow.py` | Shadow router: gate-triggered flag, closure policies, fork, routing, mirroring, out-of-band comparison. |
| `shadow_eval.py` | Ring-incident experiment and closure-policy sweep. |
| `observe.py` | Observation projection π (types, gold, presence, board, mail; no ids, no ledger). |
| `deception.py` | Shadow gate with hidden repair (fake exploit success). |
| `deception_eval.py` | Deception fidelity experiment. |
| `baselines.py` | Per-table SQL-constraint gate; Σ-valid abuse scenarios. |
| `chat.py`, `chat_eval.py` | Shadow-double claim gate, mock and Claude backends, conversation probe. |

## Exploit classes

| ID | Flaw | Class | CWE |
|---|---|---|---|
| E1 | `trade_toctou` | trade validated at accept, committed without re-check; item mailed to an alt meanwhile | CWE-367 |
| E2 | `sell_race` | two concurrent vendor sells of one item both pay | CWE-362 |
| E3 | `mail_nonatomic` | disconnect after mail row written, before sender debited | CWE-662 |
| E4 | `transfer_nonatomic` | crash mid shard transfer clones the character | CWE-662 |
| E5 | `auction_race` | buyout and cancel both see the listing active | CWE-362 |
| E6 | `neg_amount` | negative trade gold + zero-clamped debit creates gold | CWE-1284 |
| E7 | `unchecked_add` | credit past the int32 cap wraps negative | CWE-190 |
| E8 | `partial_rollback` | recovery restores character DB but not auction DB | CWE-662 |

Every scripted exploit fires on its flawed service and is clean on the
patched one; patched services stay clean over all random interleavings and
crashes. Results with and without the gate are below; `results.json` holds
the full run.

## The Σ-gate (`gate.py`)

`SigmaGate` admits a transaction only if its post-state satisfies Σ. It reads
the transaction's op log, never the service or the flaw, and it imports
neither the oracle nor any service (a test checks this both ways).

| Constraint | Form |
|---|---|
| `item_single_location` | holds(L1,i) ∧ holds(L2,i) → L1 = L2 (EGD) |
| `item_provenance` | holds(L,i) → minted(i) |
| `no_resurrection` | ⊥ ← holds(L,i) ∧ sunk(i) |
| `no_vanish` | minted(i) ∧ ¬sunk(i) → ∃L holds(L,i) (TGD) |
| `mint_once`, `sink_once` | each id minted/sunk at most once |
| `balance_range` | ⊥ ← gold(L,g) ∧ (g < 0 ∨ g > 2³¹−1) |
| `char_single_shard` | on(s1,c) ∧ on(s2,c) → s1 = s2 |
| `gold_conservation` | Σ held gold = Σ minted − Σ sunk (aggregate) |

**Incremental mode** (the default) keeps a materialized index of the facts
and checks only the keys a transaction touches plus two running gold totals,
so a check costs O(|delta|). **Full mode** rescans the world. A differential
test runs the two side by side over flawed workloads and fuzzed scenarios and
requires the same verdict on every transaction. An operator restore is
rechecked as a whole state, and an inconsistent restore is refused.

```python
run_scenario(sc, vulnerable=True, make_gate=SigmaGate)   # flawed service, gate on
```

### Results (`python -m aegis_testbed --seeds 200 --workload 50 --bench`)

Exploits, with the flawed services left in place:

| | E1 | E2 | E3 | E4 | E5 | E6 | E7 | E8 |
|---|---|---|---|---|---|---|---|---|
| flagged without gate (/200) | 99 | 101 | 43 | 43 | 101 | 200 | 200 | 102 |
| flagged with gate (/200) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| runs where the gate fired | 99 | 101 | **146** | **146** | 101 | 200 | 200 | 102 |
| patched + gate: rejections | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Honest workload (50 runs × 8 players × 15 requests):

| config | flagged | flagged + gate | failed requests + gate | gate rejects |
|---|---|---|---|---|
| patched | 0 | 0 | 0 | 0 |
| mail_nonatomic | 26 | 0 | 628 | 628 |
| transfer_nonatomic | 18 | 0 | 197 | 197 |
| auction_race | 33 | 0 | 71 | 62 |
| neg_amount | 44 | 0 | 165 | 165 |
| all flaws | 46 | 0 | 942 | 942 |

Locality (µs per check, 200 mail+claim transactions):

| characters | 100 | 1,000 | 10,000 |
|---|---|---|---|
| incremental | 5.6 | 6.6 | 5.9 |
| full rescan | 768 | 8,662 | 92,533 |

### What the numbers say

* The gate blocks all eight classes **without knowing which bug exists**, and
  never rejects a patched service or an honest request on the patched
  economy.
* It is **fail-closed**. For E3/E4 it fires in 146/200 runs, but the exploit
  needs a crash and only 43 of those runs have one. The flawed service
  commits a Σ-violating intermediate state on *every* call, so the gate
  rejects the operation whether or not anyone attacks. Under honest load
  `mail_nonatomic` loses 628 requests. The gate turns an integrity failure
  into an availability failure. It cannot rescue a non-atomic service:
  deferring the check to the end of a multi-transaction operation means
  rolling the whole operation back on a crash, which is the atomicity fix
  itself.
* The rejection log names the violated constraint: `item_single_location`,
  `sink_once`, `gold_conservation`, and so on. That is the honeytoken trigger
  AEGIS routes on. On a race-free path (E6, E7) the trigger is the attack
  itself; on a race (E1, E2, E5) it fires only when the race is won.
* Incremental checking stays at about 6 µs regardless of world size. A full
  rescan grows linearly and is already about 90 ms at 10k characters, beyond
  a game tick.

## Shadow world (`shadow.py`, `shadow_eval.py`)

`ShadowRouter` sits in front of two economies:

1. **Trigger.** The real world R carries a Σ-gate. When it rejects a
   request, the rejection flags the caller.
2. **Closure.** A policy chooses who is diverted along with the flagged
   caller: `singleton`, `interaction_closure(k)` (the connected component
   over in-game interaction edges of weight ≥ k at flag time), or `oracle`
   (the true ring, as an upper bound).
3. **Fork.** The shadow world S is a copy of R at the moment of the flag,
   with its own Σ-gate.
4. **Route and mirror.** Shadowed accounts run only in S. Every other
   request runs in R and is then mirrored into S, synchronously and in R's
   commit order, under the same request scope. Ids are therefore identical
   in both worlds. A mirrored request that succeeds in one world and fails
   in the other counts as a *divergence*. A two-party trade across the
   boundary is refused.
5. **Observe.** Each account sees only its own world.
   `compare_out_of_band(a, b)` models two accounts comparing notes outside
   the game, on profiles, the auction board, presence and their mail.

Two tests carry the most weight here. With nobody shadowed, the mirrored S
equals R store for store, ids included. A flagged account's real-world
profile stays exactly frozen.

**Ring incident.** 12 honest players and a ring of 4 (an attacker plus 3
confederates who direct 80% of their mail and trades inside the ring) play
on R. The attacker races a double sell (E2). The gate rejects the second
sell and flags the attacker. Play continues, and at the end every
confederate compares notes with the attacker. Each policy was run 100
times (`--shadow 100 --history H`). *Collateral* counts honest players
pulled into S.

| closure | H=10: detected | recall | collateral | H=40: detected | recall | collateral |
|---|---|---|---|---|---|---|
| singleton | 100 | 0.25 | 0 | 100 | 0.25 | 0 |
| interaction ≥ 8 | 100 | 0.25 | 0 | 74 | 0.59 | 0 |
| interaction ≥ 5 | 100 | 0.31 | 0 | **6** | **0.97** | **2.0** |
| interaction ≥ 3 | 70 | 0.61 | 0.5 | 0 | 1.00 | 11.9 |
| interaction ≥ 2 | 13 | 0.94 | 8.6 | 0 | 1.00 | 12 |
| oracle (true ring) | **0** | 1.00 | **0** | **0** | 1.00 | **0** |

Across all runs, the attacker was flagged in every run, there were no
false flags, and R and S had zero Σ-violations.

What this shows:

* **Within one world the split is invisible.** Accounts routed to the same
  world never see a difference, because that world is Σ-valid at every
  commit. With the true ring as the closure, confederates detect nothing in
  0/100 runs at no collateral cost.
* **A confederate outside the closure always detects it.** Once the
  attacker acts in S, its profile and mail differ from what a confederate
  in R sees. Detection is therefore 1 − Pr[the whole out-of-band
  component is inside the closure]. This is the game-world form of
  OSCAR-Net's cross-host bound.
* **Closure is an inference problem with a recall/collateral trade-off.**
  The interaction graph separates the ring better with more history
  (H=40, k=5: 6% detection at 2 collateral). A short history forces a
  choice between leaking and dragging honest players along. Better closure
  inference, such as RMT or alt-account graph detection, plugs directly
  into `ClosurePolicy`.
* **Mirroring is not free.** Real requests that touch state the ring
  changed in S (buying a listing the ring cancelled there) diverge: about
  2–7 per run. This divergence is invisible to the ring but is a cost to
  measure.

## Fake exploit success (`deception.py`, `deception_eval.py`)

Inside S, a shadowed account's Σ-violating transaction is first offered a
**hidden repair** before any rejection. The repair changes only what players
cannot see — item ids and the ledger — and leaves the projection π
(`observe.py`: item types, gold, presence, board, mail) untouched:

* an extra copy of an item becomes a fresh *honeytoken* item of the same type;
* a double sink is retagged to a fresh honeytoken;
* a gold imbalance is minted or sunk with reason `honeytoken`.

The shadow gate relaxes only the hidden constraint `legit_source`; the real
gate enforces it. When a π-determined constraint fails (a negative balance,
a character on two shards), no repair is possible and the transaction is
rejected.

`--deception 200` compares the attacker coalition's view across three runs
with the same interleaving: open (no gate), strict and deceive.

| | E1 | E2 | E3 | E5 | E6 | E4 | E7 |
|---|---|---|---|---|---|---|---|
| runs where the open exploit succeeds | 99 | 101 | 43 | 101 | 200 | 43 | 200 |
| deceive view = open view | **99** | **101** | **43** | **101** | **200** | 0 | 0 |
| oracle violations in S | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

In the ring incident, an attacker who retries the double sell after being
diverted is paid twice and stays undetected (30/30 under the true-ring
closure).

## Closure inference, baselines, limits

* `--closure 30` sweeps population (12, 48 honest), ring camouflage (share
  of ring interactions kept inside the ring: 0.8, 0.5, 0.3) and policies
  (singleton, interaction-count, mutual affinity, oracle). The true ring is
  never detected. A camouflaging ring (0.3) defeats the graph closures:
  detection is ≈1 at low collateral. Closure inference is the open problem.
* `--baselines`: per-table SQL constraints block only E2, E5 and E7. The
  Σ-gate blocks all eight classes. Σ-valid abuse (wash trading, RMT funnel,
  vendor bot) passes every state gate with 0 rejections and needs
  behavioural detection, which feeds `ShadowRouter.flag`.

## Containment without closure inference (`--taint`, `--mechanisms`, `--merge`)

Ring members now compare notes with the attacker after every one of their
own requests (a time-resolved distinguisher). Against that distinguisher,
closure guessing loses (`docs/formalization.md` §4.1–4.2):

- **Cheater pools and graph/affinity closures** are detected in 97–100% of
  runs. Theorem 14 shows that no closure built on signals the ring can
  camouflage does better than `c/n`.
- **Taint closure** (`taint_hops`) puts everyone who receives the proceeds
  into the shadow. That hides the split at the *end* of play, but the
  window between the flag and the first receipt is always caught (90–100%).
- **View export + copy-on-write migration** (`export=True, migrate=True`)
  works differently. Real-world readers see contained accounts' π-facts
  from S, and any request that would make one world write the other's
  account first moves the real-world party into S. With a **singleton**
  closure, live detection is **0.00 in every setting** (12/48 honest;
  bias 0.8/0.3; economic ring or pure observers), and both worlds pass the
  Σ-audit (Theorem 17).
- The price is the cross-world write closure: 41–55% of honest accounts
  over a 30-request incident. Theorem 18 shows that no coalition-agnostic
  zero-advantage mechanism can pay less. `migrate_hops` trades this against
  detection: at h = 1, 0.20 detection for 0.16 collateral share.
- **Merge-back** at incident close replays migrated accounts' S requests
  into R through the strict gate. 90–96% land, R stays Σ-valid, and value
  derived from the cheater is dropped (Theorem 20).

Requests in flight at fork time are synced into S all or nothing. A sync
that breaks Σ in S is undone and its parties are moved instead.

## Real bugs and real data (`--realbugs`, `--modelcheck`, `--realgraph`, `--hoprings`)

- **Real dupe bugs** (`realbugs.py`): eight closed issues from AzerothCore,
  Paper and pipeworks are replayed with the existing primitives only.
  - The Σ-gate blocks all seven Σ-violating cases, and its rejection
    count on the fixed versions is zero.
  - AzerothCore #9650 is a faucet abuse that is Σ-valid, so no state gate
    sees it.
  - Per-table SQL constraints miss the gold-conservation and resurrection
    cases (G1, G5).
- **Bounded exhaustive check** (`modelcheck.py`): this covers Theorem 17
  over every request sequence up to depth 4 (3.19M sequences, 12.7M
  states) with no counterexample. Export alone fails at depth 2, and no export fails at
  depth 1.
- **Real economy** (`realgraph.py`, TGB `tgbl-coin`): the migration
  closure grows epidemically when exchanges and routers count as players
  (48% of active accounts in a day). It is a handful of accounts per day
  (median 8; 0.02%) when the 100 service accounts are treated as mirrored
  infrastructure, the role vendors and auction houses play in a game.
- **Real Sybil rings** (`hoprings.py`, 907 Hop airdrop groups):
  - Median intra-ring interaction share is 0.54, so real rings
    camouflage at the levels that defeat closure inference.
  - The best graph closure recovers whole rings 73% of the time, at a
    p90 collateral of 200k accounts.

- **Real game economies** (`gamegraph.py`): the full router on two public game datasets.
  - Travian (one server, 30 days, 269,483 trades among 2,648 players): players trade
    directly, so the median closure of a random flagged sender is 1% of active players
    after one hour, 12% after six and 59% after 24 (83% when messages count as mail).
  - Alien Worlds (31 days, 671,750 token and item transfers, accounts labelled as bots):
    trade runs through a few contracts, so a labelled bot's median closure is 2 to 3
    accounts, and its 90th percentile is under 3% of active accounts with no exemption
    and under 0.3% with the 20 busiest accounts private.
  - No invariant check failed at 12,607 checkpoints over 600 replays.
  - Run `python -m aegis_testbed.gamegraph travian 200` and
    `python -m aegis_testbed.gamegraph alienworlds 200`; results are in
    `gamegraph_travian.json` and `gamegraph_alienworlds.json`.

The datasets are fetched by `fetch_data.sh` (checksums in
`data/checksums.txt`) and are not redistributed. TGB is CC BY-NC. The Hop
repository carries no licence and is used for research only.

The two game datasets are fetched by hand into `data/travian` and `data/alienworlds`:

- Travian: `Trades-Network-Graphml.rar` and `Messages-Network-Graphml.rar` from
  https://ial.eecs.ucf.edu/travian.php, extracted into `data/travian/trades` and
  `data/travian/messages`. No licence is stated; the authors ask for citation
  (Hajibagheri et al., SBP 2015). The server's certificate is not in the Windows store,
  so use a client with its own CA bundle and keep verification on.
  sha256 `28cd89e2…abe0dfb` (trades), `cd6333eb…ba37d64` (messages).
- Alien Worlds: `tlm_transfers.csv`, `nft_transfers.csv` and `label/3. Final_Label.csv`
  (saved as `final_label.csv`) from
  https://github.com/WONCHEOL-JEONG/Dataset-for-Detecting-Bots-in-Web3-P2E-Games
  (CC0; Jeong, Choi and Yoon, AFT 2026).
  sha256 `79871a7f…6977ee1`, `108b9456…4b3a61e`, `049d3b78…0ccb529`.

## Shadow doubles (`chat.py`, `chat_eval.py`)

A player outside the closure whom the attacker whispers is answered by a
*double* in S. A backend proposes k replies. An extractor turns each reply
into claims over π, and a candidate with unparsed factual text is rejected.
The first all-true candidate is sent; otherwise a claim-free deflection is
sent. The probe asks the double about gold, items, listings, shard and mail,
changes that state, and asks again.

| backend (mock, 200 conversations) | conversations with a contradiction | deflection rate |
|---|---|---|
| prompt-only | 200 | 0 |
| prompt-only + gate | 0 | 0.575 |
| grounded | 143 | 0 |
| grounded + gate | 0 | 0.013 |

The mocks only exercise the pipeline. `AnthropicBackend` runs the same
probe on Claude: `--chat-llm N`. It needs credentials and costs money.

## Frontier-model evaluation (paid, capped: `judges.py`, `cost_ledger.json`)

Every call is priced from reported usage and written to a ledger. Calls
stop at `AEGIS_LLM_CAP_USD` (default $60). Only synthetic testbed logs are
sent. Outputs are used for evaluation only and never for training.

- **Coalition distinguisher** (`llm_eval.py`).
  - Against the cheater pool, 4 models (GPT-6.1-terra, GPT-6-astra,
    Claude Sonnet 5.5, Claude Opus 5.5) reach AUC 0.90–0.95.
  - Against export + migration at n = 120/120, AUC is 0.45–0.52, with a
    one-sided 95% upper bound ≤ 0.58 (`tost_auc`).
  - A strategy hint does not change this. Results are in
    `llm_eval_paid.json` and `llm_eval_paid_hint.json`.
- **Cross-family shadow double** (`cross_chat.py`). One family plays the
  double; the other plays an adaptive attacker that gives a final verdict.
  - v1 (claim forms): the gate leaves 0 contradictions in 120 gated
    conversations (`cross_chat_results.json`).
  - v2 (acting double, free text with an LLM claim extractor): the strong
    attacker's suspicion drops from 0.78 to 0.53 (`cross_chat_v2.json`).
  - v3 (history-consistent double, Definition 5′, `history.py`): suspicion
    reaches 0.50 (`cross_chat_v3.json`). The remaining cost is a deflection
    rate of about 0.3.

```
python -c "from aegis_testbed import cross_chat as c; c.run(30, 'cross_chat_v2.json', configs=c.CONFIGS_V2, workers=6)"
```

## Full run

```
python -m aegis_testbed --seeds 200 --workload 50 --bench --shadow 100 \
    --deception 200 --closure 30 --baselines --chat 200 --json results.json
```

`results.txt` / `results.json` hold the last full run. The theory these
experiments check — definitions, theorems, proofs, and what is still open —
is in [docs/formalization.md](docs/formalization.md).

## Limits

* This is a single-process simulation of a back end, not a networked
  server. Latency and client-side cheats are out of scope.
* Chat results come from mock backends; a real-model run and an
  independent judge are still to do.
* Release from S and merge back to R are not modeled.
* Σ is hand-written Python, not a Datalog± engine.
