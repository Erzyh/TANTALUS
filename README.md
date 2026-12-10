# TANTALUS

The testbed, the proofs, the engine prototype, the result files and the test
suite of
*TANTALUS: Provably Consistent Containment of Colluding Accounts in
Shared-State Systems*.

## Layout

| Path | What it is |
|---|---|
| `testbed/aegis_testbed/` | Python testbed (see below for its parts) |
| `testbed/tests/` | 290 unit and property tests |
| `formal/Mirror.lean` | Lean 4 proofs (core library only, no `sorry`) for an abstract router with arbitrary accounts, schedules and writes, and keys that may have several owners: the mirror invariant (`mirror`), single-world realizability of every labelled run (`realizable`), realizability by the unrepaired server up to hidden facts (`realizable_observably`), and three runs that no single-world execution produces when migration, validation or export is dropped; check with `lean -o Mirror.olean Mirror.lean` in `formal/` (the other files import it; set `LEAN_PATH=.`) |
| `formal/Repair.lean` | Lean 4 proofs of the deceptive-repair theorem: existence (`repair_exists`), impossibility (`no_repair`) and locality (`repair_local`: the repair keeps every fact of every identifier the transaction did not touch) |
| `formal/Services.lean` | Lean 4 proof that services of a language whose guards and replies read only the projection cannot depend on hidden identifiers (`services_blind`), and that the router's runs are then observably runs of one server that never repairs (`realizable_unrepaired`), with no assumption left about the services |
| `formal/Checker.lean` | the run-time checker's guards as Lean functions with soundness proofs (`move_sound`, `shadow_sound`, `real_sound`, `both_sound`, `reroute_sound`: an accepted transition is a step of the model), and a `main` that runs them on a logged trace |
| `formal/Coupling.lean` | Lean 4 proof of schedule coupling (`coupling`, `coupling_fork`): requests run in segments between suspension points, the router runs every segment on S where the schedule resumes it and commits in R what agrees outside the contained accounts, and under every schedule its labels (reads and outcomes) equal those of one unmonitored server under the same schedule; assumes that a segment acts alike on states with the same projection |
| `testbed/aegis_testbed/conformance.py`, `scripts/conformance_run.py` | run-time check that every transition of the Python router is a step of the Lean model: each execution in S is compared with an independent execution on a copy of S, again after renaming every item identifier, and every repair must keep the projection and the hidden invariants; with `--verified` every transition is also decided by `formal/Checker.lean`; results in `testbed/conformance_*.json` |
| `testbed/aegis_testbed/levers.py`, `realtrace.py` | collateral at scale, mail delay, concurrent and long incidents, periodic closure of incidents (`stream_sweep`), and the router replaying real `tgbl-coin` transfers under the write-closure rule |
| `testbed/aegis_testbed/equiv.py` | paired incidents against the unmonitored server, racing probes, the claw-back baseline and the attacker that spreads shadow value (`equiv_results.json`) |
| `testbed/scripts/clawback_long.py`, `autoclose.py` | claw-back against TANTALUS at 80 and 160 post-flag actions (`equiv_results.json`, key `clawback_long`), and the rule that closes an incident when C reaches a size (`autoclose_results.json`) |
| `testbed/scripts/wide_pairs.py` | the paired comparison with the unmonitored server on seeds 200 to 1,199 of every cell, which the reported studies do not use (`wide_pairs.json`) |
| `testbed/scripts/rerun_sweeps.py`, `rerun_mc.py` | every sweep that needs no paid API, and the exhaustive checks (`modelcheck_twin*.json`) |
| `testbed/results_reject_first/` | result files of the earlier rule (gate rejection returned, validation by one execution at commit, write-closure migration), on which the language-model runs were made |
| `testbed/aegis_testbed/statdist.py` | statistical distinguishers trained on the ring's observations (`statdist_results.json`) |
| `testbed/scripts/save_sources.py` | writes the real-bug table, the export-only checks and the Hop graph size |
| `testbed/scripts/` | randomized stress search over concurrent requests (`stress.py`, `stress_big.py`; results in `testbed/stress_results.txt`) |
| `testbed/docs/formalization.md` | working notes that map each claim to code and to a test |
| `prototype/` | real-engine prototype on Luanti 5.18 (see below for its parts) |
| `reproduce.py` | one command that regenerates every unpaid result |

The testbed in `testbed/aegis_testbed/` contains:
- the game backend and economy, with switchable flaws
- the Σ-gate and the deceptive repair
- the shadow router, with view export, admission of the first violation, execution in step, the commit in both worlds, copy-on-write migration and merge-back
- the payments ledger
- the model checker
- the baselines and ablation
- the language-model and chat experiments

The real-engine prototype in `prototype/` contains:
- the Σ-gate mod
- the copy-on-write shadow mod
- the scenario harness
- the runner

## Reproduce

```
python reproduce.py            # several hours: tests, sweeps, short exhaustive checks, engine
                               # (the sweeps at 768 and 3,072 players and the real-transfer replay dominate;
                               #  `python testbed/scripts/rerun_sweeps.py comparison_results ablation_results` reruns single sweeps)
python reproduce.py --full     # adds the depth-4 and two-prefix interleaved checks, with and without
                               # value that exists only in S (`--seeded`, `conformance_*_seeded.json`; several hours)
python reproduce.py --paid     # adds the language-model runs (needs ANTHROPIC_API_KEY / OPENAI_API_KEY)
```

- **Scheduling:** the testbed's scheduler and every sweep are seeded and deterministic.
- **Paid runs:**
  - Results are stored in `testbed/llm_eval_paid*.json`, `agent_eval.json` and `cross_chat*.json`, so the reported numbers can be recomputed without re-asking.
  - These runs were made with the earlier rule and were not repeated for the present mechanism; the paper reports them as such.
  - The per-family spending caps live in `testbed/aegis_testbed/judges.py`.
  - Only synthetic testbed logs are sent to the providers.
- **Engine prototype:**
  - It expects `prototype/vendor/`, which is not part of this repository.
  - That folder holds the official Luanti 5.18.0 win64 release (sha256 `bebce52b58555d8208bf16767d0717788479fef23c35ec8d7bf287774d641835`).
  - It also holds git checkouts of minetest_game, pipeworks, basic_materials, xcompat and fakelib. The pipeworks commits used are listed in `prototype/run_prototype.py`.

## External data

The data are fetched by `testbed/fetch_data.sh`, which also writes checksums. They are not redistributed.

- **TGB `tgbl-coin`:** CC BY-NC, used for non-commercial research.
- **Hop Protocol Sybil reports:** no licence file, used for research only.

## Licence

The code in this repository is released under the MIT licence (`LICENSE`).

## Licences of third-party components

| Component | Code | Media |
|---|---|---|
| Luanti engine | LGPL 2.1+ | – |
| minetest_game | LGPL 2.1+ | CC BY-SA 3.0 |
| pipeworks, basic_materials | LGPL 3.0 | CC BY-SA 4.0 |
| xcompat, fakelib | MIT | – |

Third-party sources are used unmodified.
