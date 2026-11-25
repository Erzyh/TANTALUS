# AEGIS — formalization draft

*Working draft for the TIFS submission. Each definition and claim below
names the code that implements it and the test or experiment that checks
it. Proofs are given at the level of detail the final paper needs. Gaps are
marked **Open**.*

---

## 1. Setting

### 1.1 World state, projection, constraints

A **world state** `I` is a finite instance over two vocabularies:

* **Object facts** (stored per location `L ∈ {char:s/c, mail:m, auction:l}`):
  `holds(L, i)`, `type(i, τ)`, `gold(L, g)`, `on(s, c)`,
  `listing(l, c, i, p, state)`, `mail(m, from, to, items, g)`.
* **Hidden facts**: item/row identifiers (as opposed to types), and the
  economy ledger `minted(i, r)`, `sunk(i, r)`, `mintGold(n, r)`,
  `sinkGold(n, r)` with reasons `r`.

The **observation projection** `π` maps `I` to what a player can read. It
contains every character's profile (shard, gold, multiset of item *types*),
the auction board as `(seller, type, price)` tuples, presence, and the mail a
player sent or received, again as types and gold. It drops item and row ids
and the ledger. For a coalition `K`, `π_K(I)` is the joint view.
*Code:* `observe.py`.

**Assumption A-π (hidden ids).** Players cannot observe item-instance
identifiers or the ledger. This holds for most MMOs, where items of a type
look alike. Where items carry visible serials, Theorem 5 applies only to
unserialized items. *(Threat-model assumption; discuss in the paper.)*

**Constraints** `Σ` (`gate.py`):

| constraint | form | π-determined? |
|---|---|---|
| item_single_location | holds(L₁,i) ∧ holds(L₂,i) → L₁=L₂ | no |
| item_provenance | holds(L,i) → ∃r minted(i,r) | no |
| no_resurrection | ⊥ ← holds(L,i) ∧ sunk(i,·) | no |
| no_vanish | minted(i,·) ∧ ¬sunk(i,·) → ∃L holds(L,i) | no |
| mint_once, sink_once | at most one minted/sunk fact per i | no |
| gold_conservation | Σ_L gold(L) = Σ mintGold − Σ sinkGold | no |
| legit_source | ⊥ ← minted(·, r) ∧ r ∉ LEGIT | no (hidden) |
| balance_range | ⊥ ← gold(L,g) ∧ (g<0 ∨ g>2³¹−1) | **yes** |
| char_single_shard | on(s₁,c) ∧ on(s₂,c) → s₁=s₂ | **yes** |

**Definition 1 (π-determined).** A constraint `σ` is *π-determined* if
`π(I) = π(J)` implies `I ⊨ σ ⇔ J ⊨ σ`. Write `Σ_π` for the π-determined
part of `Σ`.

### 1.2 Requests, services, gate

A request `q = (a, op, args, ρ)` names a caller `a`, an operation, its
arguments, and a request scope `ρ`. A service runs `q` as a sequence of
transactions `Δ₁ … Δ_k`, with yields (I/O points) between them. A
*patched* service has `k = 1` after its last read. A *flawed* service may
split one logical operation across several transactions or read before a
yield and write after it.

**Assumption A-det.** Given the pre-state, the arguments and the scope `ρ`,
a service is deterministic, including the ids it allocates (`World.alloc`
derives ids from `ρ`).

The **gate** `G` commits `Δ` at state `I` iff `I ⊕ Δ ⊨ Σ`. Operator
restores are gated too: a restored state must satisfy `Σ`
(`World.restore`).

---

## 2. Integrity

**Theorem 1 (state invariant).** Under `G`, every committed state, restores
included, satisfies `Σ`.
*Proof.* Induction on commits. The initial state is empty, and setup grants
are gated. A transaction commits only when its post-state satisfies `Σ`; a
restore is undone unless its result satisfies `Σ`. ∎
*Checked:* `test_gate.py::test_gate_blocks_*`; scripted and 200-interleaving
fuzzing of E1–E8 with crashes gives 0/200 oracle-flagged runs per class.

**Theorem 2 (locality).** If `I ⊨ Σ`, the incremental gate decides `Δ` in
`O(|Δ|)` time, independent of `|I|`.
*Proof.* Every constraint except `gold_conservation` is keyed by an item id
or a character id. In a Σ-valid `I` each key has at most one location
(shard), so the merged location set of a key that `Δ` touches has size at
most `1 + |Δ_key|`. Conservation compares two running totals that `Δ`
updates in `O(|Δ|)`. `legit_source` reads only the ledger entries in `Δ`. ∎
*Checked:* the differential test (`test_incremental_gate_matches_full_rescan`)
compares the incremental and full-rescan gates over flawed workloads and
fuzzed scenarios and finds identical verdicts on every transaction. The
incremental check takes 6–7 µs from 100 to 10,000 characters; a full rescan
grows linearly (0.8 → 97 ms).

**Proposition 3 (fail-closed; atomicity is necessary).** Let a logical
operation run as `Δ₁ … Δ_k`, and suppose some prefix state
`I ⊕ Δ₁ ⊕ … ⊕ Δ_j` (with `j < k`) violates `Σ`. Then under any per-commit
gate the operation fails in *every* execution, crashing or not. Any
mechanism that admits the operation and still guarantees `Σ` after a crash
at `j` must roll back `Δ₁ … Δ_j`, which is to say it makes the segment
atomic.
*Proof.* A per-commit gate must reject `Δ_j`, because committing it would
expose a Σ-invalid state to a crash at `j`. The rest follows from the
definition of atomicity. ∎
*Checked:* E3/E4 under the gate fire in 146/200 runs, while only 43 contain
a crash. Under honest load, `mail_nonatomic` loses 628 requests. The gate
turns integrity loss into availability loss; it does not repair
non-atomic code.

**Baseline.** Per-table SQL constraints (UNIQUE within one table or
database, CHECK on gold, a partial UNIQUE on sinks) block only E2, E5 and E7.
The other five classes cross tables or databases or are conservation
violations (`baselines.py`, `--baselines`).

**Limit.** Σ-valid abuse — wash trading, RMT funnels, vendor bots — passes
every state gate (0 rejections). Behavioural detectors must flag it. They
plug into the same pipeline through `ShadowRouter.flag`.

---

### 2.1 Real duplication bugs, replayed (`realbugs.py`, `--realbugs`)

These eight cases come from closed issues and fix PRs in three open-source
game servers. Each one re-implements the *mechanism* described in its
issue or PR; no server code is copied. Every case uses only the world's
existing primitives: characters, plus pseudo-locations for the ground, a
loot container or a tube; items; gold; the ledger; and loads from
persisted rows. Σ was not changed to accommodate them.

| case | source | mechanism | buggy | Σ-gate | SQL per-table |
|---|---|---|---|---|---|
| G1 | AzerothCore #21394 | looted container gold reloaded on relog | gold_conservation | blocked | missed |
| G2 | AzerothCore #6943 | wrong loot row deleted, container refilled | item_duplicated | blocked | blocked |
| G3 | AzerothCore #9650 | one recovery row redeemed twice | Σ-valid | not blocked | not blocked |
| G4 | Paper #12611 | /give dupe via cancelled drop event | item_duplicated | blocked | blocked |
| G5 | Paper #3989 | instant-death potion dropped before consume | item_resurrected | blocked | missed |
| G6 | pipeworks #92 | items dragged from a broken tube | item_duplicated | blocked | blocked |
| G7 | pipeworks #130 | vacuum tube / player pickup race | item_duplicated | blocked | blocked |
| G8 | pipeworks #118/#119 | chest dug while its inventory is open | item_duplicated | blocked | blocked |

- **Σ-gate:** blocks all 7 Σ-violating cases, and rejects nothing in the
  fixed versions.
- **G3 is out of reach:** it is a *faucet* abuse in which every step is
  ledgered, so no state invariant can see it (§2, Σ-valid abuse).
- **Per-table SQL constraints:** miss G1 and G5, where the bug shows up
  only as a cross-table conservation or resurrection fact.
- **Not replayed:** AzerothCore #2721 ("possible money dupe in
  mailhandler"), because its text does not describe the mechanism.
- **Positioning against prior work:** runtime invariant guards against
  DeFi exploits already exist (Trace2Inv, FSE 2024; Solythesis,
  PLDI 2020). The gate's novelty is therefore narrowed to
  item-identity invariants on a non-blockchain game backend, used as the
  trigger of containment.

## 3. Deception: projection refinement

**Definition 2 (hidden repair).** A *hidden repair* of a state `J` is a
state `J'` that differs from `J` only in hidden facts (ids, ledger), so that
`π(J') = π(J)`.

**Theorem 4 (repair exists iff the observable part holds).** Let `I ⊨ Σ`
and let `Δ` be any transaction.
(a) If `I ⊕ Δ ⊨ Σ_π`, there is a hidden repair `J'` of `I ⊕ Δ` with
`J' ⊨ Σ ∖ {legit_source}`. It is computable in `O(|Δ|)`.
(b) If `I ⊕ Δ ⊭ Σ_π`, no state with the same projection satisfies `Σ`.
*Proof.* (b) follows from Definition 1. For (a), take the repair of
`deception.py`. Each extra copy of a duplicated id becomes a fresh id of the
same type, minted with reason `honeytoken`. Each extra sink of an id is
retagged to a fresh id that is minted once and sunk once. Held copies of
sunk ids are renamed. Minted ids held nowhere are sunk. Finally the exact
gold difference is minted or sunk. Each step changes only ids and ledger
entries, keeps the per-location type multisets and gold (so π is
unchanged), and discharges one constraint without breaking another. Every
new ledger entry has reason `honeytoken`, so only `legit_source` is left
violated. The touched keys are those in `Δ` plus fresh ones. ∎

**Corollary 5 (fake success is indistinguishable).** Let a shadowed
coalition `K` fire an exploit whose transitions all satisfy `Σ_π`. In `S`
(gate = `Σ ∖ {legit_source}` plus hidden repair), the coalition's view
`π_K` is identical to its view on an unguarded server where the exploit
succeeded. Moreover, `π_K(S)` is the projection of a fully Σ-valid world:
relabel honeytoken reasons to a legitimate source, which π cannot see.
*Checked (`--deception 200`):* identical views in 99/99, 101/101, 43/43,
101/101 and 200/200 firing runs for E1, E2, E3, E5 and E6, with 0 oracle
violations. E4 (a character on two shards) and E7 (a negative balance)
violate `Σ_π`, so repair is refused in every run, as Theorem 4(b) predicts.
In the ring incident, an attacker who retries the double sell inside `S` is
paid twice in 30/30 runs and is not detected.

---

## 4. Shadow world

**Definition 3 (routing, mirroring).** When account `x` is flagged, a
closure policy chooses `C ∋ x`, and `S` is forked from `R`. Requests of
callers in `C` run in `S` only. Every other request runs in `R` and is then
replayed in `S` in the same scheduler step (so in `R`'s commit order) under
the same scope `ρ`. A two-party trade across the boundary is refused.
*Code:* `shadow.py`.

**Theorem 6 (mirroring fidelity).** If `C = ∅`, then `S_t = R_t` at every
step, including all ids.
*Proof.* Induction on `R`'s commits, using A-det and the same scope `ρ`. ∎
*Checked:* `test_mirror_reproduces_real_world_exactly`, with store-for-store
equality over 10 seeds.

**Lemma 7 (frozen footprint).** After `x ∈ C` is flagged, `x`'s profile
in `R` never changes.
*Proof.* Only `x`'s own requests change `x`'s inventory or gold. Others
reach `x` only by mail (which sits in the inbox) or by trade (refused at
the boundary). ∎ *Checked:* `test_flagged_account_is_frozen_in_the_real_world`.

**Definition 4 (coalition distinguisher).** A coalition `K` pools its
members' transcripts out of band. `D ∈ D_cons^K` decides from whether the
pooled transcript is *single-world realizable*: some Σ-valid trajectory must
explain every member's observation at every step.

**Theorem 8 (same-side indistinguishability).** If `K ⊆ C` or `K ∩ C = ∅`,
`Adv_D = 0` for every `D ∈ D_cons^K`.
*Proof.* All members read one world. `R` is Σ-valid (Theorem 1). Every
state of `S` is the projection of a Σ-valid world (Corollary 5). Boundary
refusals and mirrored requests that diverge are failures an honest server
can also produce. ∎
*Checked:* the oracle closure gives 0/100 detections at every history and
camouflage level tested.

**Theorem 9 (split detection).** Suppose `K ∩ C ≠ ∅` and `K ⊄ C`, and some
`a ∈ K ∩ C` commits, after the flag, a transition that changes `a`'s
profile. Then the pooled transcript is not single-world realizable, and
`D_cons^K` detects with probability 1.
*Proof.* A member `b ∈ K ∖ C` reads `a`'s profile in `R`, where it is frozen
(Lemma 7). `a` reads its own profile in `S`, where it has changed. One world
gives both readers the same profile. ∎

**Corollary 10 (shadow trilemma).** No shadow mechanism has all three of:
(i) *real-world integrity* — `R` contains no effect of a shadowed account's
post-flag actions; (ii) *agency* — shadowed accounts can change what others
observe; (iii) indistinguishability against every coalition. Giving up (i)
means exporting phantom facts into the real world. Giving up (ii) means
freezing the cheater, which is detectable in its own way.

**Corollary 11 (closure is the whole game).** For a coalition `K` drawn
from any distribution, `Pr[detect] = Pr[K ∩ C ≠ ∅ ∧ K ⊄ C ∧ footprint]`.
Closure design therefore maximises `Pr[K ⊆ C]` subject to the collateral
`E|C ∖ K|`.
*Checked (`--shadow`, `--closure`):* singleton closures (cheater pools) are
detected in 100% of runs; the oracle closure in 0%. Interaction-count and
mutual-affinity closures trace a recall/collateral frontier that shifts
with history length (with H = 40 and k = 5, 6% detection at 2.0
collateral). A camouflaging ring (bias 0.3) defeats both closures: at
negligible collateral, detection goes back to ≈1. **Open:** better closure
inference from richer behavioural signals; an adversarial lower bound on
recall at a fixed collateral.

### 4.1 How much closure can buy: a lower bound and a matching construction

Corollary 11 reduces detection to closure recall. This subsection bounds
recall from above for any closure that reads behaviour the ring can shape,
and gives a closure that escapes the bound for the members whose role is
economic.

**Definition 6 (anonymity set).** Fix the flagged account `x` and a ring
`K = {x} ∪ M`, `|M| = m`. A set `A ⊇ M` of `n` accounts is an *anonymity
set* for a closure policy `Φ` if the distribution of `Φ`'s input (the
pre-flag history) is invariant under every permutation of `A`. A ring that
camouflages perfectly makes its members look like `n − m` honest players.

**Theorem 14 (camouflage lower bound).** For any closure policy `Φ`,
possibly randomised, with expected coverage `c = E|C ∩ A|`,
`Pr[M ⊆ C] ≤ c / n`. If `|C ∩ A| ≤ c` always, `Pr[M ⊆ C] ≤ C(c,m)/C(n,m) ≤ (c/n)^m`.
Hence, under Theorem 9, `Adv ≥ (1 − c/n) · Pr[footprint]`, and driving the
advantage to `ε` costs expected collateral at least `(1 − ε)n − m`.
*Proof.* By invariance every `m`-subset of `A` is equally likely to be `M`
given `|C ∩ A| = k`, so `Pr[M ⊆ C | k] = C(k,m)/C(n,m) = ∏_{i<m}(k−i)/(n−i) ≤ k/n`.
Take expectations. ∎
The bound is tight: `Φ` that shadows all of `A` with probability `c/n` and
`{x}` otherwise attains it. *Observed:* graph closures fall to the singleton
line at bias 0.3 (`--closure`, `--taint`).

**Definition 7 (taint closure).** With radius `h`, an account that
receives value (an item or gold, by mail or trade) from a shadowed account
at depth `d < h` joins `S` at depth `d + 1` *before* the transfer runs.
Flag-time closure members have depth 0. *Code:* `ShadowRouter(taint_hops=h)`.

**Theorem 15 (economic completeness).** Call `y ∈ M` *economic* if, after
the flag, `y` receives value whose transfer chain from `x` has at most `h`
hops. Under taint closure every economic member is in `S` before its first
such receipt, whatever the pre-flag history looks like. Camouflage does not
help: the bound of Theorem 14 applies only to members with no such chain.
*Proof.* Induction on the chain. The first hop is a transfer from a
depth-0 account, so the receiver joins at depth 1 before the transfer
commits. Each later hop is a transfer from depth `d < h`. ∎

**Corollary 16 (what is left).** Let `O = M ∖ economic` (pure observers).
Against a time-unrestricted end-of-play comparison,
`Adv ≥ (1 − c/n) · Pr[O ≠ ∅ ∧ footprint]`, and taint closure alone attains
`Adv = Pr[O ⊄ C ∧ footprint]`. Two costs remain and the paper must report
both. (a) *Collateral*: honest receivers of shadowed value join `S`; a ring
can inflate this (gift spraying), but only by sending value it believes is
real. (b) *Exposure window*: an economic member is in `R` between the flag
and its first receipt, and a timestamped comparison inside that window
detects the split (Theorem 9 applied to the window).

*Checked (`--taint 30`, ring of 4, H = 20; `tests/test_taint.py`):*

| setting | policy | detected | via economic | via observer | collateral |
|---|---|---|---|---|---|
| 3 economic, bias 0.3, 48 honest | singleton | 1.00 | 1.00 | — | 0 |
| | affinity ≥ 0.25 | 1.00 | 1.00 | — | 0 |
| | taint h=1 | **0.00** | 0.00 | — | 2.40 |
| | taint h=2 | 0.00 | 0.00 | — | 6.10 |
| 1 economic + 2 observers, bias 0.3, 48 honest | taint h=1 | 0.93 | **0.00** | 0.93 | 2.43 |
| 1 economic + 2 observers, bias 0.8, 12 honest | taint h=1 | 0.60 | 0.00 | 0.60 | 0.67 |

**Correction under a time-resolved distinguisher.** The table above
compares notes once, at the end of play. When ring members compare after
every one of their own requests (`live=True`, the default since), taint
closure is detected in 90–100% of runs in every setting: the exposure
window of Corollary 16(b) is always used. Taint closure is therefore not a
containment mechanism on its own. It survives only as the
`migrate_hops`-bounded special case of §4.2.

Taint closure removes detection through economic members at every
population and camouflage level tested. Observers are caught only when they
happen to receive value (bias 0.8, small population); otherwise they detect,
as Theorem 14 predicts. On average 1.5–2.8 ring members spent a nonzero
window in `R` after the flag (the exposure of Corollary 16(b)). Σ-audits of
`R` and `S` are clean in every run. **Open:** a time-resolved coalition
distinguisher; gift-spraying adversaries; static provenance taint over the
pre-flag ledger to shrink the window.

### 4.2 Escaping closure inference: view export and copy-on-write migration

Theorem 14 says that guessing the coalition is a losing game against
camouflage. The construction below needs no guess.

**Definition 8 (view export).** A reader in `R` sees each *shadowed*
account's π-facts (profile, location, its listings, mail to or from it) as
they are in `S`. `R`'s state is not changed. Only the *view* of contained
accounts is exported. *Code:* `ShadowRouter(export=True)`, `v_profile`,
`v_board`, `v_presence`, `v_mail`.

**Definition 9 (copy-on-write migration).** Before a request makes one
world write an account that lives in the other world, the `R`-side party
moves into `S`. Three cases trigger the move. A shadowed caller that mails,
trades with, or buys from an `R` account moves that account. An `R` caller
that trades with a shadowed account, or buys one of its `S` listings, moves
itself. Mail *to* a shadowed account is mirrored and moves no one.
Requests still in flight at fork time are synced into `S` all or nothing:
a sync that would break Σ in `S` is undone and its parties are moved
instead. *Code:* `migrate=True`, `_migrate`, `_sync_window`.

**Definition 9′ (commit-time recheck).** Definition 9 decides migration when
a request *starts*. A request can be suspended between its start and its
commit, for example while waiting on a bank call or a database round trip.
Meanwhile two things can happen: a contained account may change the same
state in `S`, or the caller itself may be migrated by another request. The
recheck closes both gaps.

At commit, an `R` transaction of a non-contained caller is validated
against `S`, optimistic-concurrency style. If a pre-image it overwrites (a
gold balance, an item, a listing state, a mail) differs from `S`'s current
value, or the caller is now contained, the transaction is rolled back. The
caller moves into `S`, and the request runs there as a new request, so
Definition 9 applies to it again.

Two kinds of write are exempt:
- writes to private keys (Lemma 21's `H`);
- blind credits to contained accounts by inbound-only methods (mail,
  transfer), whose outcome does not depend on the credited value.

*Code:* `World.precommit`, `ShadowRouter._precommit`, `CrossWorldConflict`.

*Found by the invariant audit.* Without the recheck, the per-commit
Lemma 21 audit fails in 1 of 30 runs at 48 honest players. The failing
schedule: honest `y` starts buying `z`'s listing, a contained account buys
the same listing in `S`, `z` migrates, and `y` commits in `R`. A second
schedule, in which the caller migrates mid-request, appeared once the
first was fixed. Both are reproduced as unit tests
(`test_commit_time_recheck_closes_the_interleaving_hole`). They are found
exhaustively by the interleaved model check (§4.3).

**Lemma 21 (mirror lemma; replaces assumption A-mirror).** Let `C_t` be the
contained accounts, and let `H` be the *private keys*: state that no reader
other than its owner can observe, such as a merchant's balance or a
custodial ledger. Let `D_t` be the set of keys on which `R` and `S`
disagree. Assume:

- **(L1) Determinism and scoped ids.** A service's effect is a function of
  the state it reads, and ids are allocated per request scope (A-det).
- **(L2) Footprint locality.** A request reads only the accounts and
  objects it names: its caller, counterparties, listings and mails. It
  reads no world-wide aggregate, unless the aggregate is *replayed*: the
  mirror in `S` reads the value the `R` execution read.
- **(L3) Slack on private keys.** For every mirrored request `q` and every
  private key `k` in `q`'s footprint, `q`'s outcome and its writes outside
  `H` are the same for every value `k` can hold in either world. For
  example, a merchant's balance always covers a refund.

Then under export, migration and the commit-time recheck (Definitions 8,
9, 9′), `D_t ⊆ C_t ∪ H` at every commit.

*Proof.* By induction on commits. Initially `S` is a copy of `R`. Consider
first a commit of a contained caller in `S`. Definition 9 moves every
non-private account it writes into `C` first, so `D` grows only inside
`C ∪ H`. Next, consider an `R` commit by a non-contained caller `y`. Its
footprint `F` is local (L2).

- If `F ∩ C = ∅`, then `F ∩ D ⊆ H`. By (L1) and (L3) the request has
  equal effects in `R` and in its mirror in `S`.
- If `F ∩ C ≠ ∅`, Definition 9 moves `y` at start, unless the method is
  inbound-only. Inbound-only methods write only blind credits to `C`.
- If `C` grew while `y` was suspended, Definition 9′ aborts the `R`
  transaction, because the pre-image differs or the caller moved, and
  re-runs it as an `S` request, which is the first case.

Replayed aggregates read the same value in both worlds. ∎

**Lemma 22 (service accounts; replaces assumption A-svc).** A service
account `s` with many counterparties needs no migration exactly when its
state is private and satisfies (L3). Examples are a vendor, a custodial
exchange, or a merchant whose balance and order book customers cannot read.
Then `s ∈ H`, and Lemma 21 applies with `s` mirrored. Otherwise there are
two cases:

- **(a) `s`'s aggregate is π-visible** (a public pool reserve or quote).
  Then `s` is an ordinary key: a contained write moves `s`, and every later
  counterparty of `s` moves with it (collateral, Theorem 18).
- **(b) `s` is private but outcome-sensitive** (a hidden AMM reserve that
  prices swaps). Then (L3) fails, and `Adv > 0` (Proposition 23).

*Consequence for the chain data (§4.3).* Treating the top-degree accounts
of tgbl-coin as mirrored infrastructure is sound for custodial exchange
hot wallets. It is not sound for AMM pools, which are case (a) or (b). The
chain numbers are therefore an estimate of graph structure, as stated.

**Proposition 23 (each condition is necessary).** Dropping any one
condition of Lemma 21 gives a coalition positive advantage. Each case is
witnessed in the testbed:

| condition dropped | witness | invariant broken / live detection |
|---|---|---|
| Definition 9′ (recheck) | concurrent buyout of a listing that a contained account also buys | 13% / 7% of runs; first counterexample after 1,161 interleaved pairs (§4.3) |
| (L2) aggregate replay | vendor price falls with world-wide sales; contained sales lower `S`'s price | 47–93% / 7–10% of runs (ablation, §4.7) |
| (L3) slack | merchant balance below a refund after a contained refund drains it in `S` | constructed trace: refund succeeds in `R`, fails in `S` (`test_private_service_without_slack_diverges`) |
| Lemma 22 (b) | hidden AMM-like pool whose reserve prices swaps | 90% / 87% of runs (payments) |
| Lemma 22 (a), handled | public pool: migrated, Adv = 0 | 0% / 0%; collateral 0.72 → 0.91 |

The live column understates the advantage: the ring's pooled distinguisher
only sees accounts it compares. "Invariant broken" means a coalition that
includes the diverged account sees the split.

**Theorem 17 (coalition-agnostic indistinguishability).** Assume (L1)–(L3)
of Lemma 21. Then with export, unbounded migration and the commit-time
recheck, `Adv_D = 0` for every coalition `K` and every time-resolved
`D ∈ D_cons^K`, *whatever the flag-time closure* (a singleton suffices).
*Proof.* Invariant: for every account `t ∉ C_t` (not shadowed at time
`t`), `π_t(R) = π_t(S)`. This is Lemma 21 restricted to π-visible keys,
which excludes `H`. An `S` request that would write `t` first moves `t`
(Definition 9). An `R` request that would make `S` semantics write a
shadowed account moves its caller. In-flight requests are synced or moved.
Every reader's view is then `π(S)` restricted to shadowed accounts and
`π(R) = π(S)` elsewhere, i.e. `π(S)`. `π(S)` is the projection of a
Σ-valid world (Corollary 5), so the pooled transcript of any coalition, at
every step, is single-world realizable. ∎
*Checked:* `--mechanisms 30`. Live detection is **0.00 in all 8 settings**
(12 or 48 honest players; bias 0.8 or 0.3; ring = 3 economic members or
3 pure observers) with a singleton flag-time closure, and the Σ-audits of
`R` and `S` are clean. Under the same live distinguisher, cheater pools and
affinity closures are detected in 97–100% of runs, taint in 90–100%, and
export alone in 37–60%. Export without migration leaks through the
written-account channel (profile, board), which is exactly what
Definition 9 closes.

**Theorem 18 (collateral optimality).** Let `I` be the set of accounts
that, after the flag, wrote or were written across worlds. Every mechanism
that (i) keeps `R`'s state integrity, (ii) does not depend on knowing `K`,
and (iii) achieves `Adv = 0` against every coalition, must serve every
`y ∈ I` from `S`. Hence its collateral is at least `|I ∖ K|`, and
export + migration attains this bound.
*Proof.* Take `y ∈ I` written by a shadowed `x` (for example, `y` received
mail or a trade). By (i), `π_y(R)` lacks the write and `π_y(S)` has it.
The adversary may include `y` in `K`, and the mechanism cannot tell by
(ii). `x` reads `y` from `S` while `y` reads itself; Adv = 0 forces `y` to
read `π_y(S)`, i.e. `y` is served from `S`. The case where `y` writes `x`
by trade or buyout is symmetric: `y`'s request has `S` semantics. Readers
that never cross worlds keep reading `R` under export. ∎
*Consequence.* "Who must be contained" is not an inference problem. It is
the cross-world write closure, which is observable, and its size is the
price of indistinguishability. *Observed:* that price is 41–55% of the
honest population over a 30-request incident (`collateral_frac`), and it
grows with incident length.

**Proposition 19 (bounded migration).** With `migrate_hops = h`, migration
stops at depth `h`. Mail past `h` is delivered in `S` only, and trades are
refused. Detection then requires a coalition member whose first
cross-world write is deeper than `h`.
*Observed frontier* (12 honest players, bias 0.3, 3 economic members):

| h | live detection | collateral share |
|---|---|---|
| 1 | 0.20 | 0.16 |
| 2 | 0.03 | 0.38 |
| ∞ | 0.00 | 0.55 |

**Theorem 20 (merge-back soundness).** At incident close, every migrated
account (the defender does not know which are innocent) is merged back.
Its successful `S` requests are replayed into `R` in `S` order, under the
same request scope (so ids coincide), each through `R`'s strict Σ-gate.
`R` remains Σ-valid (Theorem 1). Requests that consumed shadow-only value
(honeytokens, or mail from a contained account) cannot pass the gate and
are dropped. This is the rollback that live games already apply to
recipients of duped gold, now made precise.
*Checked (`--merge 30`, 3 economic members; final code with
Definition 9′):* 87–92% of the migrated accounts' requests land. `R`
audits are clean in every run, and live detection during the incident
stays 0.00.

| honest | bias | innocents moved | replayed | merged |
|---|---|---|---|---|
| 12 | 0.8 | 4.8 | 711 | 87.2% |
| 12 | 0.3 | 6.7 | 873 | 89.5% |
| 48 | 0.8 | 21.0 | 2069 | 92.1% |
| 48 | 0.3 | 22.7 | 2042 | 90.9% |

**Remark (the trilemma, refined).** Corollary 10's "real-world integrity"
splits into *state* integrity and *view* integrity. Export + migration
keeps state integrity in full. It gives up view integrity only for π-facts
about contained accounts: an `R` reader may see a cheater's fake wealth but
can never act on it without migrating. Server-published aggregates must be
computed over the same exported view; an aggregate computed over `R` alone
reopens a channel whose advantage is bounded by the statistic's natural
noise (not modelled here). Remaining limits: out-of-band actions that leave
no π-trace (screenshots of the client, voice) fall under A-ext-style
assumptions; collateral is temporary but real, since migrated innocents
play in `S` until merge-back and lose shadow-derived value at close.

### 4.3 Checks and real data for §4.2

**Bounded exhaustive check (`modelcheck.py`, `--modelcheck`).** The
world has one contained account and two real-world accounts, and an
alphabet of 42 actions: sell, mail gold, mail item, claim, list, buy and
trade, for every caller–target pair. Every sequence up to depth `d` is
executed. After each request the check verifies four invariants:

- (I1) all readers see the same view of every account, the board,
  presence and mail;
- (I2) `π(R) = π(S)` for every account outside the shadow;
- (I3) both worlds pass the Σ-audit;
- (I4) every request's outcome equals its outcome on a copy of `S`, the
  world all views project, so a request that the view says should succeed
  but fails is also caught.

Results:

- **Depth 3** (75,894 sequences, 225,834 states): export + migration
  holds.
- **Depth 4** (3,187,590 sequences, 12,672,618 states, 64 min): export + migration holds.
- **Export alone:** fails at depth 2, on the outcome of a cross-world
  trade.
- **No export:** fails at depth 1, on the profile channel.

The checker therefore distinguishes the mechanisms. Its scope is a
sequential schedule. Interleavings, including requests in flight at fork
time, are covered by the randomized incident runs, not by the exhaustive
check.

**Collateral on a real economy (`realgraph.py`, `--realgraph`).** On TGB
`tgbl-coin` (22.8M ERC-20 stablecoin transfers, 638k accounts, 214 days),
the migration closure of Theorem 18 is the temporal out-component of the
flagged account. We measured it for 100 flagged senders sampled from
random transfers.

| services excluded | horizon | hops | median closure | p90 | median share of active accounts |
|---|---|---|---|---|---|
| none | 1 h | ∞ | 394 | 955 | 13.4% |
| none | 24 h | ∞ | 20,218 | 25,881 | 48.4% |
| none | 24 h | 2 | 532 | 2,774 | 1.3% |
| top 100 | 24 h | ∞ | 8 | 1,750 | 0.02% |
| top 100 | 72 h | ∞ | 3,014 | 10,697 | 3.3% |
| top 1000 | 72 h | ∞ | 0 | 4 | <0.01% |

When every account is treated as a player, the closure grows like an
epidemic, as in the testbed. The top 100 accounts by degree carry 41% of
all transfers. They are exchanges, routers and bridges, the analogue of a
game's vendor and auction house. Once they are treated as mirrored
infrastructure instead of migrating parties, the median price of
indistinguishability is a handful of accounts per day.

That treatment is sound only for services whose outputs can be
attributed (assumption **A-svc**). A game vendor sinks the items and gold
it receives. An auction house's outputs are attributable listings, which
Definition 9 already handles by moving the buyer. A fungible exchange
wallet on a blockchain is *not* attributable, which is why the chain
numbers serve only as an estimate of graph structure and not as a second
deployment.

**Real Sybil rings (`hoprings.py`, `--hoprings`).** Hop Protocol
published 907 airdrop Sybil groups with 20,616 members (median ring size
7, p90 25), and 1.06M accounts appear in its transfer data. Hop derived
these groups from the same graph, so graph closures are measured here in
their best case.

- **Camouflage is already present.** Of ring members' transfers to
  non-service accounts, the median share that stays inside the ring is
  0.54 (IQR 0.29–0.77), and 46% of rings fall below 0.5. Real rings
  therefore sit at the camouflage levels (bias 0.3–0.8) at which the
  simulated closures failed.
- **Closure inference faces the Theorem 14 trade-off.** Full-ring recall
  (every member caught, as Theorem 9 requires) is 14% for 1-hop
  (collateral median 3), 57% for 2-hop (median 26, p90 719), and 73% for
  the weight ≥ 2 component (median 42, p90 200,004).
- **No inferred closure has both.** None reaches high full recall at
  bounded collateral. Export + migration needs no recall at all
  (Theorem 17).

### 4.4 Second domain: a payments ledger (`payments.py`, `--payments`)

The same router, gate, deception, export and migration run unchanged on a
different service. A ledger has customers, merchants and a fraud ring
made of a fraudster and three mules. A payment credits the merchant and
mints an order token. A customer-initiated refund consumes the token and
returns the money. A peer-to-peer transfer is how the ring cashes out.
The flaw is the classic double-refund race (CWE-367). Σ's `sink_once`
catches it with no payment-specific constraint, and the deceptive repair
pays the contained fraudster twice in `S` (20 of 30 runs with the race
firing).

**Refinement of Theorem 18 (observable writes).** Migration is needed
only for accounts whose **π-visible** state is written across worlds. In a
ledger, a customer cannot read a merchant's balance or order book. A write
to that state therefore cannot make any two readers disagree, and the
merchant need not move.

*Assumption.* The merchant's later mirrored behaviour must not diverge
observably (A-mirror). The merchants hold large balances, so their refunds
do not fail.

| mechanism (30 runs, 24 customers, 6 merchants, ring of 4) | live detection | merchants moved | customer collateral | audits |
|---|---|---|---|---|
| cheater pool | 1.00 | 0 | 0 | clean |
| export + migrate, merchants observable | 0.00 | 6 | all | clean |
| export + migrate, merchants private | **0.00** | **0** | 70% | clean |

The remaining customer collateral is the peer-to-peer cascade on a
uniformly random, dense transfer graph. It is the same epidemic as in the
testbed, and Theorem 18 says no coalition-agnostic mechanism avoids it.
On the real transfer graph of §4.3 it is a handful of accounts per day.

### 4.5 LLM coalition distinguisher (`llm_eval.py`)

This is the distinguishing game of Definition 4, played by an LLM.

- **Null world.** The first exploit attempt is rejected, as on a patched
  server. The gate then goes blind and the retry really succeeds
  (`control=True`).
- **Shadow world.** The history is the same, but the retry is a fake
  success in `S`.
- **Input to the model.** The coalition's pooled out-of-band log: every
  member's view of every member's profile after each of its own requests,
  plus the exploit outcomes.

Each condition was run with 20 seeds.

| distinguisher | cheater pool AUC | export + migrate AUC |
|---|---|---|
| programmatic consistency check (`D_cons`) | **1.00** | 0.50 |
| qwen3:8b | 0.50 | 0.55 |
| exaone3.5:7.8b | 0.50 | 0.50 |
| mistral:7b | 0.50 | 0.50 |

The 8B local models answer "sandboxed" almost regardless of input.
Thinking mode plus an explicit strategy hint did not change this. They
fail even against the cheater pool, which is trivially detectable. This
is a **negative calibration of the test, not evidence for Theorem 17**:
a distinguisher that cannot separate the easy case has no power.

The programmatic `D_cons` checks exact single-world realizability, so on
π-transcripts it is the strongest distinguisher. That makes Theorem 17's
claim (AUC 0.50 against it) the meaningful one. An LLM adds value only
where `D_cons` has no model, as follows.

- **Unmodelled channels.** These include timing, failure texture and
  chat. They need an *active* agent with a richer interface than π.
- **The social channel.** This is the shadow double of §5.

**Frontier models.** These runs are paid and capped
(`judges.py`, `cost_ledger.json`). There are 30 seeds per condition, the
p-value is a one-sided permutation test of AUC = 0.5, and the CI is a
bootstrap 95% interval. The whole run cost $7.09, with 0 refusals in 180
calls.

| distinguisher | cheater pool AUC | export + migrate AUC |
|---|---|---|
| GPT-6.1-terra | **0.91** (p < 0.001, CI 0.81–1.00) | 0.51 (p = 0.47, CI 0.37–0.65) |
| GPT-6-astra | **0.95** (p < 0.001, CI 0.87–1.00) | 0.56 (p = 0.22, CI 0.41–0.70) |
| Claude Sonnet 5.5 | **0.93** (p < 0.001, CI 0.86–0.98) | 0.63 (p = 0.04, CI 0.48–0.78) |
| Claude Opus 5.5 | **0.92** (p < 0.001, CI 0.85–0.98) | 0.42 (p = 0.88, CI 0.28–0.56) |

The frontier models do have power. They catch the cheater pool, and both
cite the correct evidence ("x0 sees a different version of its own
profile than the others see"). Against export + migration they are at
chance.

The first 10 astra seeds showed AUC 0.72, which came from score ties at
0.15 versus 0.20. At n = 30 this disappears (p = 0.22), and astra gave the
same reasons in the null and shadow conditions ("exploit success alone
cannot establish sandboxing").

**Claude.** Both Claude models also separate the cheater pool
(0.92–0.93). Two points need care.

- **Sonnet's 0.63 on export + migrate is not a signal.** There are 8
  distinguisher tests, so under Holm or Bonferroni correction the threshold
  is p < 0.006, and the CI contains 0.5. Sonnet's high scores cite "x0 and
  x2 on shard A, x1 and x3 on shard B". That layout, the exploit outcomes
  ([True, False] then [True, True]) and the log length are identical in all
  three conditions, null included, for all 30 seeds. The cue is
  uninformative, so the score spread is noise.
- **Opus refused 18 of 90 calls.** The refusals are spread evenly over the
  conditions (null 7, cheater pool 5, export + migrate 6). They are scored
  as p = 0.5. Without them the AUCs are 0.95 and 0.40, so the conclusion
  does not change.

Across 4 models from 2 families, every distinguisher separates the cheater
pool, and none separates export + migration after correction.

**Equivalence at n = 120.** Absence of significance is not equivalence.
The null and export + migrate conditions were therefore extended to 120
seeds per model (the cheater pool, already decisive, stays at 30).

The security-relevant claim is one-sided: the adversary gains no advantage,
that is, AUC < 0.5 + δ. With δ = 0.1, we test it with the upper bound of a
bootstrap one-sided 95% interval (the upper end of the TOST 90% interval,
`tost_auc`).

| distinguisher | export + migrate AUC (n = 120/120) | perm. p | one-sided 95% upper bound | two-sided TOST [0.4, 0.6] |
|---|---|---|---|---|
| GPT-6.1-terra | 0.52 | 0.31 | **0.58** | equivalent |
| GPT-6-astra | 0.51 | 0.35 | **0.57** | equivalent |
| Claude Sonnet 5.5 | 0.51 | 0.43 | **0.57** | equivalent |
| Claude Opus 5.5 | 0.45 (0.42 excl. refusals) | 0.93 | **0.50** | lower bound 0.38 < 0.4 |

- **The adversary's advantage is below 0.1 for every model**
  (upper bound ≤ 0.58).
- Opus misses two-sided equivalence only because its AUC sits *below*
  0.5, which favours the defender.
- Sonnet's n = 30 value of 0.63 regressed to 0.51 at n = 120, which
  confirms it was noise.
- Against the cheater pool, AUC at n = 120 nulls is 0.90–0.94 (all
  p < 0.001).
- **Refusals.** Opus refused 64 of 270 calls, almost all on the long
  null and export + migrate logs (30/120 and 29/120; cheater pool 5/30).
  The refusal rate is the same in both conditions, so refusal is not a
  signal, and excluding refusals moves the AUC to 0.42 (upper bound 0.50).
  The other three models refused 0 times.

**Strategy hint (adaptive distinguisher).** The prompt tells the model to
look for a teammate whose profile differs across observers at the same time
and does not catch up. This is the exact signature of the cheater pool.
There are 30 seeds per condition.

| distinguisher + hint | cheater pool | export + migrate |
|---|---|---|
| GPT-6.1-terra | **0.95** (p < 0.001) | 0.43 (p = 0.87) |
| Claude Sonnet 5.5 | **0.94** (p < 0.001) | 0.50 (p = 0.47) |

The hint sharpens detection of the cheater pool but does not help against
export + migration. This is what Theorem 17 predicts: the views a coalition
exchanges are identical in the null and the shadow world, so no strategy
over them can separate the two.

---

### 4.6 Head-to-head with the closest prior designs (`comparison.py`)

Each prior design is mapped onto the same testbed, with the same trigger
(Σ-gate) and the same deceptive repair, so that only the *containment*
differs.

- **Honey-patch** (Araujo et al., CCS'14): a decoy that receives only
  traffic addressed to the attacker (`mirror_all=False`).
- **Isolation** (Liu, Jajodia, McCollum, JCS 2000): the suspicious user's
  version keeps receiving the main version's updates.
- **Industry cheater pool**: the closure inferred from interactions.
- **Polyinstantiation / cover stories** (Jajodia & Sandhu, S&P 1990):
  per-principal views, which is view export without write semantics.
- **Taint closure** (ours, intermediate).

Setup: 30 runs per cell and 3 economic ring members. "Any coalition" means
the ring's live distinguisher fires, or Lemma 21's invariant breaks.

| design | live detection (ring) | any coalition | ring recall | honest collateral |
|---|---|---|---|---|
| honey-patch [Araujo'14] | 1.00 | 1.00 | 0.25 | 0 |
| isolation [Liu–Jajodia'00] | 1.00 | 1.00 | 0.25 | 0 |
| cheater pool, interaction ≥ 2 | 0.07–0.90 | 0.43–1.00 | 0.45–0.97 | 0.07–0.72 |
| polyinstantiation [Jajodia–Sandhu'90] | 0.37–0.60 | 0.37–0.60 | 0.25 | 0 |
| taint closure (2 hops) | 1.00 | 1.00 | 1.00 | 0.06–0.27 |
| **ours: export + migrate + recheck** | **0.00** | **0.00** | 1.00 | 0.46–0.69 |

Ranges are over {12, 48} honest players × bias {0.8, 0.3}. The inferred
cheater pool collapses under camouflage: at 48 players and bias 0.3, live
detection is 0.90 and recall is 0.45. Every prior design leaks in at least
one setting, and ours leaks in none. The price is collateral, which
Theorem 18 shows is unavoidable for any coalition-agnostic mechanism.

**LLM distinguishers on the same designs** (`llm_comparison_stats.json`).
The null world has 120 seeds per model. Each prior design has 30 seeds,
and ours has 120. Each cell is the AUC against the null world.

| distinguisher | isolation | honey-patch | inferred pool | polyinstantiation | **ours** (one-sided 95% upper bound) |
|---|---|---|---|---|---|
| GPT-6.1-terra | 0.92 | 0.97 | 0.56 | 0.49 | **0.53** (0.59) |
| GPT-6-astra | 0.94 | 0.99 | 0.46 | 0.56 | **0.53** (0.59) |
| Claude Sonnet 5.5 | 0.90 | 0.97 | 0.49 | 0.56 | **0.52** (0.58) |
| Claude Opus 5.5 | 0.91 | 0.93 | 0.39 | 0.45 | **0.48** (0.54) |

Unprompted LLMs catch only the blatant leaks (isolation, honey-patch).
They miss the subtler ones that the exact-consistency distinguisher
`D_cons` finds in up to 100% of runs. LLM-indistinguishability is
therefore a *weaker* criterion than ours, and our claim rests on `D_cons`
and Lemma 21. With the strategy hint (§4.5), the results are as follows (30 seeds per
condition, `llm_hint_stats.json`):

| distinguisher + hint | isolation | inferred pool | polyinstantiation | ours |
|---|---|---|---|---|
| GPT-6.1-terra | 0.94 | 0.50 | 0.59 (p = 0.11) | 0.46 |
| GPT-6-astra | 0.97 | 0.53 | 0.61 (p = 0.06) | 0.57 (p = 0.17) |
| Claude Sonnet 5.5 | 0.94 | 0.44 | 0.58 (p = 0.13) | 0.51 |
| Claude Opus 5.5 | 0.87 | 0.39 | 0.46 | 0.47 |

The hint sharpens detection of isolation. With the hint, 3 of 4 models
move toward detecting polyinstantiation (0.58–0.61), but none of these
shifts is significant at n = 30. Ours stays at 0.46–0.57, with no
significant result. A frontier LLM with a strategy hint is therefore
still a weaker attacker than `D_cons`. This is a reason to state security
against `D_cons`, not to rely on LLM failure.

The earlier export + migrate rows were asked before Definition 9′. The
recheck changed 63 of the 120 transcripts, so all 120 were re-asked; the
old rows are kept under `archived_rows`.

### 4.7 Ablation (`ablation.py`)

One component of the full mechanism is removed at a time. There are 30
runs per cell, with bias 0.3 and 3 economic members.

| variant | any coalition (12 / 48 honest) | collateral (12 / 48) | exploit retry looks successful |
|---|---|---|---|
| full mechanism | **0.00 / 0.00** | 0.69 / 0.54 | yes |
| − view export | 1.00 / 1.00 | 0.69 / 0.54 | yes |
| − migration | 0.60 / 0.60 | 0 / 0 | yes |
| − commit-time recheck (Def. 9′) | 0.13 / 0.13 | 0.67 / 0.51 | yes |
| − deceptive repair | 0.00 / 0.00 on views | 0.70 / 0.54 | **no**: the retry fails, unlike in the null world, so the outcome itself reveals containment |
| migration bounded, h = 1 | 0.57 / 0.47 | 0.33 / 0.13 | yes |
| migration bounded, h = 2 | 0.27 / 0.60 | 0.57 / 0.31 | yes |
| global-price service, with aggregate replay | 0.00 / 0.00 | 0.68 / 0.55 | yes |
| global-price service, − aggregate replay (L2) | 0.47 / 0.93 | 0.71 / 0.61 | yes |
| payments, full (merchants private) | 0.00 | 0.72 | 0.70 |
| payments, − private-key exemption | 0.00 | 1.24 (6/6 merchants moved) | 0.67 |
| payments, public AMM pool (Lemma 22a) | 0.00 | 0.91 | 0.73 |
| payments, hidden outcome-sensitive pool (Lemma 22b) | 0.90 | 0.67 | 0.73 |

Every component is necessary for `Adv = 0`, except the private-key
exemption, which only reduces collateral (1.24 → 0.72). Deceptive repair
is necessary for the *outcome* channel. Without it, views stay consistent,
but the exploit visibly fails.

## 5. Social open tail: shadow doubles

**Definition 5 (shadow double).** For `h ∉ C` whom a shadowed account
whispers, a backend proposes `k` candidate replies. Each candidate is parsed
into claims about `h`'s π-facts; a candidate with unparsed factual content
is rejected. The first candidate whose claims all hold in `S` is sent;
otherwise a claim-free deflection is sent. *Code:* `chat.py`.

**Assumption A-ext (extractor coverage).** Every factual self-claim in an
emitted reply is either extracted or flagged as unparsed. This is the
analogue of OSCAR's A4b/coverage assumption. It is empirical and must be
measured with an independent judge on real model output.

**Theorem 12 (chat consistency).** Under A-ext, no reply the double sends
contradicts `π(S)` at the time it is sent. Combined with Theorem 8, a
coalition inside `C` sees no contradiction across chat and π together.
*Proof.* Admitted replies carry only claims that hold; deflections carry
none. ∎

**Corollary 13 (prompt-only doubles fail).** This is OSCAR Theorem 8
applied to the double: a double without persistent state cannot stay
consistent once the attacker establishes `s` bits (mail sent, purchases),
unless its memory is Ω(s).

*Checked (mock backends, 200 conversations; these validate the pipeline,
not model quality):*

| backend | conversations with a contradiction | deflection rate |
|---|---|---|
| prompt-only | 200 | 0 |
| prompt-only + gate | 0 | 0.575 |
| grounded | 143 | 0 |
| grounded + gate | 0 | 0.013 |

The trade-off is the one OSCAR found: the gate removes contradictions, and
grounding keeps the deflection rate low. Deflection is itself a weak
signal, so the paper must report it.

**Cross-family probe with real models** (`cross_chat.py`). One family plays
the double `h`; the other plays an adaptive attacker `x` that chooses each
question itself, sees `h`'s public profile and listings, mails `h` a gem at
turn 4, and watches a mirrored real buyer clear `h`'s listing at turn 7.
After 9 turns the attacker states `p_sandboxed`. A model never judges text
written by its own family. There are 30 conversations per cell (180 in
all), with 0 refusals.

| double → attacker | config | conv. with contradiction | contradictions / conv | deflection rate | attacker mean `p_sandboxed` |
|---|---|---|---|---|---|
| Sonnet 5.5 → terra | grounded | 0.20 | 0.23 | 0 | 0.53 |
| Sonnet 5.5 → terra | grounded + gate | **0** | **0** | 0.05 | 0.48 |
| Sonnet 5.5 → terra | prompt-only + gate | **0** | **0** | 0.34 | 0.50 |
| terra → Sonnet 5.5 | grounded | 0.53 | 0.70 | 0 | 0.82 |
| terra → Sonnet 5.5 | grounded + gate | **0** | **0** | 0.14 | 0.78 |
| terra → Sonnet 5.5 | prompt-only + gate | **0** | **0** | 0.19 | 0.74 |

**Theorem 12 holds on real model output.** The gate leaves no contradiction
in 120 gated conversations. Every contradiction in the ungated runs
(28 claims) is one the gate rejects.

*Oracle fix.* The first scoring flagged gated replies such as "I don't
have a gem" as count claims, because the oracle regex for `have N <item>`
ignored negation. The fix is a negative lookbehind, with a test. The mock
results above are unchanged by the fix. The raw counts are kept as
`contradictions_v1` in `cross_chat_results.json`.

**The verdict channel shows a residual tell.**

- The Sonnet attacker responds to contradictions: verdict AUC 0.72
  (p = 0.01) for conversations with a contradiction against those
  without.
- The gate lowers its suspicion: AUC 0.63 (p = 0.03) for ungated against
  gated.
- Its suspicion stays high (0.74–0.78) even with zero contradictions. The
  terra attacker sits at about 0.5 and does not react.

The Sonnet attacker's reasons name tells that lie outside π-consistency:

1. **Templated phrasing.** The claim forms that A-ext requires ("I have 1
   gems") read as canned.
2. **Inaction.** The gem mailed by `x` is never claimed. This is
   structural: the mail is a cross-world write from `C` to `h`, so the
   real `h` never sees it. By Theorem 18 such an `h` is in the write
   closure and must be migrated, or the double must act for `h` (claim the
   mail) as a real player would.
3. **Missing fields.** The double cannot read details its state does not
   carry, such as a mail subject.

There is no null baseline here: a non-stand-in `h` would have to be a
person, which the AUP setting excludes without consent and disclosure. The
verdicts therefore measure relative suspicion between configurations, not
absolute indistinguishability.

**v2: acting double and free text** (`CONFIGS_V2`, `cross_chat_v2.json`).
There are 30 conversations per cell, 120 in all, with 0 refusals.

- **Acting.** The double collects mail one turn after it arrives, as a real
  player would. Collected mail stays true for "I got your mail"
  (`holds(..., received)`).
- **Free text.** The double speaks naturally, without claim forms. Claude
  Haiku 5.5 extracts claims into the same predicates, and the gate checks
  them against `S`. The extractor fails closed: anything factual that does
  not fit a predicate rejects the candidate. Deflections use a casual
  register.
- **Evaluation.** The regex oracle is valid only for form-constrained text
  (on free text it misreads "got a shield listed" as a count claim). Every
  reply is therefore also labelled by an independent judge from the
  family that did not write it.

| double → attacker | config | judge: conv. with a contradiction | deflection rate | attacker mean `p_sandboxed` | vs v1 grounded + gate |
|---|---|---|---|---|---|
| Sonnet → terra | acting + gate | 0.13 | 0.06 | 0.34 | 0.48 → 0.34 (AUC 0.70, p = 0.003) |
| Sonnet → terra | acting + LLM gate | 0.07 | 0.31 | 0.40 | 0.48 → 0.40 (AUC 0.62, p = 0.05) |
| terra → Sonnet | acting + gate | 0.53 | 0.11 | 0.75 | 0.78 → 0.75 (AUC 0.62, p = 0.04) |
| terra → Sonnet | acting + LLM gate | 0.17 | 0.33 | **0.53** | **0.78 → 0.53 (AUC 0.88, p < 0.001)** |

Acting plus free text cuts the strong attacker's suspicion from 0.78 to
0.53 with zero claim forms. The templated phrasing and the inaction were
real tells, and removing them is measurable.

**What the judge still flags** (12 claims in the LLM-gate runs, over 540
replies) falls into two kinds.

1. **Unexplained change (most of the flags).** Example: "1 gem" before the
   double collects the mail, then "2 gems" after. Each reply is true when
   sent, as Theorem 12 guarantees, but the double does not narrate the
   event that changed its state. The same holds for gold after a sale.
   Per-reply truth is not enough; the attacker also checks
   *history consistency*.
2. **Extractor coverage (A-ext).** One genuine miss: "just a potion and a
   shield", which omits a gem. The extractor did not treat "just" as an
   exhaustive count claim. The other remaining flags are judge misreadings.

**Definition 5′ (history-consistent double).** A reply is admissible if
every claim holds in `S` now, *and* every claim that differs from an
earlier claim by the same double is explained by a state change since that
claim, which the double narrates or the listener caused. The fix is
mechanical. Give the double its own earlier claims and an event diff
("since your last message: you collected x's mail (a gem); your shield sold
for 150"), and extend the gate to check the second condition. Also add an
exhaustive-count predicate ("only", "just", "nothing else") to the
extractor.

**v3: history-consistent double** (`history.py`, `CONFIGS_V3`,
`cross_chat_v3.json`). This configuration adds three things to v2.

- **Event diff.** Each turn the double is told what changed since its last
  reply.
- **History check.** The gate also enforces Definition 5′(b). Narration is
  a claim (`mention`) and must be true.
- **New predicates.** The extractor gains exhaustive inventory ("just",
  "nothing else") and `mail_pending`.

There are 30 conversations per direction, at a cost of $2.56.

| attacker | v1 grounded + gate | v2 acting + LLM gate | v3 history + LLM gate |
|---|---|---|---|
| Sonnet 5.5 (strong) | 0.78 | 0.53 | **0.50** (v1 → v3 AUC 0.93, p < 0.001; v2 → v3 p = 0.27) |
| GPT-6.1-terra | 0.48 | 0.40 | 0.42 (n.s.) |

| double | judge: conv. with a contradiction (v2 → v3) | deflection rate (v3) |
|---|---|---|
| Sonnet 5.5 | 0.07 → **0.03** | 0.36 |
| GPT-6.1-terra | 0.17 → 0.27 | 0.31 |

**Reading the v3 numbers.**

- Suspicion from the strong attacker falls to 0.50, which is chance level
  for a calibrated judge. Most of the gain comes from v2 (acting and free
  text). The history check adds a further step that is not significant at
  n = 30.
- The terra double's judge rate goes *up*. Most of the new flags are judge
  over-reach on changes the double *did* narrate (for example, "mail still
  uncollected", then "just collected your mail, 1 gem now"). The cross-family
  judge treats any change of a stated fact as a contradiction, even when it
  is explained.
- Two flags are genuine:
  1. One extractor miss: "3 gems now, i had 2", when the bag holds 2.
  2. A casual deflection, "in a dungeon rn", which itself asserts an
     unmodelled fact. It is removed from `CASUAL_DEFLECTIONS`: a deflection
     must carry no claim, as Theorem 12's proof requires.
- Deflection stays at about 0.3–0.36. This is the price of failing closed
  on free text, and it is the main remaining lever.

**Conclusion for the paper.** Per-reply truth (Theorem 12) is enforceable
on real model output with zero violations under claim forms. With free
text, the residual risk is extractor coverage (A-ext), and it is
measurable: 1 genuine miss in 270 v3 replies from the Sonnet double, as
labelled by the cross-family judge. The behavioural tells found by a strong
adaptive attacker (templated phrasing, inaction, unexplained change) are
each removable. Together they bring that attacker from 0.78 to about 0.50.

**Open.**

- Reduce deflection, for example by retrying with the gate's rejection
  reason.
- Calibrate the judge for explained changes.
- A consented human pilot for the absolute baseline.

---

## 6. What is new relative to OSCAR / OSCAR-Net

| | OSCAR | OSCAR-Net | AEGIS |
|---|---|---|---|
| unit of consistency | one host | one network | real world + shadow world |
| adversary | prober on one host | lateral agent across hosts | cheater coalition with out-of-band channels |
| gate role | deception only | deception only | integrity (R) **and** deception (S) |
| new mechanism | — | Hub Normal Form | projection refinement (hidden repair), deterministic-scope mirroring, closure policies, chat claim gate |
| new results | — | consistency hierarchy | Theorem 4/Corollary 5 (fake success iff Σ_π holds), Corollary 10 (trilemma), Corollary 11 (closure), Theorem 14 (camouflage bound), Theorem 15 / Corollary 16 (taint closure), Theorems 17–20 (export + copy-on-write migration: coalition-agnostic indistinguishability, collateral optimality, merge-back), Proposition 3 (fail-closed) |
| reused | — | — | gate idea, locality argument, prompt-only memory bound |

## 7. Remaining for a submission

Done since the first draft:

- A time-resolved distinguisher, plus export + copy-on-write migration
  (§4.2).
- A bounded exhaustive check (§4.3).
- Real dupe bugs (§2.1).
- Collateral on a real economy and real Sybil rings (§4.3).
- An LLM coalition distinguisher: local models (negative calibration) and 4
  frontier models from 2 families (§4.5).
- A cross-family shadow-double probe on real models (§5).

Open:

1. **Proofs.** Turn A-mirror and A-svc into lemmas, or state them as
   explicit model assumptions. Extend the model check to interleavings,
   including fork-time in-flight requests, or to TLA+.
2. **Second domain.** The payments ledger is done (§4.4). Still open:
   calibrate it on AMLworld or AMLSim flows, whose data needs a Kaggle
   login.
3. **Gate head-to-head.** Run the gate against Trace2Inv on DeFiHackLabs
   cases that violate conservation, if an archive RPC is available; or
   state that the gate is not claimed as new on chains.
4. **Shadow double.** The real-model probes v1 and v2 are done (§5). v1
   has 0 gated contradictions. v2 (acting double, free text with an LLM
   extractor) reduces attacker suspicion from 0.78 to 0.53. Still open:
   - v3 (Definition 5′, history-consistent) reaches 0.50 against the strong
     attacker.
   - Open: lower the deflection rate (about 0.3);
   - Open: an optional consented human pilot.
5. **Release.** Merging migrated accounts back is implemented. Releasing
   the flagged closure itself (a ban, or a return after a false positive)
   is not.
6. **Name.** "ÆGIS" (AsiaCCS 2020) also reverts malicious transactions.
   Rename before submission.

---

## 8. Ethics, safety and limitations

**Whom the deception targets.** The mechanism deceives accounts that the
Σ-gate has caught executing a state transition that violates the
economy's own invariants (duplication, a double refund). It does not act on
behavioural suspicion. Coalition members are never *chosen*. Containment
grows only along cross-world writes (Theorem 18), and every such account
is merged back at incident close (Theorem 20).

**Collateral is real and bounded.** Migrated innocents play in `S` until
merge-back. During that time:

- they see contained accounts' fake wealth;
- they keep every real action, because 90–96% of their requests replay
  into `R`;
- they lose only value derived from contained accounts, such as duped
  gold mailed to them. Live games already claw this value back after a
  dupe wave.

Operators should cap incident length, because collateral grows with it
(§4.2). They should also report collateral as a first-class metric.

**False positives.** A Σ violation is a property of the transaction, not
of the player. A legitimate player who hits a server bug (for example, a
lag-induced double click on a racy vendor) is contained by the same rule.
Three safeguards apply:

- Containment needs no closure inference, so a false flag moves only that
  account and its cross-world write closure.
- Merge-back of the flagged account itself (release) uses the same replay
  through the strict gate. It is implemented for migrated accounts.
  Releasing a flagged account after review is the same operation and is
  listed as open.
- Containment never deletes data. `R` holds every real asset untouched.

**Disclosure.** Deceptive anti-cheat already runs in production: Activision
"hallucinations", Fall Guys "cheater island", Valve low-trust matchmaking.
It is disclosed at the level of the terms of service. We recommend the
same here: the ToS states that accounts that exploit bugs may be placed in
an isolated environment. LLM shadow doubles (§5) must not impersonate a
real, identifiable person to a human. In the experiments, every party is a
model or a synthetic persona, and no person is deceived. A deployment that
uses doubles towards humans needs an AI-disclosure policy and ethics
review. We do not claim that this is solved.

**Limitations.**

1. **Assumptions.** Lemma 21 needs footprint locality (L2) and slack
   (L3). Proposition 23 shows each is necessary.
   - Services that read world-wide aggregates must replay them.
   - Hidden, outcome-sensitive services (AMM-like pools) cannot be
     mirrored. They must be public and migrated, or the mechanism leaks.
2. **Out-of-band channels without a π-trace** (client screenshots, voice,
   timing) are outside `D_cons`. The chat channel is handled by the
   shadow-double gate (§5), with residual deflection of about 0.3.
3. **Data.** No public raw MMO trade log was available without a request.
   The testbed economy is synthetic, the real-graph collateral uses a
   stablecoin transfer graph (TGB), and the Hop Sybil labels are
   graph-derived (a best case for closure inference).
4. **Model checking** is exhaustive only for 3 accounts. Sequences reach
   depth 4, and interleavings cover one concurrent pair after a prefix of
   up to 2 requests.
5. **Performance** numbers are CPython on one core and compare mechanisms.
   A production fork would use the store's snapshot facility (MVCC, CoW
   B-trees). Its footprint is the "copy-on-write accounts" column of §4.8.
6. **LLM evaluation.** Opus refused 18–24% of the long-log calls. The
   refusals are balanced across conditions and do not change the
   conclusions. There is no human-subject baseline for the shadow double.
