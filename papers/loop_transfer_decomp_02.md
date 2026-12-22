# Loop transfer_decomp_02: T6 runtime/guard conversion finished; T7 decomposed into encoding/simulation/fuel/agreement subfields

DECIDES: (1) the T6 remainder from loop_transfer_decomp_01 (b9002120)
-- whether the guarded clone runtime bound converts to the
unconditional abstract runtime form
`M * 2^(inputLen - c₀ * inputLen^δ) + M`, and if not, the exact
residual inequality; (2) the subfield decomposition of the sibling
coding lemma `AccThrDeciderToCheckerCoding`
(FrontierPortShadow.lean:235-241) with per-subfield disposition.
HOURS: one conversion proof, one decomposition pass over the real
`CheckerOf` shape, one serialized kernel build via the build-slot
wrapper.
PRIOR CASE: loop_transfer_decomp_01 (b9002120: T1 guarded form, T5,
T6 saving fragment `saved_exponent_le` discharged;
`transfer_iff_hierarchyStep` exactness), loop_frontierport_01
(coding lemma statement), loop_bridgecoding_19 (V3 ruled in that
room; loop_01 Sec. 4 here ruled V3 optional-scope for B4 -- no
conflict: this loop does not depend on V3), doppler_retro_01 (c876da32).
ANALOGUE: `OEvalnQ_mono` fuel monotonicity (BridgeTransferShadow.lean:1701)
replayed verbatim as the T7 assembly step; shape corroboration only.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
unconditional separation claim. Conditional labels preserved.
Scope label: P VS NP VERDICT chain items B4 (T6) and B3/T7 interface.

QUESTION (effect terms): loop_01 left T6 as "saving fragment
discharged, full conversion open" and T7 as one open sibling lump.
Does the guarded runtime actually convert, what exactly remains
if it does not, and what are T7's precise obligations?

DOMAIN CENSUS (actors: guarded decider shape, abstract decider
hypothesis, checker shape, cost-pair encoding; currencies: kernel
theorem names in lean/TransferDecompShadow.lean sections 8-9,
verbatim sister statements):
- `GuardedDeciderShape` (TransferDecompShadow.lean section 1,
  loop_01) and `AccThrDeciderHyp` (section 0 replay).
- `CheckerOf` (FrontierPortShadow.lean:211-216), `Cost`/`OCode`/
  `OEvalnQ` (SlotIIAtom.lean:45, 506), `TMConstructivePoly`
  (FrontierPortShadow:220-223 usage).
- `OEvalnQ_mono` (BridgeTransferShadow.lean:1701-1842), replayed.
- `Nat.pair`/`Nat.unpair` core lemmas (used throughout SlotIIAtom).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: T6 conversion is built from the guarded shape already
  returning in loop_01, by junk extension -- an improved instrument,
  not a redescription of the clone bound.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: T6 was unreachable-at-budget in loop_01 (the conversion
  term was in the closure, guarded form + nonneg bound, and not
  assembled); T7-sim/T7-agree are go-outside terms (clone machine
  simulation and decoded-circuit agreement are not in this repo's
  closure). The split is the verdict-relevant output.
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."
  Use here: `CheckerCodingDecomp` fields (runs/fuelBound/agree)
  bind T7's residual as ordinary named terms, each refusable by name.

Triangulation of the header: triangulated (Fig 6 improvement,
Fig 8 budget split, Fig 5 ordinary terms; low overlap).

## 1. T6 REMAINDER: DISCHARGED (conversion succeeds under guard folding)

Theorem (TransferDecompShadow.lean section 8, this loop):
`accThrDecider_of_guarded : GuardedDeciderShape CircT inputLen
guarded evalSatRaw → AccThrDeciderHyp CircT inputLen
(fun c => guarded c ∧ evalSatRaw c)`, with runtime in the exact
abstract form `(T' c : ℝ) ≤ M * 2^(inputLen c - c₀ * inputLen c ^δ) + M`
for ALL c.

Proof shape: classical junk extension off-guard. `decideSAT'` is
`decideSAT c` on-guard and `false` off-guard (correctness iff then
matches `guarded ∧ raw` on both regions); `T'` is `T c` on-guard
(bound carried verbatim from the guarded shape -- its exponent is
already in `inputLen` form, so loop_01's `saved_exponent_le` is the
only arithmetic the conversion needs beyond nonnegativity) and `0`
off-guard, where `bound_nonneg` gives
`0 ≤ M * 2^x + M`. This strengthens loop_01's on-guard form
(`guarded_runtime_on_guard`) to the unconditional structure the
bridge chain consumes.

Exact residual statement (for the unguarded reading): conversion
to `AccThrDeciderHyp` for `evalSatRaw` (no guard folding) FAILS on
the off-guard region: the guarded hypothesis imposes nothing at
`¬guarded c`, so for any M there are parameters
(`decideSAT c = true`, `T c > M * 2^(inputLen c - c₀·inputLen c^δ) + M`
at a single off-guard c) satisfying the guarded shape vacuously
there while violating every unconditional reading that keeps T.
The guard folding into the satisfiability predicate (T1) is
therefore not cosmetic: it is exactly the hypothesis under which
T6 closes, and with it T6 has no residual inequality. Remaining
in T6's old scope: only the clone-side identification of
`inputLen` with the clone's `c.1` and of the exponent constants,
which is T2 (clone binding), already counted there -- not cheated
into T6.

Status: T6 DISCHARGED-IN-FILE (runtime/guard conversion).
Difficulty realized: engineering (one junk-extension proof).

## 2. T7 DECOMPOSITION

Over the real checker shape (`CheckerOf` replayed from
FrontierPortShadow:211-216; `Cost`/`OCode`/`OEvalnQ` from
SlotIIAtom, now opened in the file):

| subfield | statement | disposition |
|---|---|---|
| T7-enc encoding | `Nat.pair c.1 c.2` roundtrips: unpair∘pair = id, pair∘unpair = id | DISCHARGED: `pair_enc_roundtrip` (`Nat.unpair_pair`), `pair_dec_roundtrip` (`Nat.pair_unpair`) |
| T7-sim simulation | ∃ chk fuel out q, OEvalnQ empty-oracle (fuel c) chk (pair c.1 c.2) = some (out c, q) | OPEN formalization: simulating the clone multi-tape `ComputableInOWithOutput` decider by an OCode checker. TM2 route (`TM2SimByOCode`, SlotIIAtom sec. 27 per FrontierPortShadow:231-234) reduces this to clone-decider→TM2, still open. |
| T7-fuel bound | ∃ p : Polynomial Nat, ∀ c, fuel c ≤ p.eval (c.1+c.2) | Statement forms DISCHARGED (`fuel_le_eval_id`, `fuel_le_eval_const`, `fuel_le_eval_trans`); instantiation for the (open) simulation fuel OPEN, formalization. |
| T7-agree agreement | ∀ c, out c = 0 ↔ Qb c = true | OPEN formalization: needs decoded-circuit SAT agreement (Qb vs decideSAT on the circuit decoded from the cost pair); depends on T2 clone binding data. |

Exactness (kernel, this loop): `CheckerCodingDecomp` bundles
chk/fuel/out + runs/fuelBound/agree; `checkerOf_of_codingDecomp`
assembles `CheckerOf Qb` via replayed `OEvalnQ_mono`
(BridgeTransferShadow:1701-1842, replayed verbatim), and
`codingDecomp_of_checkerOf` (choice) goes back;
`checkerCoding_iff_decomp` records the iff. So T7 = sim + fuel +
agree over discharged encoding, nothing hidden. Glue
`tmConstructivePoly_of_checkerOf` replayed discharged.

progAll mismatch (precise, machine/input/fuel/conclusion):
`progAll_tmCost_at_fuelOf` gives `tmCost O (fuelOf c) (progAll
acode c) 0 = (fuelOf c, evalC-query)` -- machine: progAll-coded
Circ evaluated by OCode semantics, not the clone multi-tape
decider; input: 0, not `Nat.pair c.1 c.2`; fuel: `fuelOf c`
(Circ-side clock), not bounded by a polynomial in `c.1+c.2` by
anything banked; conclusion: evalC query count, not
`out = 0 ↔ Qb c`. Hence progAll discharges none of T7-sim,
T7-fuel-instantiation, T7-agree. It remains an analogy for
"convergence at explicit fuel" only. (Consistent with loop_01.)

## 3. CLASSIFICATION AND WEIGHTED N UPDATE

Loop_01 N: htransfer-proper open weighted 10 (replay) / 16
(content); T7 sibling weight 3 (one formalization lump).
This loop closes: T6 (formalization, weight 3) and T7-enc
(part of T7). Loop_02 open:
- htransfer-proper: T2 (engineering 1), T3 (formalization 3 replay),
  T4 (research 9 content / 3 replay) = replay-weighted 7, content 13.
- T7 sibling: T7-sim (formalization 3), T7-fuel-instantiation
  (formalization 3, may ride with sim), T7-agree (formalization 3)
  = 9 as three terms; if fuel rides inside sim, 6.
Total bridge-interface weighted open (replay route): 7 + 9 = 16,
down from 13 (htransfer replay 10 + T7 3)? No: loop_01 total was
10+3=13 with T7 as ONE lump of weight 3; loop_02 splits T7 into
three formalization subterms (weight 9) and closes T6 (3) and
T7-enc. Honest accounting: closed 2 (T6, T7-enc), spawned 2 net
new named subterms inside T7 (sim/fuel/agree named separately;
fuel was previously implicit). Weighted replay total 13 -> 16 by
splitting, 13 -> 10 by closure alone; report both numbers with
classes as the evidence (splitting raises countable weight by
making implicit subterms explicit -- the doppler correction, not
regression). Content-weighted htransfer-proper: 16 -> 13.

## 4. DOPPLER FIELDS

- T6: N_before 1 (remainder lump) -> N_after 0 open (converted;
  unguarded-reading residual named in Sec. 1, not an open term
  under guard folding). Net shift +1 closed. Depth: bound-form
  stratum -> junk-extension stratum. error_named: yes (off-guard
  region named exactly). ETA T6: 0.
- T7: N_before 1 lump -> N_after 3 open subfields (sim, fuel-inst,
  agree) + 1 discharged (enc). Net shift: +1 closed (enc), +2 net
  named-open spawned by splitting. Depth: coding-lemma stratum ->
  simulation/fuel/agreement strata. error_named: yes
  (T7-sim: clone multi-tape → OCode simulation, no banked route
  except TM2 reduction). ETA: unbounded de novo; TM2 route would
  price sim at the clone→TM2 port (unmeasured).
- Combined loop: closed 2, spawned 2 net; error_named yes.

## 5. KERNEL

`powershell -ExecutionPolicy Bypass -File lean-build-slot.ps1
-Mode Run -Owner transfer-decomp -Command "cd lean; lake env lean
TransferDecompShadow.lean"`: BUILD-END EXIT=0. Axiom prints for
`bound_nonneg`, `accThrDecider_of_guarded`, `OEvalnQ_mono`,
`tmConstructivePoly_of_checkerOf`, `pair_enc_roundtrip`,
`pair_dec_roundtrip`, `fuel_le_eval_id`, `fuel_le_eval_const`,
`fuel_le_eval_trans`, `checkerOf_of_codingDecomp`,
`codingDecomp_of_checkerOf`, `checkerCoding_iff_decomp` (and
loop_01 theorems): standard trio [propext, Classical.choice,
Quot.sound] or subsets; 0 sorryAx. First wrapper invocation
failed on shell quoting only (nested-command terminator), no
Lean content; second invocation compiled with two fixable errors
(beta-reduction before `if` rewrites; explicit args to
`Nat.unpair_pair`), fixed in-file and rebuilt green.

## 6. REFINED FRONTIER

1. T2 lockstep landing + clone binding (unchanged; not this
   room's blocker per brief -- lockstep_02 owns the landing).
2. T4 hierarchy step consumption (target fixed by loop_01 iff).
3. T7-sim (TM2 route pricing), T7-agree, T7-fuel instantiation.
T6 closed. No P=NP/P!=NP claim, no lower-bound claim.
Sister files read only.
