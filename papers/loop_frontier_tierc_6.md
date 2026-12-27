# Loop frontier_tierc_6: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm, the joint (P = genuine poly-time TM class ∧ settled #P-hardness of circuit counting): step-class model exhibited, sharp iff discharged, joint isolated as one named field; inherited exhibit refuted: PARTIAL with one named sub-field

DECIDES: whether the joint remaining after tierc-5 — "`P` is the
genuine poly-time TM class" ∧ settled #P-hardness of circuit
counting — can be discharged by exhibiting a genuine poly-time TM
class model (members genuinely running in poly time on binary
input, not the toy unary/honest-cost model) and wiring the settled
#P-hardness into `SharpPHardCircuitCountP` /
`CircuitCountTiedHardness`, and if not, what its exact remaining
step is.
HOURS: one separate Lean file (`lean/FrontierTierC6.lean`, namespace
`FrontierTierC.TierC6`, importing only in-repo `FrontierTierC5` →
TierC4 → TierC3 → TierC2 → TierC1 → Mint56 → Mint45) via the
serialized slot (owner tierc-6). No existing FrontierB3bMint*.lean
file edited.
PRIOR CASE: tierc-5 (field `SharpPHardCircuitCountP P := ¬ P admCircuit`
wired both directions into `CircuitCountTiedHardness` /
`trichotomy_tied`: forward consumption for every `K`, backward iff
`sharpP_iff_tiedHardness` for `1 ≤ K`; Mint56's ungated
`ExactCountingIsHardField` proved contradictory `exactField_false`;
empty class inhabits the field vacuously, singleton class fails it —
residue is the joint). The question this loop answers: can the
genuine-class half of the joint be exhibited, leaving only the
hardness half?
ANALOGUE: Mint56's `Tc0OpenHyp` critique and the tierc-3/4/5
critiques run a fourth time on the computability side: a computability
class `P` that is a bare Prop with no cost semantics of its own
(the tierc-4 situation: `BinaryRuntimeAdequate P` assumed) is not a
genuine TM class. The exhibited `StepClassK K` carries its own step
count as part of membership, so adequacy is discharged rather than
assumed.
LIMIT: no P=NP, no P!=NP claim. The Turing-machine class
identification and the settled #P-hardness of circuit counting
(Valiant 1979 / #SAT) are named cited fields, never inhabited here.

## Result: PARTIAL with one named sub-field (step class exhibited with adequacy discharged from the step bound; sharp iff at every K; joint consumption discharged — but the inherited majority-count exhibit `admCircuit` is kernel-refuted as a hard target)

### 1. The step class and adequacy for free (discharged)

`StepClassK K est` — an estimator `est` has an integer model `f`
with a step count `steps` paying for the binary output
(`Nat.log 2 (f n) + 1 ≤ steps n`) and poly-bounded
(`steps n ≤ c·(n+1)^K`): binary input (dimension `n`), binary output
paid first, poly time bound second; no unary output-magnitude charge
in the sense of TierC3's `toyCost`. The union class `StepClass` is
the union over exponents.

* `stepClassK_bitLenPoly` — adequacy from the step bound, no
  assumed hypothesis; contrast TierC4's named hypothesis
  `BinaryRuntimeAdequate P`, which is discharged for the exhibited
  class (`adequate_stepClass`). (Caveat: `StepClassK` is the
  runtime/procedural half of the TM model — the identification of
  step-bounded integer models with Turing-machine computability is
  part of the named joint field, not claimed here.)
* `genuineRuntimeK K` — TierC4's `runtimeOfClass` at the exhibited
  class `StepClassK K`: members are charged exactly their binary
  output length, non-members `bitLen + 2^n`; honest
  (`genuineRuntimeK_honest`).
* `sharpStep_iff_tiedHardness` — the discharged sharp index:
  `TiedExactHardness adm K (genuineRuntimeK K) ↔ ¬ StepClassK K adm`,
  both directions, every `K`, no padding (contrast TierC5's
  `1 ≤ K` reflection: exponent-matching membership rejects the
  witness in both directions directly).
* `sharpP_stepClassK_rfl` — TierC5's field at `P := StepClassK K`
  is definitionally the TierC6 negation; TierC5 consumption is
  replayed (`circuitCountTiedHardness_of_sharpStepK`) and the
  general-adm wiring goes through the existential
  `CircuitCountTiedHardness` with witness `genuineRuntimeK K`
  (`circuitCountTiedHardness_of_notStepK`, `genuine_consume_chain6`,
  `trichotomy_of_sharpStepK`).
* Non-degeneracy: zero lies in `StepClassK 0`; `admAll` (2^n) lies in
  `StepClassK 1` with `steps n = n+1` paying exactly
  `log₂(2^n)+1` (`stepClass_zero`, `stepClassK_admAll`,
  `stepClass_admAll`); `toy_unary_gap6` makes the toy contrast
  kernel-sharp.

### 2. Refutation calibration: the majority-count exhibit is poly-time (discharged)

`stepClassK_admCircuit` — the previous exhibit `admCircuit` lies in
`StepClassK 1` (its integer model is its floor, whose binary length
is ≤ n+1 by TierC5 `admCircuit_bitLen_le`, paid by `steps n = n+1`).
Hence `not_sharpStep_admCircuit` — the joint at the inherited
exhibit is refuted: majority counting is poly-time, not #P-hard. The
joint cannot close at `admCircuit`; the correct hard target is a
genuinely #P-complete circuit-count family (e.g. the Maj-padding
image of #SAT via Mint56 `CnfCountingReductionChain`).

### 3. The remaining field (one named sub-field, never inhabited)

`JointSharpField G K adm := (∀ est, G est ↔ StepClass est) ∧ ¬ StepClassK K adm`
with `G` the genuine Turing-machine class and `adm` a genuinely
#P-complete circuit-count family — class identification ∧ settled
#P-hardness. Consumption is discharged (`joint_wiring`,
`joint_imp_sharpStepK`): the field yields `CircuitCountTiedHardness
adm K` and the restricted trichotomy through `genuineRuntimeK K`.

## Build receipt

* Dependency oleans already present (`FrontierTierC5.olean` chain
  through Mint56/Mint45/Shadow unchanged); only the new file compiled
  (plus one direct and one slot-wrapped rerun, the latter the
  receipt command).
* `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner
  tierc-6 -Command "cd lean; lake env lean -R . FrontierTierC6.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-6 EXIT=0`,
  0 errors, 0 `sorryAx`.
* `#print axioms` for all 20 items (`stepClassK_bitLenPoly` …
  `tierc6_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

PARTIAL, with one named sub-field. A genuine step-model of the
poly-time estimator class is exhibited (`StepClassK`), with
adequacy discharged from the step bound
(`stepClassK_bitLenPoly`, `adequate_stepClass`), the sharp iff to
tied hardness at every `K` discharged, TierC5 wiring replayed
(`sharpP_stepClassK_rfl`, `circuitCountTiedHardness_of_sharpStepK`,
`trichotomy_of_sharpStepK`), non-degeneracy exhibited (zero and
`admAll` lie in the class), and the joint consumption discharged
(`JointSharpField` → `joint_wiring`). New refutation: the inherited
majority-count exhibit `admCircuit` lies in the step class
(`stepClassK_admCircuit`, `not_sharpStep_admCircuit`), so the joint
is REFUTED at that exhibit. The sole remaining step is
`JointSharpField G K admSharp` — the genuine TM class `G` is the
exhibited step class, and `admSharp` (a #P-complete circuit-count
family) lies outside it. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated
  (`exactField_false`, tierc-5). CLOSED as a statement.
* `RemainingField_ExactDepth3Hardness adm K` (TierC1) — REFUTED as
  stated (`tierc1_remainingField_refuted`, tierc-2). CLOSED as a
  statement.
* `RemainingField_PolyTimeExactHardness adm K P` (TierC2) — SUPERSEDED
  (tierc-3): tied-cost model. CLOSED as a statement.
* `CircuitCountTiedHardness adm K` — **PARTIAL (tierc-6, sharpened)**:
  the runtime half of the joint is exhibited as `StepClassK` with
  adequacy proved (`stepClassK_bitLenPoly`) and the sharp iff
  discharged `sharpStep_iff_tiedHardness`; but the previous exhibit
  `admCircuit` is REFUTED as a hard target (`stepClassK_admCircuit`:
  majority count is poly-time). Remaining: the single named
  sub-field `JointSharpField G K admSharp` — class identification
  ∧ settled #P-hardness for a genuinely #P-complete circuit-count
  family. Toy instance (`admAll`/`toyCost`, unary scale) remains only
  model logic (`toy_unary_gap6`).
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n))
  — still OPEN (mint_56; untouched here, third conjunct of
  `TrichotomyRestricted` / `trichotomy_of_sharpStepK`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed into the
  restricted trichotomy via `rand_add_count_of_hoeffding`).
* `BinaryRuntimeAdequate P` — for the exhibited `StepClassK` this is
  now DISCHARGED as a theorem (`adequate_stepClass`); as an assumed
  hypothesis over a param class `P` it remains part of the joint
  residue (class identification half of `JointSharpField`).

Pathmap addendum (this room): Tier C's exact arm is PARTIAL at the
step-model index: the genuine poly-time estimator class is exhibited
with adequacy discharged from the step bound and the sharp iff to
tied hardness discharged at every exponent, but the inherited
majority-count exhibit is kernel-refuted as #P-hard (it is
poly-time), so the joint residue is exactly the identification of the
genuine TM class with the step class together with settled
#P-hardness of a genuinely #P-complete circuit-count family. No
P=NP/P!=NP claim.
