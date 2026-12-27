# Loop frontier_tierc_7: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm, the joint at a genuinely #P-complete family: REFUTED — the StepClass identification swallows the hardness

DECIDES: whether the tierc-6 joint residue — `JointSharpField G K admSharp := (∀ est, G est ↔ StepClass est) ∧ ¬ StepClassK K admSharp` with `admSharp` a genuinely #P-complete circuit-count family (e.g. the Maj-padding image of #SAT via Mint56 `CnfCountingReductionChain`, Tier C EXACT arm) — can be inhabited, by exhibiting `admSharp` outside `StepClassK` (the genuine poly-time step class), or refuted by showing the StepClass identification swallows the hardness (the class is too big).
HOURS: one separate Lean file (`lean/FrontierTierC7.lean`, namespace `FrontierTierC.TierC7`, importing only in-repo `FrontierTierC6` → TierC5 → TierC4 → TierC3 → TierC2 → TierC1 → Mint56 → Mint45) via the serialized slot (owner tierc-7). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-6 (step class `StepClassK` exhibited with adequacy discharged from the step bound, sharp iff `TiedExactHardness ↔ ¬StepClassK` discharged at every `K`, joint isolated as one named sub-field `JointSharpField G K adm`, consumption discharged via `joint_wiring`; inherited exhibit `admCircuit` kernel-refuted as #P-hard, `stepClassK_admCircuit`: majority count is poly-time). The question this loop answers: is the joint refutable for the correct genuinely #P-complete target too?
ANALOGUE: Mint56's `Tc0OpenHyp` critique run a fifth time, now on the computability side: `StepClassK` membership quantifies an arbitrary integer model `f` and a step count `steps` with only the output-bit-length inequality `log₂ f + 1 ≤ steps n` — no TM transition, no evaluation gate. Membership is therefore poly output bit-length, not poly-time computation. A class whose membership imposes no computability gate contains every cube-count function, including any #P-complete family, so the identification `G ↔ StepClass` cannot witness settled #P-hardness.
LIMIT: no P=NP, no P!=NP claim. The settled #P-hardness of circuit counting (Valiant 1979 / #SAT) and the Mint56 `CnfCountingReductionChain` are named cited fields, never inhabited here.

## Result: REFUTED for every poly-time exponent K ≥ 1 (kernel-checked)

### 1. The swallow (discharged): every 2^n-bounded count lies in StepClassK 1

`log_le_of_le_two_pow`, `stepClassK_one_of_count` — for any integer model `cnt` with `cnt n ≤ 2^n`, the cast function lies in `StepClassK 1` (witness steps `n + 1` paying exactly the binary output length). No computability hypothesis is used: `f` is arbitrary.
`stepClassK_one_imp_K` — exponent monotonicity: `StepClassK 1` projects into every `StepClassK K` with `K ≥ 1`.

### 2. The candidate and the refutation (discharged)

`admSharp C n := (bruteAccept (C n) : ℝ)` for an arbitrary cube-predicate family `C` — the shape of a genuinely #P-complete counting family (Maj-padding image of #SAT via `CnfCountingReductionChain`). No predicate family is declared #P-complete and no hardness field is inhabited; the theorems hold for every `C`.

* `sharpCount_le` (`cnt n ≤ 2^n` via TierC4 `bruteAccept_le_two_pow`).
* `stepClassK_one_admSharp`, `stepClassK_K_admSharp` — the candidate lies in the step class at exponent 1 and hence at every `K ≥ 1`.
* `not_jointSharpField` — `JointSharpField G K (admSharp C)` is false at every `K ≥ 1` for any putative genuine class `G`. The hardness half is model-false, not merely unproved.
* `not_jointSharpField_under_chain` — the Mint56 `CnfCountingReductionChain` does not rescue the joint (the chain feeds hardness; the refuted conjunct is the hardness half itself).
* `not_tiedHardness_admSharp` — via the TierC6 sharp iff, tied exact hardness of `admSharp C` at `genuineRuntimeK K` is false: there is no hardness for `joint_wiring` to consume.
* `tierc7_verdict` — `¬ JointSharpField G 1 (admSharp C)` for every `C`.

### 3. The degenerate exponent K = 0 (discharged, excluded)

`not_stepClassK_zero_admAll` — `admAll` lies outside `StepClassK 0`, since its bit-length `n + 1` exceeds any constant `c`. Tied hardness at `K = 0` thus holds automatically for growing counts — an exponent artifact, not a complexity fact. The joint is scoped to `K ≥ 1`.

## Build receipt

* Dependency olean built first (missing): `lake env lean -R . -o FrontierTierC6.olean FrontierTierC6.lean` → `EXIT=0`, 20 items trio; olean copied to `lean/.lake/build/lib/lean/FrontierTierC6.olean` (the repo's `.lake` search path).
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-7 -Command "cd lean; lake env lean -R . FrontierTierC7.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-7 EXIT=0`, 0 errors, 0 `sorryAx`.
* `#print axioms` for all 11 items (`log_le_of_le_two_pow` … `not_stepClassK_zero_admAll`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

REFUTED (for `K ≥ 1`). The TierC6 joint cannot be inhabited at any genuinely #P-complete-style cube-count family `admSharp`: its membership in `StepClassK K` is discharged for every cube-predicate family, so the hardness conjunct `¬ StepClassK K admSharp` is false, and `JointSharpField G K admSharp` is refuted for every `G`, even under the cited Mint56 reduction chain. The StepClass identification swallows the hardness because the exhibited class is too big — membership is poly output bit-length with no computability gate. The tierc-6 residue is CLOSED as a statement. The degenerate `K = 0` hardness is automatic and excluded. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (`exactField_false`, tierc-5). CLOSED as a statement.
* `RemainingField_ExactDepth3Hardness adm K` (TierC1) — REFUTED as stated (`tierc1_remainingField_refuted`, tierc-2). CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness adm K P` (TierC2) — SUPERSEDED (tierc-3): tied-cost model. CLOSED as a statement.
* `SharpPHardCircuitCountP P := ¬ P admCircuit` (TierC4/TierC5) — **REFUTED relative to the exhibited StepClass and refuted at the inherited exhibit**: at `P := StepClassK K` the field is the TierC6 negation (`sharpP_stepClassK_rfl`), which is discharged false at `admCircuit` (`not_sharpStep_admCircuit`: majority count is poly-time). As an abstract `P`-relative field it remains the named joint residue only for a genuine TM class `G` — but no exhibited step class can discharge it.
* `CircuitCountTiedHardness adm K` (TierC3) — **REFUTED at the StepClass index** (`not_tiedHardness_admSharp`, tierc-7): tied hardness under `genuineRuntimeK K` is false for every cube-count family `admSharp C` at `K ≥ 1`. The general existential `CircuitCountTiedHardness` remains formally open only if the honest cost functional is not `genuineRuntimeK` (toy instance remains model logic). CLOSED at the exhibited step-model index.
* `JointSharpField G K admSharp` (TierC6) — **REFUTED (tierc-7, `not_jointSharpField`)**: `JointSharpField G K (admSharp C)` is false for every cube-predicate family `C` and every `K ≥ 1`, for every genuine class `G`, even under `CnfCountingReductionChain`. The step-class identification cannot witness settled #P-hardness. CLOSED as a statement.
* `StepClassK 0` hardness (tierc-7): `not_stepClassK_zero_admAll` — `K = 0` is degenerate; hardness there is automatic and not a complexity fact. Excluded.
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n)) — still OPEN (mint_56; untouched here, third conjunct of `TrichotomyRestricted`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed into the restricted trichotomy via `rand_add_count_of_hoeffding`).
* `BinaryRuntimeAdequate P` — for the exhibited `StepClassK` this is DISCHARGED (`adequate_stepClass`); as an assumed hypothesis over a param class `P` it remains part of the abstract joint residue, but the exhibited step class now shows the residue cannot be discharged at the step-model index.

Pathmap addendum (this room): Tier C's exact arm is REFUTED at the joint index: the TierC6 step class contains every cube-count function (`stepClassK_one_of_count`), so no genuinely #P-complete cube-count family lies outside `StepClassK K` at any `K ≥ 1`, and `JointSharpField G K admSharp` is kernel-refuted for every `G` — the identification swallows the hardness because membership is poly bit-length without a computability gate. The sharp iff, the honest runtime model and the chain consumption survive; the joint residue is closed. `DetAddOpen` remains the open middle arm. No P=NP/P!=NP claim.
