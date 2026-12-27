# Loop frontier_tierc_8: SETTLEMENT / FRONTIER-LINK — Tier C DET-ADD arm, `DetAddOpen`: REFUTED as stated (detached cost), one tied sub-field remains

DECIDES: whether `DetAddOpen` — Mint56's `DET_ADD_COUNT adm K`, the poly-rate deterministic adder for the depth-3 acceptance count at rate `epsPoly K = 1/(n+1)^K` (the last Tier C EXACT-arm residue after tierc-7's joint refutation) — is inhabited, by exhibiting a deterministic poly-cost estimator, or refuted as formalized.
HOURS: one separate Lean file (`lean/FrontierTierC8.lean`, namespace `FrontierTierC.TierC8`, importing only in-repo `FrontierTierC7` → TierC6 → TierC5 → TierC4 → TierC3 → TierC2 → TierC1 → Mint56 → Mint45) via the serialized slot (owner tierc-8). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-7 (the StepClass identification swallows hardness: every `2^n`-bounded count lies in `StepClassK 1`, so the joint `JointSharpField G K admSharp` is refuted at every `K ≥ 1` for every cube-count family; tierc-6 residue CLOSED as refuted, `DetAddOpen` still OPEN). The question this loop answers: does the same bit-length collapse refute (or does the StepClass swallow rescue) the deterministic adder?
ANALOGUE: Mint56's `Tc0OpenHyp` critique a sixth time, now on the DET-ADD arm itself: `Tc0OpenHyp` was trivial because its error function could be `0` with no cost gate; the DET-ADD arm repaired the error side (rate `1/poly(n)`) but kept the other side ungated — `est` and `cost` are independent existentials. TierC3 already diagnosed this detachment for exact counting and repaired it with tied cost; DET-ADD was never given the same treatment. This loop applies the TierC3 tie to the approximate arm.
LIMIT: no P=NP, no P!=NP claim. The settled #P-hardness of circuit counting (Valiant 1979 / #SAT), the Mint56 `CnfCountingReductionChain`, `HoeffdingBoundedIndependent`, `WilliamsTransfer` and `DetAddEquivHittingSet` are named cited fields, never inhabited here.

## Result: REFUTED as stated; PARTIAL remainder with one named sub-field (kernel-checked)

### 1. The detached collapse (discharged): `DET_ADD_COUNT` is unconditionally true

`det_add_trivial` — for every `adm` and `K`, `DET_ADD_COUNT adm K` is inhabited by `est := adm`, `cost := 0`, `c := 0`: error `|adm n - adm n| = 0 ≤ epsPoly K n` (positivity), cost `0 ≤ 0 * (n+1)^K`. There is no hypothesis linking `cost` to `est`, so the poly bound does no work. `detAddOpen_trivial` — `DetAddOpen adm K` is a theorem for every `adm`, including every genuinely #P-complete cube-count family (`detAddOpen_trivial_despite_stepClass` at `admSharp C`). The open arm is refuted as an open problem: as formalized it is unconditionally true, exactly parallel to Mint56's `Tc0OpenHyp` critique and to TierC1/TierC2's detached exact arm.

The same collapse hits the exact arm TierC1 treated as open: `exactPolyCount_trivial` inhabits `ExactPolyCount` by the same witness, so `exactHardCore_false` — TierC1's `ExactCountingHardCore` is *false*, not merely unproved — and `trichotomyGated_false` — TierC1's `TrichotomyGated` is uninhabitable because its first conjunct is false. Mint56's `Trichotomy` is uninhabitable via its *first* (un-gated exact) arm while its *third* (DET-ADD) arm is vacuous (`mint56_trichotomy_uninhabitable_tierc8`).

### 2. The estimator/cost exhibit (TierC1, replayed in tied vocabulary)

`ie_error_le_epsPoly` — the inclusion-exclusion estimator `ieEst` is exact (error 0 ≤ `epsPoly`, `ie_error_zero`). `ie_tiedCost_eq` — its cost is exactly `ieCost n = 2^n` (`ie_cost_eq`). `ie_cost_defeats_poly3_tierc8` — that cost defeats `(n+1)^3` for `n ≥ 16` (Mint45 `cube_lt_two_pow`). This is the exhibit the genuine tied field must generalize from `(K = 3, c = 1, n ≥ 16)` to arbitrary `(c, K)`; detached, it proves nothing about `DetAddOpen`, because `DetAddOpen` never charges any estimator this cost.

### 3. The tie, repaired for the approximate arm (discharged)

`DetAddTied adm K tiedCost := ∃ est c, (∀ n, tiedCost est n ≤ c·(n+1)^K) ∧ (∀ n, |est n - adm n| ≤ epsPoly K n)` — the estimator pays its own cost; no detached witness. `DetAddTiedHardness := ¬ DetAddTied`.
`exactTied_imp_detAddTied` — exact tied counting implies tied approximate counting (error 0 ≤ `epsPoly`). `detAddTiedHardness_imp_tiedExactHardness` — tied approximate hardness implies tied exact hardness (contrapositive): the tied approximate field is the stronger, hence the minimal, form of the adder question.

### 4. The tie bites at the toy instance (discharged)

`toy_detAddTiedHardness` — at `toyCost` (output magnitude) and `admAll n = 2^n`, `DetAddTiedHardness admAll K toyCost` holds at every `K`: an `epsPoly ≤ 1` approximation to `2^n` forces `est n ≥ 2^n - 1`, hence `⌊est n⌋₊ ≥ 2^n - 1` (`Nat.le_floor`), while TierC3's `exists_pow_gt_mul K (c+1)` gives some `n` with `(c+1)·(n+1)^K < 2^n`, defeating `c·(n+1)^K` against that floor. `detached_not_tied` — `DET_ADD_COUNT admAll K ∧ DetAddTiedHardness admAll K toyCost` is inhabited: the detachment is exactly the gap between the trivial detached counter and the tied hardness. `toy_stepClassK_one` records the TierC7 calibration: `admAll ∈ StepClassK 1` (binary length `≤ n+1`) yet tied approximate hardness holds at `toyCost` — StepClass/bit-length membership is neither the tied cost nor a counter to it. The two collapses (TierC7's bit-length swallow, this loop's detachment) are independent; neither substitutes for the other.

### 5. The genuine remaining field (named, PARTIAL remainder)

`DetAddTiedField K P := DetAddTiedHardness admCircuit K (runtimeOfClass P)` — no poly-tied (binary-runtime) deterministic adder approximates the circuit-count exhibit within `epsPoly K`. Never inhabited here. Consumption, all discharged:
* `detAddTiedField_imp_tiedExactHardness` — tied approximate hardness gives tied exact hardness of the exhibit.
* `detAddTiedField_imp_circuitCountTiedHardness` — plus TierC4 honesty of `runtimeOfClass`, gives TierC3's `CircuitCountTiedHardness admCircuit K`.
* `detAddTiedField_imp_sharpP` (for `1 ≤ K`) — via TierC5's discharged reflection, the field *implies* `SharpPHardCircuitCountP P` (settled #P-hardness). The converse (SharpP ⇒ tied approximate hardness) would need rounding-closure of `P` (rounding an `epsPoly ≤ 1` approximation of an integer count to the exact count must stay in `P` at the tied cost) — not discharged; that is the minimal exact remaining step. Note the field is strictly stronger than SharpP, so it cannot be discharged from SharpP alone without that closure hypothesis.

## Build receipt

* Dependency olean built first (missing): `lake env lean -R . -o .lake/build/lib/lean/FrontierTierC7.olean FrontierTierC7.lean` → `EXIT=0`, 11 items trio.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-8 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierTierC8.olean FrontierTierC8.lean"` → `EXIT=0`; then the task's exact command `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-8 -Command "cd lean; lake env lean -R . FrontierTierC8.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-8 EXIT=0`, 0 errors, 0 `sorryAx`.
* `#print axioms` for all 19 items (`det_add_trivial` … `tierc8_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio; `ie_tiedCost_eq` lacks `Classical.choice`). No `sorryAx` anywhere.

## Verdict

**REFUTED as stated, PARTIAL remainder.** `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) is not open: it is unconditionally true for every `adm` and `K` because `est` and `cost` are detached existentials (`est := adm`, `cost := 0` satisfies it with error 0). TierC1's gated exact field and `TrichotomyGated` are likewise refuted, not open. With the TierC3 tie applied to the approximate arm (`DetAddTied`), tied approximate hardness is discharged at the toy instance for every `K` and is strictly stronger than tied exact hardness; the genuine remaining field is `DetAddTiedField K P` at `admCircuit` under `runtimeOfClass P`, with all consumption into TierC3/TierC5 discharged and the converse (SharpP ⇒ field) isolated to rounding-closure of `P`. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`/`detAddOpen_trivial`)**: inhabited for every `adm, K` by `est := adm, cost := 0`. CLOSED as a statement; the genuine form is the tied field below.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**: the gated exact arm is false, `TrichotomyGated` uninhabitable (`trichotomyGated_false`). CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL: refuted at the exhibited StepClass and at `admCircuit` (tierc-6/7); as an abstract `P`-relative field it is implied by (but does not imply) the new tied approximate field.
* `CircuitCountTiedHardness` (TierC3) — REFUTED at the genuine-runtime StepClass index (tierc-7); implied by `DetAddTiedField` (tierc-8 consumption).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8, NEW) — **the minimal remaining step**: tied approximate hardness of `admCircuit` under `runtimeOfClass P`; implies SharpP (discharged), converse needs rounding-closure of `P`. OPEN (named sub-field, PARTIAL remainder).
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.
* `BinaryRuntimeAdequate P` — discharged for the exhibited StepClass (tierc-6); remains part of the abstract `P`-relative residue.

Pathmap addendum (this room): Tier C's DET-ADD arm is REFUTED as stated — `DET_ADD_COUNT adm K` quantifies a detached `cost`, so `est := adm, cost := 0` inhabits `DetAddOpen` for every `adm, K`, and TierC1's gated exact arm is false for the same reason; the TierC3 tied-cost repair, applied to the approximate arm as `DetAddTied`, restores a genuine question, discharged as tied approximate hardness at the toy instance for every `K` (an `epsPoly ≤ 1` approximation to `2^n` still forces magnitude `≥ 2^n - 1`) and isolated for the circuit-count exhibit as the one named sub-field `DetAddTiedField K P`, which implies settled #P-hardness via TierC5. The TierC7 StepClass bit-length swallow is independent of this detachment and neither rescues nor refutes the tied adder. No P=NP/P!=NP claim.
