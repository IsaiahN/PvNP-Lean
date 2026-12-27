# Loop frontier_tierc_9: SETTLEMENT / FRONTIER-LINK — Tier C tied DetAdd field, `DetAddTiedField K P`: PARTIAL, converse isolated to rounding-closure of `P`

DECIDES: whether tierc-8's named remainder — `DetAddTiedField K P`, the tied approximate hardness of `admCircuit` (the majority-threshold circuit-count exhibit, TierC4) under the binary-honest `runtimeOfClass P` — can be exhibited (honest tied-cost witness), or else what its minimal exact remaining step is; with the consumption (tied exact hardness, `CircuitCountTiedHardness`, SharpP) composed in.
HOURS: one separate Lean file (`lean/FrontierTierC9.lean`, namespace `FrontierTierC.TierC9`, importing only in-repo `FrontierTierC8` → TierC7 → TierC6 → TierC5 → TierC4 → TierC3 → TierC2 → TierC1 → Mint56 → Mint45) via the serialized slot (owner tierc-9). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-8 (`DetAddOpen` refuted as stated — detached `est`/`cost` existentials are inhabited by `est := adm, cost := 0`; `DetAddTied` repaired the approximate arm; toy instance discharged for all `K`; the field `DetAddTiedField K P` left as the minimal remaining step, with consumption into `SharpPHardCircuitCountP` discharged for `1 ≤ K` and the converse flagged as needing rounding-closure of `P`). The question this loop answers: can the rounding-closure be made explicit and discharged?
ANALOGUE: rounding a poly-time additive approximation of an integer count recovers the exact count (the integrality gap is `< 1/2` for `n ≥ 2`, `1 ≤ K`); this is why the tied approximate arm is the *stronger* (minimal) form of the adder question — exact tied hardness adds only the rounding step, and the rounding step itself is mechanism-free to discharge.
LIMIT: no P=NP, no P!=NP claim. The settled #P-hardness of circuit counting (Valiant 1979 / #SAT), the genuine poly-time TM-class identification (`P` adequate and rounding-closed), and the Mint56 cited fields (`CnfCountingReductionChain`, `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`) are named cited fields, never inhabited here.

## Result: PARTIAL with one named sub-field (kernel-checked)

### 1. The honest tied-cost witness (discharged, TierC4 replayed in tied vocabulary)

`honest_witness` — `runtimeOfClass P` is `TiedCostHonest`: the charged runtime always pays the output bit-length (`honest_ge_bitLenOf`). `honest_poly_of_P` — a `P`-estimator with poly bit-length is in the derived `PolyTimeClass` (the runtime charges exactly the bit-length on the `P` branch). `honest_ge_two_pow_of_notP` — non-`P` estimators are charged at least the exhaustive `2^n` (= TierC1 `ieCost n`), which defeats every poly bound. This is the cost side of the tied field: hardness, if any, must come from `#P`, not from output size (TierC4's unary-gap moral).

### 2. The rounded estimator exhibit (discharged)

`roundEst est := if n ≤ 1 then admCircuit n else ⌊est n + 1/2⌋₊` — the approximation of the integer count rounded to the exact count, with a finite patch at the only points where `epsPoly K n` can fail to be `< 1/2` (`n = 0` always; `(n, K) = (1, 1)`).
* `epsPoly_lt_half_of_ge_two` — for `n ≥ 2`, `1 ≤ K`: `epsPoly K n < 1/2` (via `(n+1)^K ≥ 3` and `one_div_lt_one_div_of_lt`).
* `roundEst_eq_of_ge_two` — rounding recovers the exact count for `n ≥ 2`: the error `< 1/2` puts `est n + 1/2` in `[a, a+1)` over the integer count `a = bruteAccept (majPred n)` (`Nat.floor_eq_iff`, from `est n ≥ a - epsPoly` and `est n ≤ a + epsPoly`).
* `roundEst_small` / `roundEst_eq_adm` — patched points by definition, the rest by rounding: `roundEst est = admCircuit` globally.
* `roundEst_error_le` — error exactly `0 ≤ epsPoly` (positivity). `roundEst_bitLenPoly` — poly bit-length (function equality into TierC4's `admCircuit_bitLenPoly`; no magnitude argument needed). `roundEst_tiedCost_le` — tied cost `≤ 1 · (n+1)^K` once in `P` (runtime = bit-length = exhibit's `≤ (n+1)^1`, padded to `K`). `roundEst_exactTiedCounter` — it is an exact tied counter the moment the class keeps it inside `P`.

### 3. The converse: SharpP + rounding-closure ⇒ tied approximate hardness (discharged modulo `RoundPatchClosure`)

`RoundPatchClosure K P` — the one named hypothesis: every `P`-estimator approximating `admCircuit` within `epsPoly K` rounds (with the finite patch) to an estimator still in `P`. `sharpP_roundClosure_imp_detAddTiedField` — `SharpPHardCircuitCountP P` + `RoundPatchClosure K P` give `DetAddTiedField K P` (for `1 ≤ K`): a tied witness `est` must be in `P` (else the `2^n` charge defeats the poly bound via `exists_pow_gt_mul`, as in TierC5's `tiedHardness_empty`); the closure keeps `roundEst est` in `P`; `roundEst est = admCircuit` (discharged), contradicting SharpP. Hence the sharp index: `detAddTiedField_iff_sharpP_of_roundClosure` — under rounding-closure and `1 ≤ K`, `DetAddTiedField K P ↔ SharpPHardCircuitCountP P`. Forward is TierC8's unconditional consumption (replayed as `detAddTiedField_consumption`: `CircuitCountTiedHardness` + SharpP); backward is the new `RoundPatchClosure` consumption. Consumption into the TierC2 restricted trichotomy is discharged (`detAddTiedField_trichotomy`, via TierC4 `trichotomy_runtime` through TierC8 `detAddTiedField_imp_sharpP`).

### 4. Toy instance and calibration (discharged)

`toy_detAddTiedHardness_tierc9` — `DetAddTiedHardness admAll K toyCost` for every `K` (TierC8). Calibration: `detAddTiedField_empty` — the field is inhabited at `PEmpty` (vacuous closure + `sharpP_empty`); `roundClosure_empty` / `roundClosure_univ` / `not_sharpP_univ` — closure holds trivially at both degenerate classes, the universal class fails SharpP, so closure alone does no hardness work; `detAddTiedField_singleton_false` — the singleton class fails the field (discharged via TierC8's consumption + TierC5 `not_sharpP_singleton`).

## Build receipt

* Dependency olean already present (`FrontierTierC8.olean`); only the new file compiled.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-9 -Command "cd lean; lake env lean -R . FrontierTierC9.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-9 EXIT=0`, 0 errors, 0 `sorryAx` (2 deprecation warnings for `if_pos`/`if_neg`, renamed lemmas suggested by the toolchain).
* `... -o .lake/build/lib/lean/FrontierTierC9.olean FrontierTierC9.lean` → `BUILD-END owner=tierc-9 EXIT=0`.
* `#print axioms` for all 24 items (`honest_witness` … `tierc9_verdict`) all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

**PARTIAL, with one named sub-field.** `DetAddTiedField K P` (the tied approximate hardness of `admCircuit` under `runtimeOfClass P`) is not inhabited absolutely; it is pinned to a sharp index: under the named rounding-closure hypothesis `RoundPatchClosure K P` and `1 ≤ K`, it is *iff* `SharpPHardCircuitCountP P` (settled #P-hardness of circuit counting). Everything else is discharged: the honest tied-cost witness (`runtimeOfClass P` honesty + bit-length charge + `2^n` non-`P` charge), the rounded estimator exhibit (exactness for `n ≥ 2`, poly bit-length, tied cost `≤ (n+1)^K`, exact tied counter modulo membership), the consumption into `CircuitCountTiedHardness`, the SharpP reflection, and the TierC2 restricted trichotomy, plus the toy instance for every `K` and empty-/universal-/singleton-class calibration. The irreducible named residue is the joint: "`P` is the genuine poly-time TM class" (adequate AND rounding-closed) ∧ `SharpPHardCircuitCountP P` — settled #P-hardness of circuit counting (Valiant 1979 / #SAT) plus the class identification, cited never inhabited. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object was `DetAddOpen`.
* `DetAddOpen` (Mint56 `DET_ADD_COUNT adm K`) — **REFUTED as stated (tierc-8, `det_add_trivial`)**: detached `est`/`cost`. CLOSED as a statement.
* `ExactCountingIsHardField` (Mint56, un-gated) — REFUTED as stated (tierc-5). CLOSED.
* `RemainingField_ExactDepth3Hardness adm K` / `ExactCountingHardCore` (TierC1) — **REFUTED (tierc-8, `exactHardCore_false`)**. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness` (TierC2) — SUPERSEDED (tierc-3, tied cost). CLOSED as a statement.
* `SharpPHardCircuitCountP P` (TierC4/TierC5) — PARTIAL: under rounding-closure, iff `DetAddTiedField K P` (tierc-9 sharp index); as an abstract `P`-relative field it remains the named face of the joint residue (#P-hardness of circuit counting + class identification).
* `CircuitCountTiedHardness` (TierC3) — implied by `DetAddTiedField` (tierc-8/9 consumption); refuted at the StepClass index (tierc-7).
* `JointSharpField G K admSharp` (TierC6) — REFUTED (tierc-7). CLOSED.
* `DetAddTiedField K P` (tierc-8, sharpened tierc-9) — **THE minimal remaining step, PARTIAL**: tied approximate hardness of `admCircuit` under `runtimeOfClass P`; now iff SharpP under the single named hypothesis `RoundPatchClosure K P` (rounding-closure of `P`, never inhabited absolutely). OPEN (named sub-field).
* `RoundPatchClosure K P` (tierc-9, NEW) — the minimal named hypothesis for the converse: `P` closed under rounding (with finite patch) of `epsPoly`-approximations of the count; discharged vacuously at `PEmpty`, trivially at the universal class (which fails SharpP). OPEN as an abstract `P`-relative field (part of the joint residue above).
* `BinaryRuntimeAdequate P` — discharged for the exhibited StepClass (tierc-6); remains part of the abstract `P`-relative residue.
* `HoeffdingBoundedIndependent`, `WilliamsTransfer`, `DetAddEquivHittingSet`, `CnfCountingReductionChain` — cited (mint_56), never inhabited here.

Pathmap addendum (this room): Tier C's tied DET-ADD arm is PARTIAL at the sharp index of settled mathematics: the tied approximate hardness of the circuit-count exhibit under the binary-honest runtime is iff settled #P-hardness of circuit counting, modulo one named rounding-closure hypothesis on the class parameter `P` (rounding an `epsPoly < 1/2` approximation of the integer count recovers the exact count with poly tied cost, discharged here; only class membership is hypothesized); the honest tied-cost witness (`runtimeOfClass P`), the toy instance for all `K`, and the composition into `CircuitCountTiedHardness` / SharpP / the restricted trichotomy are all discharged. The joint (#P-hardness of circuit counting + class identification as genuine poly-time TM class) is the only open leaf; nothing else in the tied DET-ADD arm remains undischarged in this loop; no P=NP/P!=NP claim.
