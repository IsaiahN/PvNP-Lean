# Loop frontierb3b_mint_53: SETTLEMENT / FRONTIER-LINK — Mathlib convex-rpow Jensen import for `RhoAverageField`: Jensen direction is wrong (reverse refuted); chain discharged modulo corrected field `RhoAverageField_ineq`

DECIDES: whether Mathlib's convex-rpow Jensen + power-mean machinery
closes Mint50's `RhoAverageField` (the `C2 > 0` Stein-ratio average:
`Σ_I ρ_J ≤ Cρ·(k/√n)·choose`, `ρ_J = L3_J/σ_J³`).
HOURS: one separate Lean file (`lean/FrontierB3bMint53.lean`, namespace
`FrontierB3bMint.Mint53`, importing only in-repo `FrontierB3bMint50` — hence
Mint37/35/44 — plus Mathlib analysis modules; no cslib-frontier imports)
via the serialized slot (owner mint-53).
PRIOR CASE: mint_50 (`RhoAverageField` named: Stein Jensen/power-mean gap,
`x^{-3/2}` convex so Jensen bounds the wrong way; `localLimitBound_le_add_rho`
Stein split; `spectralBound_eq_localLimitBound_zero`;
`avgConversionStep_iff_spectralAvg`; trivial regime `√n ≤ k` discharged),
mint_52 (the pattern for importing a Mathlib lemma to discharge a named
field: exact repo name, scope checked, kernel grade).
ANALOGUE: `ρ_J = L3_J·(σ_J²)^{-3/2}` — the `x ↦ x^{-3/2}` factor is convex,
so Jensen lower-bounds its average; an upper bound on `E[ρ]` is the
opposite direction.
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans take
hours): cslib results are not needed here; Mathlib oleans are prebuilt.

## Result: REFUTED as a Jensen route (PARTIAL overall — the whole Mint50 chain is discharged modulo the corrected named field `RhoAverageField_ineq`)

### 0. Correction to the task premise (kernel-checked against Mathlib v4.37.0)

* `Real.convexOn_rpow` does not exist by that name, and root
  `convexOn_rpow` (Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean:213)
  covers only `1 ≤ p` — it does **not** cover `p ≤ 0`, so `p = -3/2` is
  **not** in its scope. Likewise `Real.rpow_arith_mean_le_arith_mean_rpow`
  (Mathlib/Analysis/MeanInequalitiesPow.lean:77) requires `1 ≤ p`.
* The `p ≤ 0` coverage exists only in integer form: root `convexOn_zpow`
  (Mathlib/Analysis/Convex/Mul.lean:179) is convex on `(0,+∞)` for every
  `n : ℤ`, with power-mean companion
  `Real.zpow_arith_mean_le_arith_mean_zpow`. Both are imported by exact
  repo name below.
* The non-integer `p = -3/2` convexity is obtained by composition
  (`convexOn_rpow_neg_three_halves`): `x^{-3/2} = (x^{-1})^{3/2}`, an
  increasing convex rpow (`convexOn_rpow` at `p = 3/2`) composed with
  the convex `x ↦ x^{-1}` (`convexOn_zpow (-1)`), via `ConvexOn.comp`.

### 1. Imported lemmas (exact repo names, scope-checked)

* `convexOn_rpow_three_halves` — root `convexOn_rpow` at `p = 3/2` (`1 ≤ p`).
* `convexOn_zpow_neg_one` — root `convexOn_zpow (-1)` (all integers).
* `jensen_rpow_three_halves` — `Real.rpow_arith_mean_le_arith_mean_rpow`
  at `p = 3/2`: `(∑ wᵢzᵢ)^{3/2} ≤ ∑ wᵢzᵢ^{3/2}` (lower bound on `E[Z^{3/2}]`).
* `arith_mean_le_rpow_mean_three_halves` — `Real.arith_mean_le_rpow_mean`
  at `p = 3/2` (`1 ≤ p` direction only).
* `jensen_zpow_neg_one` / `jensen_zpow_neg_three` —
  `Real.zpow_arith_mean_le_arith_mean_zpow` at `m = -1, -3`
  (lower bounds on `E[Z^{-1}]`, `E[Z^{-3}]`, `zᵢ > 0`).
* `convexOn_rpow_neg_three_halves` + `jensen_rpow_neg_three_halves` —
  convexity of `x^{-3/2}` on `(0,+∞)` by the composition above, hence
  `(∑ wᵢzᵢ)^{-3/2} ≤ ∑ wᵢzᵢ^{-3/2}` for `zᵢ > 0`. Exact direction:
  a **lower** bound on `E[Z^{-3/2}]`.

### 2. Direction check — the needed upper bound is refuted

* `reverse_jensen_zpow_neg_one_false` — with weights `1/2, 1/2` and
  values `1, 3`: `E[Z^{-1}] = 2/3 > 1/2 = (E Z)^{-1}` (kernel `norm_num`).
* `reverse_jensen_zpow_neg_three_false` — values `1, 2`:
  `E[Z^{-3}] = 9/16 > 8/27 = (E Z)^{-3}`.
* `jensen_gap_strict_zpow_neg_one` — the gap is quantitatively `1/6 > 0`:
  Mint50's `E[L3/σ³]` vs `E[L3]/E[σ³]` Jensen gap is real and strict, and
  Jensen bounds it only from below. No Mathlib lemma quoted here has the
  upper-bound (reverse) direction; the reverse is false in general.
* `rhoOutside_eq_l3_mul` — pointwise, for `σ ≠ 0`:
  `ρ_J = L3_J·(σ_J²)^{-3/2}` (the exact shape `jensen_rpow_neg_three_halves`
  applies to — as a lower bound, with `L3_J` varying over `J` and not
  factoring out of the average). `outsideL2_nonneg` discharged alongside.

### 3. Chain discharged modulo the corrected field

* CORRECTED NAMED FIELD `RhoAverageField_ineq : Prop := Mint50.RhoAverageField`
  — the `k`-average of `rhoOutside`, carried with its exact Jensen-gap
  content (upper bound on `E[L3·(σ²)^{-3/2}]`, which the imported
  Jensen/power-mean lemmas do not supply). This is the sole remaining
  analytic input for `C2 > 0`.
* `largerMajorantAvg_of_rhoField_ineq` — re-quote of Mint50's
  `largerMajorantAvg_of_fields` under the corrected field's name
  (constant `C0a + C2·Cρ`).
* `localLimitRestriction_of_spectral_and_rhoField_ineq` — re-quote of
  Mint50's `localLimitRestriction_of_spectral_and_rhoField`: the full
  `C2 > 0` local-limit field from the spectral field +
  `RhoAverageField_ineq`.

## Build receipt

* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-53 -Command "cd lean; lake env lean -R . FrontierB3bMint53.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-53 EXIT=0`, 0 errors,
  0 warnings, 0 sorryAx. No dependency oleans needed building
  (Mint50 chain + Mathlib prebuilt).
* `#print axioms` for all 16 discharged theorems
  (`convexOn_rpow_three_halves` … `mint53_verdict`) all
  `[propext, Classical.choice, Quot.sound]` (trio) or axiom-free
  (`mint53_verdict`). No `sorryAx` anywhere.

## Verdict

REFUTED (as a Jensen route) / PARTIAL overall: Mathlib's convex-rpow Jensen
and power-mean machinery is imported by exact repo name and instantiated
(`p = 3/2`, integer `m = -1, -3`, and `p = -3/2` by composition), but every
instance bounds `E[φ(Z)]` from **below** (`(E Z)^p ≤ E[Z^p]`), while
`RhoAverageField` needs an upper bound; the reverse inequality is refuted
by kernel counterexamples. The whole Mint50 Stein-split chain
(`localLimitBound_le_add_rho` → `largerMajorantAvg_of_fields` →
local-limit field) is discharged modulo the corrected named field
`RhoAverageField_ineq`, which remains open with its Jensen gap named.
No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); full `C2 > 0` form modulo `RhoAverageField_ineq` (mint_50/mint_53 `localLimitRestriction_of_spectral_and_rhoField_ineq`)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` — cited, capped (mint_50 `RhoAverageField`, renamed mint_53; Jensen/power-mean gap; trivial regime `√n ≤ k` discharged; **the Mathlib Jensen-import route is REFUTED — direction wrong, reverse counterexamples kernel-checked**)
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B's `RhoAverageField` is **not** closed
by Mathlib convex-rpow Jensen — the import is corrected (root
`convexOn_rpow`/`rpow_arith_mean_le_arith_mean_rpow` cover only `1 ≤ p`;
`p ≤ 0` coverage is integer-only via `convexOn_zpow`; `x^{-3/2}` convexity
is discharged by composition), every Jensen/power-mean instance is
lower-bound direction, and the reverse direction needed for the Stein
average is refuted with kernel counterexamples. The field is carried
forward as `RhoAverageField_ineq` with the full Mint50 chain discharged
modulo it. No P=NP/P!=NP claim.
