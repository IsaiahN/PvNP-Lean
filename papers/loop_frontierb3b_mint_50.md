# Loop frontierb3b_mint_50: SETTLEMENT / FRONTIER-LINK — per-column scale-invariance discharged; average conversion isolated exactly (AvgConversionStep = spectral average; Stein-ratio Jensen gap named)

DECIDES: whether the per-column σ/ρ majorant is scale-invariant as
mint_35's scale lemmas state (`gateBadSpecs` invariant vs. `W_I` scaling by
`λ`) — and whether mint_44's `AvgConversionStep` (the `k`-average of the
larger majorant) converts to the needed bound.
HOURS: one separate Lean file (`lean/FrontierB3bMint50.lean`, namespace
`FrontierB3bMint.Mint50`, importing only the in-repo olean
`FrontierB3bMint44` — which transitively gives Mint37/35/32; no
cslib-frontier imports) via the serialized slot (owner mint-50).
PRIOR CASE: mint_35 (spectral per-column majorant; `gateBadSpecs_scale` /
`absWeightIn_scale`; `not_weightedFiberBound` refuting the raw weighted form),
mint_37 (`outsideL2_scale` / `suppOutside_scale` / `rhoOutside_scale` /
`localLimitBound_scale` — the local-limit majorant's scale invariance;
`MissingLemma_LocalLimitLO`), mint_40 (B3: `powersetCard k ↔
{S // card = k}`; FIELD CLOSED for `MissingLemma_LTFWeightIndepRestriction`),
mint_44 (`windowMajorant_eq_spectralBound` + `spectralBound_le_localLimitBound`
discharged; residuals `MissingLemma_SpectralLO_restriction` /
`MissingLemma_LocalLimitLO_restriction` + `AvgConversionStep`).
ANALOGUE: scaling a gate by `λ > 0` must not change the per-column bound —
only the σ-normalized (dimensionless) ratios `W_I/σ_J`, `ρ_J` survive; the
raw `W_I·FmaxSpec` does not. For the average, the `k`-sum is an average over
k-subsets, and the Stein term `ρ_J = L3_J/σ_J³` is not concave in the
restricted weights — Jensen goes the wrong way (convex `x^{-3/2}`).
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans take
hours): mint_40's Kane–Williams closure is carried only as mint_44's named
hypothesis `KaneWilliamsClosed`; B3 transport is re-proved here.

## Result: PARTIAL (scale-invariance discharged; conversion isolated exactly — the `C2 = 0` average is the spectral average itself; only the `C2 > 0` Stein average is a new field)

### 1. Per-column scale-invariance (DISCHARGED)

* `spectralRatio_scale` — `W_I/σ_J` is exactly invariant: both scale by
  `λ`, the factor cancels (`mul_div_mul_left`); holds even at `σ_J = 0`
  (Lean `x/0 = 0`).
* `spectralBound_scale` — Mint35's capped spectral majorant is exactly
  invariant under positive rescaling (componentwise: `W_I → λW_I`,
  `σ → λσ`, `W_I/σ → W_I/σ`, support and total invariant). This was the
  missing half of mint_37's `localLimitBound_scale`.
* `windowMajorant_scale` (via mint_44's window form), `localLimitBound_scale`
  (re-quoted mint_37), `perColumn_scale_transfer` (the per-column bound is a
  scale-invariant statement), `scaleBehavior_summary` (full table).
* `outsideL2_scaleGate_zero` / `spectralBound_scaleGate_zero` — the `λ = 0`
  degenerate end collapses to the pure cap: positivity (`0 < λ`) is
  load-bearing; the corrected form is positive-scale invariance.
* `weightedForm_refuted` + `dictator_scale_counterexample` (kernel-checked:
  `n = 1` dictator, `W_I`: `1 → 2` under doubling, `gateBadSpecs` unchanged;
  mint_35's `not_weightedFiberBound` re-quoted) — the naive scale-invariance
  claim for the un-normalized form is REFUTED; the σ-normalized form above
  is the corrected form.

### 2. Average conversion (isolated exactly)

* `spectralBound_eq_localLimitBound_zero` — at `C2 = 0` the local-limit
  majorant IS the spectral majorant, termwise (ring identity under the
  same cap). Hence mint_44's `AvgConversionStep` is not a new analytic
  input: `avgConversionStep_iff_spectralAvg` is an IFF with Mint35's
  spectral average clause (`sum_localLimitBound_zero_eq_sum_spectralBound`),
  and `localLimitRestriction_of_spectralRestriction` discharges the whole
  mint_44 residual modulo the cited spectral field itself (pointwise via
  mint_44's `spectralBound_le_localLimitBound`, average via the termwise
  identification). `ltfWeightIndep_of_spectralRestriction` composes to
  Mint26.
* B3 transport re-proved: `sum_powersetCard_eq_sum_subtype` +
  `avgStep_sum_eq_subtype` (mint_40's `Ω = {S // card = k}` shape; no cslib
  import).
* Trivial regime `√n ≤ k` discharged unconditionally (generic
  `sum_le_of_le_total`, mint_35's `sum_gateBadSpecs_le_of_large` shape):
  `avgConversionStep_trivial_regime`, `largerMajorantAvg_trivial_regime`,
  and for the Stein term (`rhoOutside_le_one`, discharged: `L3 ≤ σ³`
  termwise; `rhoAverage_trivial_regime` with `Cρ = 1`).
* The genuinely larger majorant (`C2 > 0`) splits pointwise
  (`localLimitBound_le_add_rho`: `min T (u+v) ≤ min T u + v`) and in sum
  (`sum_localLimitBound_le_add_rho`); `largerMajorantAvg_of_fields` gives
  the exact decomposition with constant `C0a + C2·Cρ`.
* NAMED FIELD `RhoAverageField` — the `k`-average of `rhoOutside`. This is
  the only component of the `C2 > 0` average not covered by the `C2 = 0`
  identification, the closed Kane–Williams average, or the trivial regime.
  The Jensen/power-mean obstruction: `ρ_J = L3_J/σ_J³` is neither concave
  nor convex in the restricted weights; `x ↦ x^{-3/2}` is convex, so Jensen
  bounds `E[σ^{-3}]` from BELOW (wrong direction for an upper bound);
  closing the gap needs the power-mean comparison `E[L3/σ³]` vs
  `E[L3]/E[σ³]` (Jensen gap) — exactly this field.
  `localLimitRestriction_of_spectral_and_rhoField` records the full
  `C2 > 0` local-limit field modulo the spectral field + `RhoAverageField`.

## Build receipt

* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-50 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint50.lean"`
  → `BUILD-END owner=mint-50 EXIT=0`, 0 errors, 0 warnings, 0 sorryAx.
  Dependency oleans built first via the same wrapper (in-repo only):
  `FrontierB3bMint44.olean` (was missing; Mint37/35/32 already present),
  then `FrontierB3bMint50.olean` written.
* `#print axioms` for all 33 discharged theorems
  (`spectralRatio_scale` … `mint50_verdict`) all
  `[propext, Classical.choice, Quot.sound]` (trio) or axiom-free
  (`mint50_verdict`). No `sorryAx` anywhere.

## Verdict

PARTIAL: per-column scale-invariance discharged exactly (σ/ρ majorant is
provably exactly invariant; naive weight form refuted with kernel
counterexample + corrected positive-scale form). Average conversion
isolated exactly: mint_44's `AvgConversionStep` is proved to be verbatim
the spectral average clause, so the spectral field implies the local-limit
field outright; the only new residual is the `C2 > 0` Stein-ratio average
`RhoAverageField` (Jensen/power-mean gap), with the trivial regime
discharged. No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)** (named hypothesis `KaneWilliamsClosed` for this file)
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; the per-column scale-invariant bound — scale-invariance of its majorant discharged here)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: now discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50 `localLimitRestriction_of_spectralRestriction`); full `C2 > 0` form modulo `RhoAverageField` (`localLimitRestriction_of_spectral_and_rhoField`)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**: it is IFF the spectral average clause at `C1`; trivial regime `√n ≤ k` unconditional
- `RhoAverageField` — cited, capped (mint_50; NEW — `k`-average of `rhoOutside`, Jensen/power-mean gap; trivial regime `√n ≤ k` discharged)
- Per-column scale-invariance — **DISCHARGED (mint_50)**: `spectralBound_scale` / `windowMajorant_scale` / `localLimitBound_scale` + refutation of the naive weight form
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38 Berry-Esseen form; restored as named hypothesis, oleans unavailable)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33; subcube-only per mint_41)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42; covering route refuted)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44 `perLayer_of_KW`); Håstad per-layer import pending (OpenGoat note-126)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B's mint_44 residuals close exactly —
the per-column σ/ρ majorant is proved scale-invariant (naive weight form
refuted), and `AvgConversionStep` is identified with the spectral average
clause (B3 transport re-proved), leaving only `RhoAverageField` (Stein
Jensen gap) as the new open average field. No P=NP/P!=NP claim.
