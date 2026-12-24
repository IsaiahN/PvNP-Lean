# Loop frontierb3b_mint_37: local-limit / Berry-Esseen / Stein route on `MissingLemma_SpectralLO` — PARTIAL (characteristic function, ℓ₂ normalization and scale invariance discharged; minimal local-limit field named)

DECIDES: Mint26's `MissingLemma_LTFWeightIndepRestriction` (Peres 2004 / Kane
2014 / CTW STOC2026 weight-independence via random restriction for LTFs), the
cited/capped external theorem behind mint_26's reductions
`thm45AvgCoverage_of_ltfWeightIndepRestriction` /
`thm45PartitionSelection_of_ltfWeightIndepRestriction`. This run attempts a
DISTINCT construction from mint_35's spectral window: the local-limit /
Berry-Esseen / Stein route — bound the small-ball probability
`P(|Σ εᵢwᵢ| ≤ 1)` via the local limit theorem (max atom ≤ C/√(Σwᵢ²)) with
explicit Berry-Esseen/Stein correction terms, instead of the spectral window.
HOURS: Python exact-enumeration checks FIRST (n ≤ 10, five weight families,
two threshold regimes); one separate Lean file
(`lean/FrontierB3bMint37.lean`, namespace `FrontierB3bMint.Mint37`, importing
`FrontierB3bMint35`) built via the serialized slot (owner mint-37): EXIT=0,
0 warnings, 0 errors, 0 sorryAx, trio axioms `[propext, Classical.choice,
Quot.sound]`.
PRIOR CASE: mint_35 (Stage 75): spectral window discharged; EO fiber route
refuted as weight-independent path; reduce-loop capped at `MissingLemma_SpectralLO`.
ANALOGUE: local-limit/Berry-Esseen justifies the same ℓ₂-normalized
anti-concentration via Fourier inversion (`E[e^{itS}] = ∏cos(t·wᵢ)`) and the
scale-invariant Stein ratio `ρ = Σ|w|³/‖w‖₂³` controlling the error.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound or CAPP claim.
The Mint26 statement is NOT discharged here; the minimal analytic remainder is
named `MissingLemma_LocalLimitLO` (capped, uninhabited).

## STAGE 77A: PYTHON CHECK — statement true as stated, local-limit majorant dominates

Exact enumeration (average bad fraction over all k-subsets I and all
2^{n-k} specs, n ≤ 10): equal weights (majority), superincreasing (2^i),
one huge + unit weights (M = 10^3 and 10^6), weights 1..n, random weights in
[-10,10], thresholds at the median. The local-limit majorant
`min(1, (1 + W_I/‖w_J‖₂)/√(m_J+1) + ρ_J)` with
`ρ_J = Σ_{j∈J}|w_j|³/‖w_J‖₂³` (C1 = C2 = 1) dominates the true bad fraction
in every non-trivial regime (worst ratio ≈ 0.53 for equal weights), and
equals it only in the trivial capped regime (bad fraction = 1). Hence no
counterexample and no corrected bounded-weight hypothesis needed for the
statement's truth.
The characteristic function identity `E[e^{itS}] = ∏ cos(t·wᵢ)` holds to
machine precision (≈ 1e-16) in all tested families, and the local-limit atom
bound `max atom ≤ 1/σ + ρ` holds with ratio ≤ 0.39. Script:
`PvNP-Lean/mint37_numeric_check.py` (+ `mint37_extra.py` for the
non-trivial-regime ratio).

## STAGE 77B: DISCHARGED BUILDING BLOCKS (kernel-checked)

1. **Characteristic function** — `charFun a t = ∏ᵢ cos(t·aᵢ)` with exact
   product factorization `charFun_zero` (`t = 0` gives 1),
   `charFun_erase` (one-factor peeling,
   `charFun a t = cos(t·aᵢ)·∏_{j≠i}cos(t·aⱼ)`), `charFun_scale`
   (`charFun (r•a) t = charFun a (r·t)`), and the uniform local-limit input
   `abs_charFun_le_one` (`|charFun a t| ≤ 1` via `Finset.prod_le_prod₀`).
2. **ℓ₂ normalization** — `sigmaOf a = √(Σaᵢ²)`, `rhoOf a = Σ|aᵢ|³/σ³`
   (0 if `σ = 0`); discharged `sigmaOf_scale` (`σ(r•a) = |r|·σ(a)`),
   `rhoOf_scale` (Stein ratio scale-invariant), `rhoOf_nonneg`,
   `outsideL2_scale` (outside ℓ₂ norm scales linearly under positive
   rescaling), `suppOutside_scale` (outside support invariant),
   `rhoOutside_scale` (gate-side Stein ratio scale-invariant), and hence
   `localLimitBound_scale` (the majorant is dimensionless in the gate scale).
3. **Berry-Esseen/Stein correction carried explicitly** — `localLimitBound`
   = (local-limit atom term `C1·(1+W_I/‖w_J‖₂)/√(m_J+1)` +
   Berry-Esseen/Stein correction `C2·ρ_J`) × total, capped at the total
   (pure cap when the outside weights vanish).
4. **Reused Mint35/Mint26 discharges (imported, not re-derived)** —
   `gateBadSpecs_le_totalSpecs`, `sum_gateBadSpecs_le_of_large`,
   `gateNonConstOnColumn_iff`, `not_weightedFiberBound`.

## STAGE 77C: MINIMAL REMAINING FIELD + DISCHARGED REDUCTION (capped loop)

`MissingLemma_LocalLimitLO` packages exactly the unproved analytic core in
local-limit form: (a) the per-column local-limit Littlewood–Offord bound
`gateBadSpecs g I ≤ localLimitBound C1 C2 g I` (local limit theorem atom
bound `max atom ≤ C/σ` converted to a small-ball bound over the window of
length `W_I`, plus the Berry-Esseen/Stein correction `C2·ρ_J`,
ℓ₂-normalized), and (b) its average over k-subsets
`≤ C0·k/√n·total`. No instance is claimed.

DISCHARGED REDUCTION: `ltfWeightIndep_of_localLimitLO :
MissingLemma_LocalLimitLO → Mint26.MissingLemma_LTFWeightIndepRestriction`
(per-I bound + `Finset.sum_le_sum` + clause (b)), and thence
`thm45AvgCoverage_of_localLimitLO` / `thm45PartitionSelection_of_localLimitLO`
by mint_26's already-discharged reductions. Every step around the field is
kernel-checked; only the local-limit LO bound + its averaging remain cited.

## Build receipt

`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-37 -Command "cd PvNP-Lean/lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint35.olean FrontierB3bMint35.lean"`
(dependency olean, Mint35's was missing) → BUILD-END EXIT=0.
`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-37 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint37.lean"`
→ BUILD-END owner=mint-37 EXIT=0, 0 warnings, 0 errors; `#print axioms` for
`charFun_zero`, `charFun_erase`, `charFun_scale`, `abs_charFun_le_one`,
`sigmaOf_scale`, `rhoOf_scale`, `rhoOf_nonneg`, `outsideL2_scale`,
`suppOutside_scale`, `rhoOutside_scale`, `localLimitBound_scale`,
`ltfWeightIndep_of_localLimitLO`, `thm45AvgCoverage_of_localLimitLO`,
`thm45PartitionSelection_of_localLimitLO` all `[propext, Classical.choice,
Quot.sound]`, 0 sorryAx.

## Verdict

PARTIAL (LOCAL-LIMIT PATH): the Mint26 statement passed the exact-enumeration
truth check unchanged (no corrected hypothesis needed; C1 = C2 = 1 suffices
as majorant in all tested families); the characteristic function
factorization `∏cos`, the uniform bound `|charFun| ≤ 1`, the ℓ₂
normalization (`sigmaOf`, `rhoOf`), the outside-support/ℓ₂/Stein-ratio scale
invariance, and all reductions to Mint26's external theorem and to Thm 4.5
(both forms) are discharged; the reduce-loop is capped at the single named
local-limit field `MissingLemma_LocalLimitLO`, an independent second priced
route to the same LTF engine alongside mint_35's spectral field.

Updated Tier B open-field list:

- `MissingLemma_LocalLimitLO` — cited, capped (mint_37; implies
  `MissingLemma_LTFWeightIndepRestriction` by discharged reduction;
  independent second route alongside `MissingLemma_SpectralLO`)
- `MissingLemma_SpectralLO` — cited, capped (mint_35; implies
  `MissingLemma_LTFWeightIndepRestriction` by discharged reduction)
- `MissingLemma_LTFWeightIndepRestriction` — cited, capped (mint_26;
  now also implied by `MissingLemma_SpectralLO` and `MissingLemma_LocalLimitLO`)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `MissingLemma_AlmanWilliamsPointwise ε` — superseded, unrefuted (open)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_DNFThresholdWidth γ` — cited, capped (mint_34)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

No P=NP/P!=NP claim.
