# Loop frontierb3b_mint_58: SETTLEMENT / FRONTIER-LINK — `RhoAverageField_ineq` by direct L3 sum (no convexity): REFUTED by the 1-hot maximizing family; sharp unconditional bound `choose(n,k)`; corrected hypothesis is a named L3 moment-ratio cap

DECIDES: whether Mint50's `RhoAverageField` (Mint53's
`RhoAverageField_ineq`) — the `C2 > 0` Stein-ratio average
`Σ_{|I|=k} ρ_J ≤ Cρ·(k/√n)·choose(n,k)`, `ρ_J = L3_J/σ_J³` — can be
proved by direct summation over the finite column family, avoiding
convexity entirely.
HOURS: one separate Lean file (`lean/FrontierB3bMint58.lean`, namespace
`FrontierB3bMint.Mint58`, importing only in-repo `FrontierB3bMint55` —
hence Mint53/50/44/37/35; no cslib-frontier imports) via the serialized
slot (owner mint-58).
PRIOR CASE: mint_50 (`RhoAverageField` named; Stein split
`localLimitBound_le_add_rho`; `spectralBound_eq_localLimitBound_zero`;
`avgConversionStep_iff_spectralAvg`; trivial regime `√n ≤ k` discharged
from `ρ_J ≤ 1`), mint_53 (`rhoOutside_eq_l3_mul`: `ρ_J =
L3_J·(σ_J²)^{-3/2}`; Jensen direction wrong, reverse refuted; chain
discharged modulo `RhoAverageField_ineq`), mint_55 (uncapped field
refuted by 1-hot; `PerColumnMomentRatioCap` corrected field, direct-sum
discharge modulo it; cap itself refuted unrestricted).
ANALOGUE: `Σ_J L3_J/σ_J³` over the `choose(n,k)` columns — the average
is `∑ L3-form / #columns`, so the task is a bound on the direct sum of
per-column moment ratios.
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans
take hours): none needed; the verdict is a refutation plus a
conditional direct-sum discharge.

## Result: REFUTED (uncapped field is false) / PARTIAL with named L3 moment-ratio cap

### 1. The `k`-average as a direct L3 sum (no Jensen anywhere)

* `rhoOutside_eq_l3_mul_uncond` — Mint53's identity made unconditional:
  `ρ_J = L3_J·(σ_J²)^{-3/2}` also at `σ = 0` (there `ρ = 0` and
  `(0²)^{-3/2} = 0` as a real rpow). So the `k`-average **is** the direct
  sum `∑_{|I|=k} L3_J·(σ_J²)^{-3/2}`, termwise, over the explicit finite
  `Finset.powersetCard k univ`.
* `sum_rho_eq_sum_l3form` — the summed identity (finite sum, termwise).
* `sum_rho_le_choose` — DISCHARGED sharp unconditional upper bound
  `F(n,k) = choose(n,k)`: per-column `ρ_J ≤ 1` summed directly
  (`Finset.sum_le_card_nsmul`). This is the best bound of this shape —
  §2 shows it is attained up to `1` at `k=1`.

### 2. Explicit maximizing family (1-hot gate) — the uncapped field is false

For `n ≥ 2`, the 1-hot gate (`oneHotGate58`: `w_0 = 1`, `w_j = 0` else):

* `l3Outside_singleton_oneHot` / `outsideL2_singleton_oneHot` — for every
  singleton column `I = {j}`, `j ≠ 0`: `L3_J = 1`, `σ_J = 1` (single
  contributing index `0` outside `I`).
* `l3form_singleton_oneHot` — the L3 form is `1·(1²)^{-3/2} = 1`, i.e.
  `ρ_J = 1`, the per-column maximum. The "oddity can't be large on many
  columns at once" claim is FALSE: the 1-hot family is large on `n-1`
  columns at once.
* `sum_l3form_oneHot_ge` — DIRECT SUM lower bound:
  `∑_{|I|=1} L3_J·(σ_J²)^{-3/2} ≥ n - 1`, by
  `Finset.sum_le_sum_of_subset_of_nonneg` over the image of the `n - 1`
  singletons `{j}`, `j ≠ 0` (each contributes `1`; all other summands
  nonnegative by `l3form_nonneg`). `sum_rho_oneHot_ge` is the same bound
  for `ρ` via §1.
* `rhoAverageField_false` — `¬ Mint50.RhoAverageField`: given any
  candidate `Cρ`, choose `n` with `√n > Cρ + 2` (via
  `exists_nat_gt ((Cρ+2)²)`) and apply the bound at `k = 1`: the claimed
  `Cρ·(1/√n)·n = Cρ·√n` is exceeded by `n - 1`. At `k = 1` the ratio
  `(∑ ρ)/(k/√n·choose) ≥ (n-1)/√n → ∞`, so no uniform constant exists;
  `sum_rho_le_choose` (`choose`, attained to within `1`) is the sharp
  replacement. The only regime where the uncapped claim holds is the
  trivial regime `√n ≤ k` (`rhoAverage_trivial_regime`, Mint50 re-quote).
* `rhoAverageField_ineq_false` — the Mint53 corrected field name is
  the same statement, likewise refuted.

### 3. Corrected hypothesis (named field) + conditional direct-sum discharge

* `PerColumnMomentRatioCapL3 M` — the corrected named field in L3-identity
  form: every column satisfies
  `L3_J·(σ_J²)^{-3/2} ≤ M·(|I|/√n)`. `capL3_iff_cap` shows it is exactly
  Mint55's `PerColumnMomentRatioCap`. A **support-size cap alone does not
  imply it**: the 1-hot counterfamily has outside support `1`
  (the single index `0`) yet `ρ = 1` on `n-1` columns — the corrected
  hypothesis must cap the moment ratio itself, not the support.
* `rhoAverageField_of_capL3` — DISCHARGED modulo the cap, by direct sum
  only: `∑_{|I|=k} ρ_J = ∑ L3-form ≤ M·(k/√n)·choose(n,k)` via
  `Finset.sum_le_card_nsmul` (average at most `#columns` times the
  per-column cap, same constant `M`). No Jensen, no convex-rpow.
* `momentRatioCapL3_false` — the cap is false unrestricted: for every
  `M ≥ 0`, the 1-hot family at `√n > M + 1` has a column with L3-form
  `= 1 > M·(1/√n)`. So the cap cannot be proved for all gate families;
  it must be carried as a hypothesis.
* `largerMajorantAvg_of_capL3` — whole `C2 > 0` reduced loop: Mint50's
  split `localLimitBound_le_add_rho` + the capped Stein average gives the
  larger-majorant average with constant `C0a + C2·M`. Named external
  sub-theorems consumed: Mint50's spectral average field (via
  `AvgConversionStep`) and `PerColumnMomentRatioCapL3`. Every reduction
  is discharged; no `True`-trivial step.

## Build receipt

* Dependency olean built first via wrapper (only in-repo Mint file):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-58 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint55.olean FrontierB3bMint55.lean"`
  → `BUILD-END owner=mint-58 EXIT=0`, trio axioms (Mint55 olean was
  missing; Mint53 chain prebuilt).
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-58 -Command "cd lean; lake env lean -R . FrontierB3bMint58.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-58 EXIT=0`,
  0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 16 items (`rhoOutside_eq_l3_mul_uncond` …
  `mint58_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio) or axiom-free (`mint58_verdict`). No `sorryAx` anywhere.

## Verdict

REFUTED (with named L3 moment-ratio cap): `RhoAverageField_ineq` /
`Mint50.RhoAverageField` is false as stated — the 1-hot gate family
attains the per-column maximum `ρ = 1` on `n-1` singleton columns, so
`∑_{k=1} ρ ≥ n - 1` against a claimed `Cρ·√n`, by direct summation of
the L3 form (no Jensen, no convex-rpow). The sharp unconditional bound
is `∑ ρ ≤ choose(n,k)` (`sum_rho_le_choose`, per-column max `1`), and
the claimed shape holds (a) unconditionally in the trivial regime
`√n ≤ k` (mint_50, `ρ_J ≤ 1`), and (b) modulo the new named field
`PerColumnMomentRatioCapL3` (per-column moment-ratio decay in L3 form,
`L3_J·(σ_J²)^{-3/2} ≤ M·|I|/√n`), by direct sum alone
(`rhoAverageField_of_capL3`); the cap itself is refuted unrestricted
(`momentRatioCapL3_false`), so it is an extra hypothesis on the gate
family, not a discharged theorem. A support-size cap cannot replace
it (1-hot: outside support 1, yet `ρ = 1`). No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); full `C2 > 0` form modulo the Stein average (mint_50/mint_53, formerly `RhoAverageField_ineq`)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` — **REFUTED as stated (mint_55, re-refuted by direct L3 sum mint_58)**: uncapped Stein average is false (1-hot maximizing family, direct sum `∑_{k=1} ρ = ∑ L3-form ≥ n - 1` vs `Cρ√n`; ratio `(n-1)/√n → ∞`); sharp unconditional bound `∑ ρ ≤ choose(n,k)` (mint_58 `sum_rho_le_choose`); true in trivial regime `√n ≤ k` (mint_50); otherwise carried as the named field `PerColumnMomentRatioCapL3 M` (`L3_J·(σ_J²)^{-3/2} ≤ M·|I|/√n`, mint_58 `rhoAverageField_of_capL3` + `largerMajorantAvg_of_capL3` direct-sum discharge modulo it; cap itself refuted unrestricted; support-size cap alone insufficient — 1-hot has outside support 1)
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- Tier C `Tc0OpenHyp` — **REPLACED as the open object (mint_56)**: `tc0OpenHyp_trivial` shows it is inhabited (zero estimator); the open object is `DetAddOpen` (DET-ADD with ε(n) = 1/poly(n))

Pathmap addendum (this room): Tier B's Stein-average leaf
`RhoAverageField_ineq` types as **REFUTED / external-open under a
named cap**, not kernel-discharged: the uncapped average
`Σ_J L3_J/σ_J³ ≤ C·(k/√n)·#columns` fails for the explicit 1-hot
maximizing gate family (`L3_J·(σ_J²)^{-3/2} = ρ_J = 1` on `n - 1` of
the `n` singleton columns, direct L3 sum, no Jensen), so the `C2 > 0`
local-limit chain (mint_50 `largerMajorantAvg_of_fields` →
`localLimitRestriction_of_spectral_and_rhoField`; mint_58
`largerMajorantAvg_of_capL3`) is discharged modulo
`PerColumnMomentRatioCapL3` (direct sum, exact constant `M`) or in the
trivial regime `√n ≤ k` only. Sharp unconditional replacement:
`∑ ρ ≤ choose(n,k)`. No P=NP/P!=NP claim.
