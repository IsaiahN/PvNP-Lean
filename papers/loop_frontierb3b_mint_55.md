# Loop frontierb3b_mint_55: SETTLEMENT / FRONTIER-LINK — `RhoAverageField_ineq` by DIRECT SUM over the column family (no Jensen): REFUTED by the 1-hot counterfamily; corrected hypothesis is a named per-column moment-ratio cap

DECIDES: whether Mint50's `RhoAverageField` (Mint53's
`RhoAverageField_ineq`) — the `C2 > 0` Stein-ratio average
`Σ_{|I|=k} ρ_J ≤ Cρ·(k/√n)·choose(n,k)`, `ρ_J = L3_J/σ_J³` — can be
proved by direct summation over the finite column family, avoiding
convexity entirely.
HOURS: one separate Lean file (`lean/FrontierB3bMint55.lean`, namespace
`FrontierB3bMint.Mint55`, importing only in-repo `FrontierB3bMint53` —
hence Mint50/44/37/35; no cslib-frontier imports) via the serialized
slot (owner mint-55).
PRIOR CASE: mint_50 (`RhoAverageField` named; Stein split
`localLimitBound_le_add_rho`; `spectralBound_eq_localLimitBound_zero`;
`avgConversionStep_iff_spectralAvg`; `sum_powersetCard_eq_sum_subtype`;
trivial regime `√n ≤ k` discharged from `ρ_J ≤ 1`), mint_53
(`rhoOutside_eq_l3_mul`: `ρ_J = L3_J·(σ_J²)^{-3/2}`; Jensen direction
wrong, reverse refuted; chain discharged modulo `RhoAverageField_ineq`).
ANALOGUE: `Σ_J L3_J/σ_J³` over the `choose(n,k)` columns — the average
is `∑ L3/σ³ / #columns`, so the task is a bound on the direct sum of
per-column moment ratios.
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans
take hours): none needed; the verdict is a refutation plus a
conditional direct-sum discharge.

## Result: REFUTED (uncapped field is false) / PARTIAL with named moment-ratio cap

### 1. The bound needed, as a direct sum

With Mint53's discharged identity, the `k`-average of `ρ` is
`(∑_J L3_J/σ_J³) / #columns` — so `RhoAverageField` needs
`∑_J L3_J/σ_J³ ≤ Cρ·(k/√n)·#columns`, a bound on a finite direct sum.
No Jensen, no convex-rpow, no averaging inequality is used anywhere
in this file.

### 2. Explicit counterfamily (1-hot gate) — the uncapped field is false

For `n ≥ 2`, the 1-hot gate (`oneHotGate`: `w_0 = 1`, `w_j = 0` else):

* `rhoOutside_singleton_oneHot` — for every singleton column
  `I = {j}`, `j ≠ 0`: the outside sums are both `1` (single
  contributing index `0`), so `σ_J = √1 = 1`, `L3_J = 1`,
  `ρ_J = L3_J/σ_J³ = 1` (same value as Mint53's
  `L3_J·(σ_J²)^{-3/2}` form).
* `sum_rho_oneHot_ge` — DIRECT SUM lower bound:
  `∑_{|I|=1} ρ_J ≥ n - 1`, by `Finset.sum_le_sum_of_subset_of_nonneg`
  over the image of the `n - 1` singletons `{j}`, `j ≠ 0`
  (each contributes `1`; all other summands nonnegative by
  `Mint37.rhoOutside_nonneg`).
* `rhoAverageField_false` — `¬ Mint50.RhoAverageField`: given any
  candidate `Cρ`, choose `n` with `√n > Cρ + 2` (via
  `exists_nat_gt ((Cρ+2)²)`) and apply the bound at `k = 1`:
  the claimed `Cρ·(1/√n)·n = Cρ·√n` is exceeded by the direct-sum
  lower bound `n - 1` (since `n - 1 - Cρ√n > 0` when `√n > Cρ + 2`).
  So no constant `Cρ` works for all `n`: the Stein average does
  **not** decay like `k/√n` in the `k < √n` regime. The only regime
  where the bound holds as stated is the trivial regime `√n ≤ k`
  (Mint50 `rhoAverage_trivial_regime`, from `ρ_J ≤ 1`).
* `rhoAverageField_ineq_false` — the Mint53 corrected field name is
  the same statement, likewise refuted.

### 3. Corrected hypothesis (named field) + conditional direct-sum discharge

* `PerColumnMomentRatioCap M` — the corrected named field: every
  column satisfies `ρ_J ≤ M·(|I|/√n)` (a per-column
  Berry–Esseen/moment-ratio decay cap). It is a genuine assumption
  on the gate family, not a theorem.
* `rhoAverageField_of_cap` — DISCHARGED modulo the cap, by direct
  sum only: `∑_{|I|=k} ρ_J ≤ M·(k/√n)·choose(n,k)` via
  `Finset.sum_le_card_nsmul` (the average is at most `#columns`
  times the per-column cap, same constant `M`). No Jensen, no
  convexity.
* `momentRatioCap_false` — the cap is false unrestricted: for every
  `M ≥ 0`, the 1-hot family at `√n > M + 1` has a column with
  `ρ_J = 1 > M·(1/√n)`. So the cap cannot be proved for all gate
  families; it must be carried as a hypothesis.

## Build receipt

* Dependency olean built first via wrapper (only in-repo Mint file):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-55 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint53.olean FrontierB3bMint53.lean"`
  → `BUILD-END owner=mint-55 EXIT=0`, trio axioms (Mint53 olean was
  missing; Mint50 chain prebuilt).
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-55 -Command "cd lean; lake env lean -R . FrontierB3bMint55.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-55 EXIT=0`,
  0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 8 items (`oneHotGate` …
  `mint55_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio) or axiom-free (`oneHotGate`, `mint55_verdict`). No
  `sorryAx` anywhere.

## Verdict

REFUTED (with named moment-ratio cap): `RhoAverageField_ineq` /
`Mint50.RhoAverageField` is false as stated — the 1-hot gate family
gives `∑_{k=1} ρ_J ≥ n - 1` against a claimed `Cρ·√n`, by direct
summation with exact constants (no Jensen, no convex-rpow). The
average bound holds (a) unconditionally in the trivial regime
`√n ≤ k` (mint_50, `ρ_J ≤ 1`), and (b) modulo the new named field
`PerColumnMomentRatioCap` (per-column moment-ratio decay
`ρ_J ≤ M·|I|/√n`), by direct sum alone (`rhoAverageField_of_cap`);
the cap itself is refuted unrestricted (`momentRatioCap_false`), so
it is an extra hypothesis on the gate family, not a discharged
theorem. No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); full `C2 > 0` form modulo the Stein average (mint_50/mint_53, formerly `RhoAverageField_ineq`)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` — **REFUTED as stated (mint_55)**: uncapped Stein average is false (1-hot counterfamily, direct sum `∑_{k=1} ρ ≥ n - 1` vs `Cρ√n`); true in trivial regime `√n ≤ k` (mint_50); otherwise carried as the new named field `PerColumnMomentRatioCap M` (`ρ_J ≤ M·|I|/√n`, mint_55 `rhoAverageField_of_cap` direct-sum discharge modulo it; cap itself refuted unrestricted, `momentRatioCap_false`)
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B's Stein-average leaf
`RhoAverageField_ineq` types as **REFUTED / external-open under a
named cap**, not kernel-discharged: the uncapped average
`Σ_J L3_J/σ_J³ ≤ C·(k/√n)·#columns` fails for the explicit 1-hot
gate family (`ρ_J = 1` on `n - 1` of the `n` singleton columns), so
the `C2 > 0` local-limit chain (mint_50 `largerMajorantAvg_of_fields`
→ `localLimitRestriction_of_spectral_and_rhoField`) is discharged
modulo `PerColumnMomentRatioCap` (direct sum, exact constant `M`)
or in the trivial regime `√n ≤ k` only. No P=NP/P!=NP claim.
