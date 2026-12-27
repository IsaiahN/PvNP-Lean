# Loop frontierb3b_mint_60: SETTLEMENT / FRONTIER-LINK — discharging `PerColumnMomentRatioCapL3 M`: PARTIAL with named cap-core (`LargeColumnCapCore`, `CapCoreSignFlat` discharged; cap REFUTED on the unrestricted, bounded-weight, Mint31 and DET-ADD families, exact maximal ratio `√n`)

DECIDES: whether Mint58's corrected named field
`PerColumnMomentRatioCapL3 M` — every column satisfies
`L3_J·(σ_J²)^{-3/2} ≤ M·(|I|/√n)` — can be discharged for the actual gate
families in the Mint50/58 derivations (operator-norm thresholds, the
Mint31 corrected-pointwise family, Mint56's DET-ADD domain), or whether a
smaller provable core is the honest residue.
HOURS: one separate Lean file (`lean/FrontierB3bMint60.lean`, namespace
`FrontierB3bMint.Mint60`, importing only in-repo `FrontierB3bMint58` —
hence Mint55/53/50/44/37/35; no cslib-frontier imports) via the serialized
slot (owner mint-60).
PRIOR CASE: mint_50 (`RhoAverageField` named; `ρ_J ≤ 1`;
trivial regime `√n ≤ k`), mint_53 (`ρ_J = L3_J·(σ_J²)^{-3/2}`), mint_55
(uncapped field refuted by 1-hot; `PerColumnMomentRatioCap`; cap itself
refuted unrestricted), mint_58 (direct L3 sum, sharp `∑ ρ ≤ choose(n,k)`,
`PerColumnMomentRatioCapL3` iff Mint55 cap, cap refuted unrestricted,
support-size cap insufficient).
ANALOGUE: per column, `ρ_J = ‖w_J‖₃³/‖w_J‖₂³` over the outside weight
vector. `ρ ≤ 1` with equality iff the outside vector is 1-hot; the cap
asks for an extra `|I|/√n` decay that no weight restriction below
excludes.
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans
take hours): none needed; the verdict is a partial discharge plus
refutations on the remaining families.

FAMILY READING (stated once, used throughout): no gate family named
"operator-norm" exists in the Lean files (searched). We read
operator-norm thresholds as the two standard readings on the weight
vector `w`: ℓ∞ (`BoundedWeight W0`, MintA: `∀ j, natAbs (w j) ≤ W0`) and
ℓ₂ (`‖w‖₂`). The Mint31 corrected-pointwise family
(`CorrectedPointwise ε W0` / `ChargedPointwise ε K`) bounds only the
*output* weights of `XorThrThr2` (`BoundedOutWeightCircuit`); nothing in
it restricts the hidden `ThrGate.w`. Mint56's DET-ADD domain
(`DET_ADD_COUNT`, traced layers `TracedLayer`) likewise imposes no
restriction on the `ThrGate` weights of its layers. The Mint50/58
derivations quantify over all `ThrGate n` (all integer weight vectors).
On every one of these readings the cap is refuted below, by the same gate.

## Result: PARTIAL with named cap-core

### 1. Provable Core 1 — large columns, all gates, `M = 1` (discharged)

* `LargeColumnCapCore` — named field: for every gate and every column
  with `0 < n` and `√n ≤ |I|`, `l3form ≤ 1·(|I|/√n)`.
* `largeColumnCapCore_of_le_one` — DISCHARGED for ALL `ThrGate`s, from
  `Mint50.rhoOutside_le_one` (`ρ ≤ 1`) via Mint58's identity
  (`l3form = ρ`): `ρ ≤ 1 ≤ |I|/√n`. This is the Mint50 trivial regime in
  per-column form — the only per-column cap that holds unconditionally.
* `rhoAverage_of_largeColumnCapCore` — DISCHARGED average in the regime
  `√n ≤ k` with constant exactly 1, by `Finset.sum_le_card_nsmul`
  (direct sum, no Jensen): `∑ ρ ≤ 1·(k/√n)·choose(n,k)`.

### 2. Provable Core 2 — flat (±1) gates, `M = 2` (discharged, new)

* `SignGate g` — the equal-magnitude subfamily: `∀ j, |(g.w j : ℝ)| = 1`
  (majority-type thresholds; the only weight restriction we found that
  actually controls the moment ratio).
* `signGate_sums` — outside sums are counts: `L3_J = #(univ \ I)` and
  `∑_{j∉I} w_j² = #(univ \ I)`, since every term is 1.
* `signGate_rho` — EXACT ratio: for nonempty outside (`m > 0`),
  `ρ_J = 1/√m` exactly (`σ = √m`, `L3 = m`, `ρ = m/(√m)³ = 1/√m`).
* `four_mul_sq_le` — arithmetic key: for `1 ≤ k ≤ n-1`,
  `n ≤ 4k²(n-k)`, via `(k-1)(n-k-1) ≥ 0` giving `k(n-k) ≥ n-1`, hence
  `k²(n-k) ≥ n-1` and `4(n-1) ≥ n` for `n ≥ 2`.
* `CapCoreSignFlat` — named cap-core: every sign gate satisfies
  `l3form ≤ 2·(|I|/√n)` on every column with `1 ≤ |I| < n`.
* `capCoreSignFlat_of_signGate` — DISCHARGED for the whole subfamily:
  `ρ = 1/√(n-k)` exactly, and `1/√(n-k) ≤ 2k/√n` is, after clearing the
  positive square roots, exactly `n ≤ 4k²(n-k)`. **Small columns are
  included** — this is a genuine discharge beyond Core 1, which needs
  `k ≥ √n`. `CapCoreSignFlat` is therefore a proved theorem about the
  flat subfamily, not an external assumption.
* `rhoAverage_of_signGate` — DISCHARGED average for sign gates with
  constant exactly 2 in the whole nontrivial range `1 ≤ k ≤ n-1`, by
  direct sum (`sum_le_card_nsmul`). No Jensen.

### 3. Exact maximal ratio (sharpness)

* `maximalRatio_oneHot` — the 1-hot family attains the per-column
  maximum `ρ = 1` (Mint58 `l3form_singleton_oneHot`), so the normalized
  per-column ratio `ρ/(|I|/√n)` at a singleton column is exactly `√n`,
  unbounded in `n`. Consequences: (a) no constant `M` works on the
  unrestricted family; (b) `ρ ≤ 1` is the best possible per-column bound
  of this shape; (c) any valid cap on a family must exclude spiky
  outside vectors — support size alone cannot do it (outside support 1,
  `ρ = 1`).

### 4. Refutation on the remaining actual families

* `capL3_false_unrestricted` — REFUTED on the Mint50/58 quantification
  domain (all `ThrGate n`): `¬ PerColumnMomentRatioCapL3 M` for every
  `M ≥ 0` (Mint58 `momentRatioCapL3_false`, re-quoted). The derivations
  quantify over all integer weight vectors, so the cap cannot be
  discharged for the family as stated.
* `oneHot_boundedWeight` — the 1-hot gate satisfies `BoundedWeight 1`
  (every `natAbs (w j) ≤ 1`; also `‖w‖₂ = 1`). Bounded operator norm
  (ℓ∞ or ℓ₂) does NOT discharge the cap: the counterexample lives
  inside the family.
* `capL3_false_boundedWeight` — REFUTED on the bounded-weight family
  with the exact maximal ratio: given any `M ≥ 0`, at `√n > M+1` a
  `BoundedWeight 1` gate has a column with L3-form `= 1` while the cap
  demands `M/√n < 1`. No uniform `M` works.
* Mint31 corrected-pointwise family: `CorrectedPointwise`/`ChargedPointwise`
  bound `outW` of the `XorThrThr2` sides, never `hidden.w`/`ThrGate.w`.
  The 1-hot `ThrGate` is admissible as a hidden gate of such a circuit
  (nothing in Mint31 forbids it), so the refutation above applies to
  this family verbatim; there is nothing to discharge here.
* Mint56 DET-ADD domain: `DET_ADD_COUNT` / `TracedLayer` impose no
  weight restriction on layer gates; the 1-hot `ThrGate` is an admissible
  layer gate, so the same refutation applies. (The poly-bond DET-ADD
  instance `polyBond_det_add_instance` is an exact-count statement, not
  a moment-ratio bound, and does not touch this field.)

## Build receipt

* Dependency olean built first via wrapper (only in-repo Mint file):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-60 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint58.olean FrontierB3bMint58.lean"`
  → `BUILD-END owner=mint-60 EXIT=0`, trio axioms (Mint58 olean was
  missing; Mint55 chain prebuilt).
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-60 -Command "cd lean; lake env lean -R . FrontierB3bMint60.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-60 EXIT=0`,
  0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 12 items (`largeColumnCapCore_of_le_one` …
  `mint60_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio) or axiom-free (`mint60_verdict`). No `sorryAx` anywhere.

## Verdict

PARTIAL with named cap-core: `PerColumnMomentRatioCapL3 M` is NOT
discharged for the families as stated — it is refuted on the
unrestricted `ThrGate` family (Mint50/58 domain), on the bounded-weight
/ operator-norm family (1-hot has `‖w‖∞ = ‖w‖₂ = 1` yet `ρ = 1`), and
hence on the Mint31 corrected-pointwise and Mint56 DET-ADD domains,
whose hypotheses never restrict `ThrGate.w`. The exact maximal ratio
is `√n` (per-column `ρ = 1` attained; normalized ratio `ρ/(|I|/√n) =
√n` at singleton columns, unbounded). The provable residue is two named,
discharged cores: `LargeColumnCapCore` (all gates, large columns,
`M = 1`, from `ρ ≤ 1`) and `CapCoreSignFlat` (flat ±1 gates, `M = 2`,
all columns `1 ≤ |I| < n`, from the exact `ρ = 1/√(n-|I|)`), each with
its matching direct-sum average (`rhoAverage_of_largeColumnCapCore`,
`rhoAverage_of_signGate`). No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); full `C2 > 0` form modulo the Stein average, now modulo the cap-cores below (mint_50/mint_53/mint_58/mint_60)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` — **REFUTED as stated (mint_55, re-refuted by direct L3 sum mint_58)**: uncapped Stein average is false (1-hot maximizing family, direct sum `∑_{k=1} ρ = ∑ L3-form ≥ n - 1` vs `Cρ√n`; ratio `(n-1)/√n → ∞`); sharp unconditional bound `∑ ρ ≤ choose(n,k)` (mint_58 `sum_rho_le_choose`); discharged as named cap-cores (mint_60): `LargeColumnCapCore` (all gates, `√n ≤ |I|`, `M = 1`, from `ρ ≤ 1`) and `CapCoreSignFlat` (flat ±1 gates, `M = 2`, `1 ≤ |I| < n`, from exact `ρ = 1/√(n-|I|)`), each with a direct-sum average (`rhoAverage_of_largeColumnCapCore`, `rhoAverage_of_signGate`); `PerColumnMomentRatioCapL3 M` itself **REFUTED on the unrestricted, bounded-weight/operator-norm, Mint31 corrected-pointwise and Mint56 DET-ADD families (mint_60)**: the 1-hot gate (`‖w‖∞ = ‖w‖₂ = 1`, `BoundedWeight 1`) attains `ρ = 1`, exact maximal normalized ratio `√n`, unbounded; no uniform `M`; support-size cap alone insufficient (1-hot outside support 1, `ρ = 1`)
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- Tier C `Tc0OpenHyp` — **REPLACED as the open object (mint_56)**: `tc0OpenHyp_trivial` shows it is inhabited (zero estimator); the open object is `DetAddOpen` (DET-ADD with ε(n) = 1/poly(n))

Pathmap addendum (this room): Tier B's Stein-average leaf
`RhoAverageField_ineq` / `PerColumnMomentRatioCapL3` types as
**PARTIAL with named cap-core**: the cap is refuted on every actual
family in the Mint50/58 derivations (unrestricted `ThrGate`, and
bounded-weight/operator-norm via the 1-hot gate with `‖w‖∞ = ‖w‖₂ = 1`,
maximal normalized ratio exactly `√n`), and on the Mint31/Mint56
domains whose hypotheses never restrict `ThrGate.w`; it is discharged
exactly on `LargeColumnCapCore` (all gates, `√n ≤ |I|`) and
`CapCoreSignFlat` (flat ±1 gates, `M = 2`, `ρ = 1/√(n-|I|)` exactly).
The `C2 > 0` local-limit chain (mint_58 `largerMajorantAvg_of_capL3`)
therefore closes unconditionally only on those two cores (or in the
trivial regime, subsumed by Core 1); outside them it remains carried as
an external named field. No P=NP/P!=NP claim.
