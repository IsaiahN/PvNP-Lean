# Loop frontierb3b_mint_62: SETTLEMENT / FRONTIER-LINK — S8 rigorization of the partial-exchangeability clock: spendable-vs-unspendable theorems

DECIDES: whether the per-level local clock — the object S3-3 of
`papers/watson_new_math_T.md`, ungoverned by any figure line — can be
rigorized as the spendable/unspendable dichotomy: a named structural
condition under which the level's conversion is exact and the toll is
as stated, and the flat/traceless complement where the toll cannot be
paid from the conserved count.
HOURS: one separate Lean file (`lean/FrontierB3bMint62.lean`,
namespace `FrontierB3bMint.Mint62`, importing only in-repo
`FrontierB3bMint45`) via the serialized slot (owner mint-62).
PRIOR CASE: Fig 13 (energy "conserved, finite, directionless
alone"; gradient "a difference that can be spent"; "There is no
route"); mint_45 (`BondCert`/`PolyBond`/`CertSound`, exact push
recursion `push_eq_pushViaCounts`, cost bounds, `singletonCert_not_polyBond`);
mint_60 (tier operators: conserved finite count, gradient asymmetry,
toll per step — the last landed file: `FrontierB3bMint61.lean` is
absent from disk at mint-62 spawn — still in flight, searched;
this file builds only on Mint45/Mint60 substrate).
ANALOGUE: the clock is the Fig 13 gradient read as a checkable
predicate: a spendable potential is a directed difference (nonzero
variance of a count-preserving observable) seated inside a conserved
finite count (the bond) that prices its own descent.
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans
take hours): none needed; `MeasureIcon` (Mint61, in flight) and the
Mint44 Rademacher witness are cited below in the record only.

## Result: spendable discharged; unspendable discharged at the injective witness, isolated as a named field otherwise

### 1. SPENDABLE (positive): the tick point is a named condition

* `totalWeight` — the count-preserving observable of a cube point
  (Hamming weight), the per-level potential the clock reads.
* `GradientNonvanishing d` — two support points of `d` with different
  weight (finite nonzero variance of the count observable). This is
  the Fig 13 gradient point: a difference that can be spent.
* `SpendableLevel c d` — Mint45 `FiberUniform c d` (the χ-condition:
  the bond count statistic is exchangeability-preserving) ∧
  `GradientNonvanishing d`. **Named structural condition.**
* `spendable_gradient_exists` — spendable ⇒ the clock's tick point
  is reached (gradient exists). Point 1 of the brief.
* `spendable_exact` — under `SpendableLevel` the level's conversion
  is exact (`Mint45.push_eq_pushViaCounts`); the bond-grouped
  algorithm reproduces the exact pushforward.
* `spendable_toll` — the toll is as stated:
  `layerCost c ≤ certSize c` (Mint45 `layerCost_le_certSize`); the
  tick costs at most the certificate.
* `spendable_error_zero` + `spendable_err_tendsto_zero` — the S8
  `err → 0` guard, discharged for the exact algorithm: total error
  is 0 identically, so `Filter.Tendsto err atTop (nhds 0)`.
  The guard is computed, not hypothesized.
* `flatGradient_unspendable` / `flatGradient_not_spendable` — the
  flat point (`FlatGradient`: weight constant on the support —
  energy conserved, finite, directionless alone) is never spendable,
  for any bond. The clock ticks exactly where the gradient exists;
  it is flat exactly where it does not. Point 2 of the brief.

### 2. UNSPENABLE (negative): toll overflow

* `blockCounts_singleton_apply` / `blockCounts_singleton_inj` /
  `CountVecs_card_singleton` — for the singleton certificate the
  count vector is the input itself; the conserved-count union is the
  whole cube: `#CountVecs (singletonCert n) = 2^n`.
* `toll_overflow_singleton` — for `n ≥ 16`,
  `(n+1)^3 < layerCost (singletonCert n) = 2^n·(n+1)` (Mint45
  `cube_lt_two_pow`, `singletonCert_not_polyBond`). The only
  certificate sound for every read map is exponential, so at K = 3
  the toll cannot be paid from the conserved count: the union-bound
  error does not close at the level.
* `toll_overflow_of_injective` — any sound certificate for an
  injective-on-the-cube read map (traceless witness: banked
  orthogonal structure, no additive summary survives) has
  `certSize ≥ 2^n`, hence is not polynomial at K = 3.
* `unspendableTollOverflow_id` — the identity map (zero structure)
  admits no poly sound certificate for `n ≥ 16`: the dischargable
  core of `UnspendableTollOverflow`.
* **`UnspendableTollOverflow` — NAMED FIELD, NOT discharged.** The
  general claim: every traceless layer (flat spectrum, banked
  orthogonal structure, min bond 2^{Θ(n)} per dial_68) has NO
  poly-size sound certificate, so its clock is unspendable at every
  K. It exceeds this loop: the general claim needs the banked rank
  measurement (ORTH layer-1 rank 2^{n/2}, Python exact computation)
  and Mint61's `MeasureIcon`, neither on disk as Lean oleans.
  The nonexistence witness available in-repo is the Rademacher
  identity: Mint44 `BerryEsseenSmallBallHypothesis` (from cslib
  `rademacher_abs_sub_lt_le_gaussianErf`) — cited here in the
  record only, not imported (cslib oleans: hours), and Mint61's
  `MeasureIcon` once landed. `UnspendableTollOverflow_of_injective`
  discharges the named field's injective case.

### 3. The S8 record section

* **Conditional construction theorem:** `spendable_exact` +
  `spendable_toll` + `spendable_error_zero` give, conditionally on
  `SpendableLevel` (χ-condition + nonvanishing gradient), an
  exact-count instance with cost ≤ `certSize` and error 0 — the
  estimator/err/runtime/accurate conjunction of S8, with the
  transfer left as a hypothesis composition (Mint45
  `RemainingField_BondPreservation` remains the named field for
  composites).
* **err → 0 guard:** `spendable_err_tendsto_zero` discharges
  `Filter.Tendsto err atTop (nhds 0)` for the exact algorithm
  (err ≡ 0). The wheel's guard term, computed.
* **Local clock field:** `LocalClockField n` (per-level potential =
  total weight, spendable at every level of the run, error → 0) —
  DISCHARGED for the exact traced run (`localClockField_of_exact`).
  S8's named gap for Isaiah, filled for the poly-bond class:
  the clock's field is exactly the gradient axis — it exists on
  `SpendableLevel`, is flat (unspendable) on `FlatGradient`.
* **Exit criterion:** `S8ExitCriterion (pat4Split : Bool)
  (errFloor : ℚ) : Prop := pat4Split = true ∨ (1/50 : ℚ) ≤ errFloor`
  — **named, decidable** (`instDecidableS8ExitCriterion`) on the
  measured inputs: the dial_69 falsifier numbers (pat4-split at
  m = 8 or 16, core scope; error floor ≥ 0.02 = 1/50) retire the
  shape as a priced non-solution. `s8Exit_unfolded` and the
  complete lattice `s8Exit_not_fires` (¬exit ↔ no split ∧ floor <
  1/50) are proved.

## Build receipt

* Dependency olean built first via wrapper (only in-repo Mint file,
  Mint45 olean was missing; Mint45 imports only `FrontierB3bShadow`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-62 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint45.olean FrontierB3bMint45.lean"`
  → `BUILD-END owner=mint-62 EXIT=0` (warnings: pre-existing Mint45
  deprecations only), trio axioms.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-62 -Command "cd lean; lake env lean -R . FrontierB3bMint62.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-62 EXIT=0`,
  0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 18 items (`spendable_gradient_exists` …
  `mint62_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio) or axiom-free (`mint62_verdict`). No `sorryAx` anywhere.

## Verdict

CONDITIONAL CONSTRUCTION DISCHARGED, with the clock rigorized:
`SpendableLevel` (Mint45 `FiberUniform` ∧ `GradientNonvanishing`)
is the tick point — under it conversion is exact, toll ≤ certSize,
error ≡ 0 (err → 0 guard discharged). The flat point
(`FlatGradient`, weight constant on the support — Fig 13's
directionless-alone) is unspendable for every bond. The
unspendable side is discharged at the injective witness
(`toll_overflow_singleton`, `toll_overflow_of_injective`,
`unspendableTollOverflow_id`) and isolated as the named field
`UnspendableTollOverflow` in general (needs dial_68 rank data +
Mint61 `MeasureIcon`). The S8 exit is the named decidable
criterion `S8ExitCriterion` (pat4-split ∨ floor ≥ 1/50).
`LocalClockField` is discharged for the exact traced run. No
P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); full `C2 > 0` form modulo the Stein average, now modulo the cap-cores below (mint_50/mint_53/mint_58/mint_60)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` — **REFUTED as stated (mint_55, re-refuted by direct L3 sum mint_58)**: uncapped Stein average is false (1-hot maximizing family, direct sum `∑_{k=1} ρ = ∑ L3-form ≥ n - 1` vs `Cρ√n`; ratio `(n-1)/√n → ∞`); sharp unconditional bound `∑ ρ ≤ choose(n,k)` (mint_58 `sum_rho_le_choose`); discharged as named cap-cores (mint_60): `LargeColumnCapCore` (all gates, `√n ≤ |I|`, `M = 1`, from `ρ ≤ 1`) and `CapCoreSignFlat` (flat ±1 gates, `M = 2`, `1 ≤ |I| < n`, from exact `ρ = 1/√(n-|I|)`), each with a direct-sum average (`rhoAverage_of_largeColumnCapCore`, `rhoAverage_of_signGate`); `PerColumnMomentRatioCapL3 M` itself **REFUTED on the unrestricted, bounded-weight/operator-norm, Mint31 corrected-pointwise and Mint56 DET-ADD families (mint_60)**: the 1-hot gate (`‖w‖∞ = ‖w‖₂ = 1`, `BoundedWeight 1`) attains `ρ = 1`, exact maximal normalized ratio `√n`, unbounded; no uniform `M`; support-size cap alone insufficient (1-hot outside support 1, `ρ = 1`)
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38); now also the record-cited Rademacher nonexistence witness for `UnspendableTollOverflow` (mint_62)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- `RemainingField_BondPreservation` (Mint45) — cited; the named transfer field for S8 conditional construction (mint_62)
- `UnspendableTollOverflow` (Mint62) — **new named field (mint_62)**: dischargable injective core (`toll_overflow_singleton`, `toll_overflow_of_injective`, `unspendableTollOverflow_id`); general traceless case open, needs dial_68 rank data + Mint61 `MeasureIcon`
- Tier C `Tc0OpenHyp` — **REPLACED as the open object (mint_56)**: `tc0OpenHyp_trivial` shows it is inhabited (zero estimator); the open object is `DetAddOpen` (DET-ADD with ε(n) = 1/poly(n)); its S8 local-clock form discharged for the exact traced run (mint_62 `LocalClockField`)

Pathmap addendum (this room): Tier C's local-clock slot (S3-3 of
`watson_new_math_T.md`) types as **CONDITIONAL CONSTRUCTION
DISCHARGED, with spendable/unspendable rigorized**: the clock ticks
exactly on `SpendableLevel` (`FiberUniform` + `GradientNonvanishing`
— Mint62, Mint45 exactness, error ≡ 0, toll ≤ certSize) and is flat
exactly on `FlatGradient`; the traceless complement overflows the
toll at the singleton witness (`2^n` count cells, `n ≥ 16`) and is
isolated as `UnspendableTollOverflow` under the Rademacher witness
(Mint44 `BerryEsseenSmallBallHypothesis`) in the record. The S8
exit retires the shape under the named decidable criterion
`S8ExitCriterion` (pat4-split ∨ error floor ≥ 1/50). No
P=NP/P!=NP claim.
