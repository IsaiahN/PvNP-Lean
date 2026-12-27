# Loop frontierb3b_mint_61: SETTLEMENT / FRONTIER-LINK — the partial-exchangeability clock: the Tether exchange/conservation rules applied to the counting strata (Tier B→C boundary)

DECIDES: whether the Tier B counting strata (Mint45's poly-bond
class) split by the Tether exchange rules — energy conserved and
finite, gradient a spendable difference, toll the price per step —
into a spendable regime (exact conversion) and an unspendable
regime (toll overflow), with the exchange rule stated as an
implication and both regimes proved as theorems.
HOURS: one separate Lean file (`lean/FrontierB3bMint61.lean`,
namespace `FrontierB3bMint.Mint61`, importing only in-repo
`FrontierB3bMint45` — olean prebuilt; no cslib-frontier imports)
via the serialized slot (owner mint-61).
PRIOR CASE: mint_45 (`BondCert`/`PolyBond`/`CertSound`, exact push
recursion, `layerCost`, `PredMustRemain`-style scope gate via
`singletonCert_not_polyBond`), mint_50 (scale-invariance: the
σ/ρ majorant is exactly scale-invariant, the raw weight form is
refuted — cited as the per-column analogue of the toll's scale
behavior, not re-proved here), mint_55 (refutation template:
explicit counterfamily + direct sum).
ANALOGUE: Fig 13 (energy "conserved, finite, directionless
alone"; gradient "a difference that can be spent"; ordering
produces no adjacency); banked frame-relative conversion (no
global clock — each level prices its own descent by its own
local potential); watson_new_math_T S3 object 3 (the
partial-exchangeability clock, the one object with no governing
figure line — this mint formalizes it as `gradSignal`).
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import
(oleans take hours): none needed.

## Result: the exchange rule discharged as an implication; both strata regimes proved; the unspendable regime discharged exactly on the flat singleton stratum

### 1. Tier operators (Fig 13 vocabulary, formalized)

* `energy d = ∑ x, d x` — the conserved finite count (the count
  block CertSound factors through). `energy_push` (conservation:
  the pushforward preserves the total count exactly, `push_total`
  via `Finset.sum_fiberwise_of_maps_to`); `energy_uniform`
  (finiteness: uniform energy is exactly `2^n`).
* `gradSignal c` (χ) — the fiber-cardinality asymmetry of the
  bond: total pairwise `|fiberCard ct − fiberCard ct'|`. Nonzero
  iff the bond has a distinguished direction (two fibers of
  different sizes, a parity-class label); vanishing iff the bond
  is flat (traceless flat-spectrum: no distinguished direction).
  `gradSignal_eq_zero_iff` (flat iff all fibers equipotent)
  and `gradSignal_pos_of_exists` proved.
* `toll c := Mint45.layerCost c` — Mint45's layer cost restated
  as the per-step price; `toll_le_of_polyBond` (toll ≤ certSize
  ≤ (a+1)^K).
* Predicates: `EnergyConserved`, `GradientNonzero`,
  `FlatGradient`, `TollWithinBudget`, `ExactConversion`,
  `SpendableStratum` (PolyBond ∧ χ > 0),
  `UnspendableStratum` (χ = 0 ∧ ¬ PolyBond).

### 2. The exchange rule and the calculator

* `exchangeRule` — (PolyBond, CertSound, GradientNonzero,
  EnergyConserved, TollWithinBudget, budget ≤ (a+1)^K) →
  ExactConversion ∧ toll ≤ (a+1)^K. By application of Mint45's
  `push_eq_pushViaCounts`. (Conserved-energy and toll side
  conditions are discharged in the corollaries by
  `energyConserved_push` / `toll_le_of_polyBond`; the gradient
  side condition is what the stratum predicate supplies.)
* Regime (a), spendable → exact: `spendable_exact` (one phase)
  and `spendable_run_exact` (depth-3 acceptance exact,
  Mint45 `depth3_step_requires_polyBond` by application).
* Regime (a) is non-vacuous: `oneBlockCert` (the count-measurable
  one-block bond); `gradSignal_oneBlock_two` (χ > 0: the
  weight-0 fiber has 1 element, the weight-1 fiber has 2 —
  proved by exhibiting the fibers, not by `decide`);
  `oneBlockCert_polyBond` (certSize 9 ≤ 3²);
  `spendable_oneBlock`.
* Regime (b), flat → toll overflow (Mint55 template):
  `blockCounts_singleton` (singleton block counts are the input
  itself), `fiberCard_singleton` (every fiber one element —
  the flat spectrum in counting form), `gradSignal_singleton`
  (χ = 0), `CountVecs_singleton_card` (2^n count vectors),
  `toll_overflow_singleton` (toll = 2^n·(n+1) > (n+1)^3 for
  n ≥ 16, via Mint45 `cube_lt_two_pow`),
  `unspendable_singleton` (flat, no poly bond at K = 3, toll
  overflows). The union-bound error does not close at this
  level; the phase is NOT exact.

### 3. Named fields and capped reductions

* `RemainingField_FlatSpectrumNoPolyBond K` (NOT discharged —
  the dial_68 rank measurement as hypothesis): a flat-spectrum
  read map has no poly bond certificate.
  `unspendable_of_flatSpectrumField` — capped reduction to
  `UnspendableStratum` for every sound certificate. (The
  singleton stratum above discharges the field's content
  exactly for the flat stand-in bond.)
* `RemainingField_GradientPersistence` (NOT discharged — the
  lockstep transfer for χ): the gradient survives composition.
  `spendable_composite_of_persistence` — capped reduction.
* Mint45's `RemainingField_BondPreservation` reused as
  hypothesis: `spendable_composite_exact_of_bondPreservation`.
* `mint61_verdict` — the conjunction: exchange rule ∧ spendable
  regime inhabited ∧ flat singleton stratum unspendable with
  toll overflow.

Note on Mint45's `FiberUniform` (its χ-condition): it is the
*spendability gate* in Mint45's terminology (the order-statistic
property the top phase consumes); the present mint's χ
(`gradSignal`) is the *directional* asymmetry the Tether
exchange rule names ("exchangeability defect χ / parity-class
label that makes the potential spendable"). The two are
distinct signals: FiberUniform is consumed by Mint45's exactness
theorems; gradSignal decides the stratum. The exchange rule
needs both — CertSound (hence exactness) and gradSignal > 0
(hence spendable).

## Build receipt

* Dependency oleans (`FrontierB3bShadow`, `FrontierB3bMint45`)
  prebuilt — no dependency build needed.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-61 -Command "cd lean; lake env lean -R . FrontierB3bMint61.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-61 EXIT=0`,
  0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 18 items (`energy_push` …
  `mint61_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

The exchange rule is discharged as a per-level implication:
(conserved count fixed, gradient nonzero, toll ≤ budget) →
conversion exact, by application of Mint45's exactness
theorems; the spendable regime is inhabited (one-block bond,
χ > 0, poly); the flat regime is unspendable with toll overflow
exactly on the singleton bond (χ = 0, 2^n·(n+1) > (n+1)^3 for
n ≥ 16), and in general modulo the named
`RemainingField_FlatSpectrumNoPolyBond` (dial_68's rank
measurement as hypothesis). Gradient persistence through
composition is the second named field
(`RemainingField_GradientPersistence`). No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); C2 > 0 form modulo the cap-cores (mint_60)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` / `PerColumnMomentRatioCapL3` — **REFUTED uncapped (mint_55/58/60)**; discharged as named cap-cores `LargeColumnCapCore`, `CapCoreSignFlat` (mint_60)
- `RemainingField_BondPreservation` (Mint45) — cited as hypothesis (mint_61 `spendable_composite_exact_of_bondPreservation`)
- `RemainingField_FlatSpectrumNoPolyBond` (mint_61) — **NEW named field**: flat-spectrum read maps have no poly bond; singleton flat stratum discharged exactly (mint_61 `unspendable_singleton`); general form capped (`unspendable_of_flatSpectrumField`)
- `RemainingField_GradientPersistence` (mint_61) — **NEW named field**: gradient survives composition (lockstep transfer for χ); capped reduction `spendable_composite_of_persistence`
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- Tier C `Tc0OpenHyp` — **REPLACED as the open object (mint_56)**: the open object is `DetAddOpen`; mint_61's exchange rule prices the descent per level (frame-relative) but does not touch the DetAddOpen leaf

Pathmap addendum (this room): Tier B's counting-strata leaf now
splits by the exchange clock. Spendable strata (χ > 0, poly
bond) convert exactly per level and at depth 3 (Mint45 by
application); unspendable strata (flat gradient, no poly bond)
overflow the toll (singleton bond: χ = 0 exactly,
toll = 2^n·(n+1) > (n+1)^3 for n ≥ 16). The general
flat-spectrum case is carried by the named field
`RemainingField_FlatSpectrumNoPolyBond`, and composition by
`RemainingField_GradientPersistence`. No P=NP/P!=NP claim.
