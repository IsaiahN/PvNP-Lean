# Loop frontierb3b_mint_56: SETTLEMENT / FRONTIER-LINK — `Tc0OpenHyp` reformulated as the derandomization trichotomy (EXACT cited / RANDOMIZED Monte Carlo discharged modulo cited Hoeffding / DET-ADD open with ε(n) = 1/poly(n))

DECIDES: whether the Tier C blocker `Tc0OpenHyp` (Mint29,
`∃ estimate err, Tendsto err atTop (nhds 0) ∧ ∀ n, |estimate n - err n| ≤ err n`)
is a well-posed dichotomy, and — if not — what the honest decomposition of
depth-3 counting into three arms is, as kernel-checked Lean.
HOURS: one separate Lean file (`lean/FrontierB3bMint56.lean`, namespace
`FrontierB3bMint.Mint56`, importing only in-repo `FrontierB3bMint45` and
`FrontierB3bMint29` — no cslib-frontier imports) via the serialized slot
(owner mint-56).
PRIOR CASE: mint_29 (`Tc0OpenHyp` carried blocker, `synthesis_conditional_depth2_frontier`
covers depth 2 only), mint_45 (`capp_approx_depth3_of_polyBond`,
`singletonCert_not_polyBond`, poly-bond traced class), banked
`banked_why_depth3_hard.md` (depth-3 hardness statement),
`banked_depth3_split.md` (traced vs traceless split).
ANALOGUE: depth-3 counting question split into (a) exact counting — #P-hard,
settled; (b) randomized additive estimation — trivial by Monte Carlo; (c)
deterministic additive approximate counting at 1/poly(n) — derandomizing the
Monte Carlo estimator, equivalently a hitting-set/PRG for the class —
genuinely open.
LIMIT: no P=NP claim, no P!=NP claim. The EXACT arm, the Hoeffding tail,
the Williams-transfer embedding, and the hitting-set/PRG equivalence are
named cited fields — stated as Props, never inhabited. The DET-ADD arm
(`DetAddOpen`) is named, never inhabited.

## Result: TRICHOTOMY INSTANTIATED (trichotomy theorem shape kernel-checked, all named fields explicit)

### 0. The critique, kernel-checked: `Tc0OpenHyp` is trivial

* `tc0OpenHyp_trivial` — `Mint29.Tc0OpenHyp` is inhabited by the zero
  estimator with the zero error function (`estimate = 0`, `err = 0`:
  `Tendsto 0 atTop (nhds 0)` and `|0 - 0| ≤ 0`). As written it is not a
  dichotomy and cannot serve as the open object.
* `det_add_admOne_nontrivial` — the replacement object genuinely counts:
  for the always-accept count (normalized value 1) at `K ≥ 1`, any
  DET-ADD counter satisfies `est 1 ≥ 1 - ε(1) ≥ 1/2`, i.e. no zero
  estimator works (contrast `Tc0OpenHyp`).
* `tc0OpenHyp_replaced_by_det_add` — `Tc0OpenHyp` is replaced as the open
  object by the DET-ADD arm `DetAddOpen`; the other two arms are kept
  explicit (below).

### 1. The three arms, as ordinary named terms

* `epsPoly K n = 1/(n+1)^K` — the explicit rate ε(n) = 1/poly(n).
* `DET_ADD_COUNT adm K` — ∃ deterministic estimator + cost `≤ c·(n+1)^K`
  with `|est n - adm n| ≤ epsPoly K n` (constant factor `c` explicit so
  Mint45's `3·(n+1)^K` fits).
* `DetAddOpen adm K` — THE open object (named, NOT inhabited): the
  `Tc0OpenHyp` replacement.
* `RAND_ADD_COUNT ε` — poly sample count + single-sample unbiasedness +
  variance bound + cited Hoeffding tail (`HoeffdingBoundedIndependent`,
  bounded-independent form: bad-set cardinality `≤ 2·exp(-2mε²)·2^(mn)`).

### 2. EXACT arm: cited named fields (never inhabited here)

* `CnfCountingReductionChain` — the CNF-counting reduction chain
  (CNF → depth-3 threshold circuits with equal-weight majority padding,
  padding embedding invertible): reduction exhibited as a named field.
* `ExactCountingIsHardField adm` — settled #P-hardness of exact counting
  for the full depth-3 class, as a named cited theorem field.
* Carried as hypotheses by `trichotomy_consume_fields`; the reduction and
  hardness themselves are cited external mathematics, not discharged.

### 3. RANDOMIZED arm: the Monte Carlo instance (discharged modulo cited Hoeffding)

* `mc_unbiased` — single-sample indicator mean = acceptance probability
  (`accProb`), by `bruteAccept` definition (finite sums, no measure theory).
* `mc_variance_le` — mean squared deviation = p(1-p) ≤ 1/4, via
  `(ind-p)² = (1-p)²·ind + p²·(1-ind)` for `ind ∈ {0,1}` and finite sums.
* `mc_poly_memory` — m(n) = 1 sample, ≤ (n+1)^1 (poly memory: one n-bit
  cube point stored — the 2^n state count is NOT the memory).
* `rand_add_count_of_hoeffding` — DISCHARGED modulo the named cited
  `HoeffdingBoundedIndependent`: Monte Carlo + Hoeffding gives the RAND arm.

### 4. DET-ADD arm: open + Mint45 slotting

* `DetAddOpen` — open, not inhabited. `DetAddEquivHittingSet` (DET-ADD ↔
  hitting-set/PRG for the class) and `WilliamsTransfer` (DET-ADD ⇒ fast
  CircuitSAT ⇒ Williams) are named cited fields consumed as hypotheses
  (`det_add_iff_hittingSet_of_field`, `det_add_of_williamsTransfer`).
* `polyBond_det_add_instance` — traced/poly-bond families are DET-ADD
  instances already discharged: Mint45's exact run gives error exactly 0
  (≤ ε(n)) at cost `≤ 3·(n+1)^K`; no new room needed inside the poly-bond
  class.
* `open_arm_persists_outside_polyBond` — the open arm applies only outside
  the poly-bond class: `singletonCert_not_polyBond` (n ≥ 16) gates the
  traceless/wiring case; Mint45's instance does not cover it.

### 5. Trichotomy theorem

`trichotomy_consume_fields`: exact impossibility (cited) + randomized
trivial (discharged modulo cited Hoeffding) + DET-ADD open arm are
consumed into the single `Trichotomy` shape. The open field list below is
the trichotomy, written out.

## Build receipt

* Dependency olean built first via wrapper (only in-repo Mint file):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-56 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint45.olean FrontierB3bMint45.lean"`
  → `BUILD-END owner=mint-56 EXIT=0` (Mint45 olean was missing; only
  deprecation warnings from Mint45 itself).
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-56 -Command "cd lean; lake env lean -R . FrontierB3bMint56.lean"`
  (run from `PvNP-Lean/`) → `BUILD-END owner=mint-56 EXIT=0`,
  0 errors, 2 unused-variable warnings, 0 `sorryAx`.
* `#print axioms` for all 10 items (`epsPoly_le_one` … `mint56_verdict`)
  all `[propext, Classical.choice, Quot.sound]` (trio) or axiom-free
  (`mint56_verdict`). No `sorryAx` anywhere.

## Verdict

TRICHOTOMY INSTANTIATED with exact named fields: `Tc0OpenHyp` is trivially
inhabited (`tc0OpenHyp_trivial`) and is therefore stepped down from "the
open question" to what it actually is — replaced as the open object by
`DetAddOpen` (`DET_ADD_COUNT` at ε(n) = 1/poly(n), `epsPoly`). The other
two arms stay explicit: EXACT = the named cited fields
`CnfCountingReductionChain` (CNF-counting → depth-3 with equal-weight
majority padding) and `ExactCountingIsHardField` (#P-hardness), consumed
only as hypotheses; RANDOMIZED = the Monte Carlo instance discharged
modulo the named cited `HoeffdingBoundedIndependent` (unbiasedness +
p(1-p) variance + poly memory proved in-file). `polyBond_det_add_instance`
slots Mint45 in: poly-bond families are DET-ADD instances with error 0,
so the open arm has no room inside the poly-bond class and applies only
outside it (`open_arm_persists_outside_polyBond`). No P=NP/P!=NP claim.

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
- Tier C `Tc0OpenHyp` — **REPLACED as the open object (mint_56)**: `tc0OpenHyp_trivial` shows it is inhabited (zero estimator), so it cannot pose the open question. The open object is now the DET-ADD arm `DetAddOpen` (`DET_ADD_COUNT` at ε(n) = 1/poly(n)), with the trichotomy explicit: EXACT arm = cited `CnfCountingReductionChain` + `ExactCountingIsHardField` (#P-hard, settled, hypothesis-only); RANDOMIZED arm = Monte Carlo discharged modulo cited `HoeffdingBoundedIndependent` (`mc_unbiased`, `mc_variance_le`, `mc_poly_memory`, `rand_add_count_of_hoeffding`); DET-ADD arm = open (`DetAddOpen`, with cited `DetAddEquivHittingSet` hitting-set/PRG equivalence and `WilliamsTransfer` embedding as hypothesis-only fields). Mint45 slots in as discharged poly-bond DET-ADD instances (`polyBond_det_add_instance`); the open arm applies only outside the poly-bond class (`open_arm_persists_outside_polyBond`).

Pathmap addendum (this room): Tier B/C's `Tc0OpenHyp` leaf types as
**TRIVIAL / replaced**: the named blocker is kernel-inhabited by the zero
estimator, so it is not a witness to openness of anything. The genuine
open leaf is the trichotomy's DET-ADD middle (`DetAddOpen`: deterministic
additive counting at ε(n) = 1/poly(n) for depth-3 threshold circuits —
derandomizing Monte Carlo, equivalently hitting-set/PRG for the class),
with the exact and randomized arms discharged-or-cited around it and the
poly-bond class already settled by Mint45. No P=NP/P!=NP claim.
