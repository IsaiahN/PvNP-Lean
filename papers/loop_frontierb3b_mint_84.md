# Loop frontierb3b_mint_84: `HalvingStep83` attempt (sample-selected one-step halving)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint83's named
residual `HalvingStep83` (sample-selected one-step halving),
attacked via the sampled-weight selector band (Mint77/78).
No P=NP/P!=NP claim.

## Verdict: REFUTED (for `HalvingStep83` as stated), PARTIAL with named sub-field `SampleHalfSelect84`

`lean/FrontierB3bMint84.lean` (`FrontierB3bMint.Mint84`; imports
`FrontierB3bMint83`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE REFUTATION (`halvingStep_refuted84`): at `n = 10`,
  `ε = 1 / exp 10` the band half-width is `δ = √10 > 1`
  (Mint83 `delta10_gt_one83`). Both sampled means lie in
  `[0, 1]`, so neither tail (`sampleMean ≤ trueMean − δ` nor
  `trueMean + δ ≤ sampleMean`) can hold — the band is
  VACUOUS (`band_vacuous84`: every pair is good).
  `HalvingStep83` would then force ONE per-coin window of
  length `≤ (10+2)/2 = 6`, on-interface, to contain both the
  all-false input (weight `0`, `Mint80.weight_all_false80`)
  and the all-true input (weight `10`,
  `Mint79.weight_all_true79`) — impossible. The flaw is
  structural: `HalvingStep83` has no subfamily exception,
  so vacuity of the band on any instance kills every
  single-window-per-coin statement.
- SAMPLE-SELECTED RAW WINDOW (`sampleRawWindow84`): on every
  good pair, `[⌊Lo⌋, ⌈Hi⌉)` selected from the sampled
  weight alone contains the true weight with
  `(r:ℝ) < 2δn + 2` (Mint83 `rawWindow83`, by application).
- TWO-HALF COVER (`twoHalf84`, `twoHalf_len84`): every
  positioned window `[k, k+r)` splits into low/high halves
  of length `≤ (r+1)/2`, one of which contains the weight.
  The halves are sample-selected; the choice between them
  is the exact gap.
- PER-LEVEL ACCOUNTING: degree `r' ≤ r/2 + 1`
  (`sampleHalveDegree84`, Mint83 `halveDegree83`), error
  accounting unchanged (`sampleHalveError84`), termination
  at the singleton `[weight, weight+1)`
  (`sampleHalveTerminate84`, Mint83 `halveTerminate83`),
  composed-gate reading on either half
  (`sampleHalveRead84`, Mint78 `positioned_correct78`).
- OVERSIZED FIRST JUMP (`oversizedFirst84`,
  `oversizedGuard84`): Mint83's short-circuit interface by
  application — `[0, n)` closes guard-pass pairs in one
  jump; guard-fail abandons the big window with no
  interpolator/degree work (raw window + overshoot bound
  only).
- CONDITIONAL READING (`sampleHalfSelectRead84`): given the
  repaired field, a degree-`< (n+2)/2` interpolator reads
  `thrBit` on good `∧ Bset` coins (Mint78 positioned
  reading, by application).

**Named sub-fields (not discharged).**

- `SampleHalfSelect84`: the repaired sample-selected
  one-step halving — Mint78-shaped per-coin halved windows
  (length `≤ (n+2)/2`, on-interface) plus a decidable
  subfamily `Bset` (bad fraction `≤ ε/8`, depending on `x`)
  on whose good coins the window contains `x`. The `Bset`
  escape hatch is essential (without it the step is
  refuted above); with it, this is the exact remaining
  step of the halving route.
- `InterpOvershoot83` (Mint83, carried over): Mint48 engine
  extended from `k + r ≤ n` to `k + r ≤ n + ⌈δn⌉ + 1`.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-84 -Command "cd lean; lake env lean -R .
  FrontierB3bMint84.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-84 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: all present (`FrontierB3bMint83.olean`
  already built); no dependency builds needed. Sister files
  not built or edited; no `.olean` committed.
- `#print axioms` (13 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_84 **refutes**
  `HalvingStep83` as stated (vacuous band at `n = 10`,
  `ε = 1/exp 10`, `δ = √10 > 1`: every pair good, so one
  per-coin window of length `≤ 6` would need weights `0`
  and `10`), and discharges the sample-side halving
  accounting (sample-selected raw window, two-half cover
  with lengths `≤ (r+1)/2`, per-level degree/error,
  termination, composed reading, oversized-first-jump
  short-circuit). Remaining named steps: `SampleHalfSelect84`
  (repaired Mint78-shaped sample-selected one-step halving
  with the `Bset` subfamily escape hatch) and
  `InterpOvershoot83` (Mint48 engine across the overshoot).
  `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` **closed for all `n`**
  (mint_57), threading induction **discharged** (mint_57),
  one-step reductions **discharged** (mint_59), product
  encoding + selector panel + link reduction **discharged**
  (mint_63), sampled-window analytic tail **discharged**
  (mint_65), every reduction around the pointwise window
  link **discharged** (mint_66), window-filter restriction
  reductions + degree accounting **discharged** (mint_67),
  sampled-weight stability + conditional uniform upgrade
  **discharged** (mint_68), uniform gluing (degree `n`)
  **discharged** (mint_69), exact-route `√`-budget
  **refuted** (mint_70), probabilistic sharp form
  **reduced to one named field** (mint_71), one-step
  clause **isolated with application + two-step threading
  discharged** (mint_72), composed pointwise link
  **isolated with sampling window discharged and
  union-bound reduction discharged** (mint_73), composed
  gate **exhibited with evaluation / degree / conditional
  correctness discharged** (mint_74), both analytic tails
  **discharged** + interpolator reading **discharged**
  (mint_75), two-sided tails **transferred** (mint_76),
  exact-cover coin map **discharged canonically**
  (mint_77), composed-gate panel + sampled-weight window
  transport **discharged** (mint_78), sharp width budget
  + conditional per-pair sizing **discharged**, uniform
  per-coin sizing **refuted** (mint_79), both Mint79-named
  boundary repairs **refuted as uniform sharp
  statements**, per-pair positioning **discharged as the
  corrected statement** (mint_80), per-pair composed
  application + budget threading + `10 ∣ n` removal
  **discharged**, top-pair cap `HiCap81` **refuted**
  (mint_81), top/bottom selector handling **discharged**,
  off-top cap `OffTopCap82` **refuted**, jump-ahead +
  oversized-jump short-circuit + raw window + oracle
  halving **discharged**, halving residual `HalvingStep83`
  **refuted as stated**, sample-side halving accounting
  **discharged**, repaired halving residual isolated as
  `SampleHalfSelect84` (mint_84). Covering route refuted
  (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   `OffTopCap82` and `HalvingStep83` are now **refuted**
   (not merely conditional) — at `n = 10` the margin `δ`
   alone exceeds `1`, the band is vacuous, and no single
   per-coin window statement can hold. The top pairs are
   handled by Mint82's top selector, the bottom by its
   dual, the whole-range jump-ahead split and the
   oversized `[0, n)` short-circuit are discharged
   (guard-pass closes in one jump; guard-fail
   short-circuits to the raw window), oracle dyadic
   halving with per-level degree/error accounting +
   termination is discharged, and the two-half cover
   (sample-selected halves, choice between them open) is
   discharged. Named residuals: `SampleHalfSelect84`
   (repaired sample-selected one-step halving with the
   `Bset` subfamily — how to select the halved sub-window
   from the coin/sample without covering every good `x`)
   and `InterpOvershoot83` (Mint48 engine across the
   `⌈δn⌉ + 1` overshoot). The exact-cover coin map, both
   sampling tails, the fraction preservation, the composed
   gate in both panel orientations, the sampled-weight
   window transport, the interpolator reading on a
   positioned window, the union-bound reduction,
   degree/error budget threading, and the `10 ∣ n`
   removal are discharged around the remaining steps.
   Covering route refuted (Mint42); exact `√`-budget
   refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
