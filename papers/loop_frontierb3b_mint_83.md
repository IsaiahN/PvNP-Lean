# Loop frontierb3b_mint_83: `OffTopCap82` attempt + jump-ahead/halving routes

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint82's off-top
residual `OffTopCap82` (`Hi ≤ n` on good canonical pairs with
`weight < n`), attacked via (i) the unconditional cap,
(ii) the follow-up "jump ahead, then split by half" primary
route, and (iii) the oversized-first-jump short-circuit guard.
No P=NP/P!=NP claim.

## Verdict: REFUTED (for `OffTopCap82` as stated) with named sub-field `HalvingStep83`

`lean/FrontierB3bMint83.lean` (`FrontierB3bMint.Mint83`; imports
`FrontierB3bMint82`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- THE REFUTATION (`offTopCap_refuted83`): at `n = 10`,
  `ε = 1 / exp 10` (so `log (1/ε) = 10` exactly, via
  `Real.log_exp`), the band half-width is
  `δ = √10·√10/√10 = √10 > 1` (`delta10_gt_one83`;
  `exp 10 > 4` from `exp 1 > 2`, Mint49). Hence on *every*
  sample `Hi = (sw/s + δ)·10 ≥ δ·10 > 10`. The
  almost-all-true input has weight `9 < 10` and a good
  canonical coin (Mint79 `good_coin_exists79`), so
  `OffTopCap82` would force `Hi ≤ 10` on that good pair —
  contradiction. The margin alone exceeds the interface;
  the cap cannot hold, and halving cannot prove a false
  statement.
- JUMP AHEAD (`jumpAhead83`): the exhaustive case split on
  the final endpoint `Hi ≤ n`. Guard passes → Mint81's
  per-pair positioned window + Mint48/Mint74 composed
  reading in full (degree `< r`, `(r:ℝ) < 2δn + 2`).
  Guard fails → only the raw window + overshoot bound
  (below). No attempt to prove the guard for the whole
  range (false, above).
- OVERSIZED FIRST JUMP AS SHORT-CIRCUIT (`oversizedFirst83`,
  `oversizedGuard83`): deliberately take the full
  Mint48-interface window `[0, n)` (radius `n`, far above
  the `√(n log)` budget). Guard passes (`weight < n`):
  window contains `x`, on-interface, Mint78 interpolation
  reads `thrBit` in ONE jump with no halving (degree
  `< n`, charged only on this branch). Guard fails
  (`Hi > n`, cheap arithmetic check): the big window is
  abandoned immediately — the concluded statement mentions
  no interpolator, no degree bound, no selector work,
  only the raw window + overshoot bound; the dyadic
  halving is the sole fallback, only on this branch.
  Endpoints `w = n` / `w = 0` stay with Mint82's constant
  top/bottom selectors.
- CORRECTED RAW WINDOW (`rawWindow83`): on every good pair,
  with NO `Hi ≤ n` hypothesis, `[⌊Lo⌋₊, ⌈Hi⌉₊)` contains
  the true weight, `0 < r`, `(r:ℝ) < 2δn + 2` (Mint79's
  proof minus the cap branch). Overshoot bound
  (`rawWindowBound83`): `⌈Hi⌉ ≤ n + ⌈δn⌉ + 1`
  (`sw/s ≤ 1`).
- SPLIT BY HALF (`halveWindow83`, `halveDegree83`,
  `halveError83`, `halveTerminate83`): oracle dyadic
  halving — any positioned window splits at its midpoint
  into a sub-window with `r' ≤ (r+1)/2`, `k'+r' ≤ k+r`,
  still containing the weight; per-level degree
  `r' ≤ r/2 + 1` and error accounting unchanged (Mint78);
  iteration terminates at the singleton
  `[weight, weight+1)`, on-interface iff `weight < n`.
  Oracle halving is NOT sample-selectable: `k'` depends
  on the true weight. That gap is the named field.
- THE REDUCTIONS: `PairTopCoin82 → ProductCoin77 →
  ProductCoin76 → OneStep72`, sharp form, and the Mint54
  chain (construction / recursive / assembly / Tilde /
  CAPP) by application; the conditional x-split
  (`splitFullCond83` = Mint82 `splitFull82`) cannot be
  instantiated since the cap is refuted.

**Named sub-fields (not discharged).**

- `HalvingStep83`: sample-selected (per-coin, functions of
  `σ` alone) dyadic sub-windows, length `≤ (n+2)/2`,
  on-interface, covering every good `x`, with Mint48
  interpolation reading `thrBit`. The oracle halving does
  not discharge this, and at `n = 10` the raw sampled top
  already overshoots (`δ = √10 > 1`), so sub-windows of
  the raw window inherit the margin problem until
  selector-selection is constructed. This is the exact
  remaining step of the halving route.
- `InterpOvershoot83`: Mint48 engine extended from
  `k + r ≤ n` to `k + r ≤ n + ⌈δn⌉ + 1` for the raw
  overshoot windows.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-83 -Command "cd lean; lake env lean -R .
  FrontierB3bMint83.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-83 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint82.olean` was missing
  and was built first (in-repo Mint file only, same
  wrapper with `-o FrontierB3bMint82.olean`, output moved
  to `lean/.lake/build/lib/lean`); `FrontierB3bMint83.olean`
  likewise built and moved. Sister files were not built
  or edited (incl. the pre-existing modified
  `lean/FrontierB3bMint41.lean`), and no `.olean` is
  committed.
- `#print axioms` (21 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_83 **refutes**
  `OffTopCap82` as stated (`n = 10`, `ε = 1/exp 10`,
  `δ = √10 > 1`, good coin for weight `9`, `Hi > 10` on
  every sample), formalizes the oversized-first-jump
  short-circuit (`[0, n)` closes guard-pass pairs in one
  jump; guard-fail abandons the big window with no
  interpolator/degree work), the exhaustive `Hi ≤ n`
  jump-ahead split, the corrected raw window
  (positioning + width, no cap), the overshoot bound
  `⌈Hi⌉ ≤ n + ⌈δn⌉ + 1`, oracle dyadic halving with
  per-level degree/error accounting and termination, and
  the chain `PairTopCoin82 → ProductCoin77 → ProductCoin76
  → OneStep72` plus the Mint54 chain. Remaining named
  steps: `HalvingStep83` (sample-selected one-step
  halving, the exact residual of the halving route) and
  `InterpOvershoot83` (interpolator across the overshoot).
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
  off-top cap `OffTopCap82` **isolated as the named
  residual** (mint_82), off-top cap `OffTopCap82`
  **refuted**, jump-ahead + oversized-jump short-circuit
  + raw window + oracle halving **discharged**, halving
  residual isolated as `HalvingStep83` (mint_83).
  Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   the off-top cap `OffTopCap82` is now **refuted** (not
   merely conditional) — at `n = 10` the margin `δ`
   alone exceeds `1`, so `Hi > n` on every sample, good
   coins included. The top pairs are handled by Mint82's
   top selector, the bottom by its dual, the whole-range
   jump-ahead split and the oversized `[0, n)` short-circuit
   are discharged (guard-pass closes in one jump;
   guard-fail short-circuits to the raw window), and
   oracle dyadic halving with per-level degree/error
   accounting + termination is discharged. Named
   residuals: `HalvingStep83` (sample-selected one-step
   halving — how to select the halved sub-window from the
   coin alone) and `InterpOvershoot83` (Mint48 engine
   across the `⌈δn⌉ + 1` overshoot). The exact-cover coin
   map, both sampling tails, the fraction preservation,
   the composed gate in both panel orientations, the
   sampled-weight window transport, the interpolator
   reading on a positioned window, the union-bound
   reduction, degree/error budget threading, and the
   `10 ∣ n` removal are discharged around the remaining
   steps. Covering route refuted (Mint42); exact
   `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
