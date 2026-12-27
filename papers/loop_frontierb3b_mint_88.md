# Loop frontierb3b_mint_88: `InterpOvershoot83` attempt (Mint48 engine across the overshoot) — CLOSED

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint83's named
residual `InterpOvershoot83`: the raw sampled windows
overshoot the Mint48 interface `k + r ≤ n` by at most
`⌈δn⌉ + 1` (`Mint83.rawWindowBound83`), and Mint48's
interpolation must read `thrBit` on those off-interface
windows. After Mint84 (refutes `HalvingStep83`) and Mint87
(refutes `HalfSelect86`), this was the last AW-side named
field. No P=NP/P!=NP claim.

## Verdict: CLOSED for `InterpOvershoot83` (route (a))

`lean/FrontierB3bMint88.lean` (`FrontierB3bMint.Mint88`; imports
`FrontierB3bMint87`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms
only: `propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0
warnings).

**The key observation.** Mint47's proof of Mint46's
`AW15_InterpEngine` from the det-1 field
(`mint46_interpEngine_of_detOne`) ignores its `_hk : k + r ≤ n`
hypothesis entirely. The window gate `E_a = Σ_t a_t ·
C(weight, t)` interpolates any prescribed values on any
weight window `[k, k+r)` with monomial degree `< r`, whatever
`k + r` is: the evaluation identity only involves weights
that occur (`weight ≤ n`), and binomial coefficients
`C(k+i, t)` with `t < r`. The superfluous weights `> n`
simply have no `x` on them. So the "overshoot" is not an
interpolation problem at all — the interface hypothesis was
never load-bearing.

**What was discharged.**

- THE UNRESTRICTED ENGINE (`interpUnrestricted88`): for every
  `n r k` with `0 < r` and every profile `c`, a gate of
  degree `< r` interpolates `c` on the window, with NO
  `k + r ≤ n` hypothesis (Mint48 `AW15_BinomDetOne_proved`
  via `Mint47.exists_interpCoeffs` / `windowGate_interp` /
  `degreeBound_windowGate` — Mint47's construction, unused
  cap branch dropped).
- THE OVERSHOOT INTERPOLATOR (`interpOvershoot88`): exactly
  `InterpOvershoot83` — raw overshoot windows
  (`k + r ≤ n + ⌈δn⌉ + 1`) read by the engine at degree
  `< r`. Weight-`n` point read by the same engine; Mint82's
  top selector (`Mint82.topReads82`) discharged as the
  alternative (`interpOvershootSplit88`: interior weights by
  engine, `w = n` by constant-`1` top gate; `topZero88`
  covers the `j > n` end).
- THE COMPOSED OVERSHOOT READING (`positionedCorrect88`):
  selector-band inputs (`A = 0`, `B = 1`) + overshoot
  interpolator ⇒ composed gate reads `thrBit` (Mint74
  orientation-2 panel over the overshoot engine).
- THE FIREWALL (`overshootGoodPair88`): on every good pair
  (`n ≥ 10`), Mint83's raw window + overshoot bound feed the
  overshoot engine — degree `< r`, `(r:ℝ) < 2δn + 2`. The
  sampled top's overshoot (the refuted cap's territory) is
  the window's position, not a constraint on the engine, so
  the refuted `OffTopCap82` never blocks the reading.
- REDUCTIONS: the off-top-cap refutation (`offTopCapRefuted88`,
  Mint83 by application); `interpEngineOn88` (Mint78's
  on-interface reading as the `k + r ≤ n` special case);
  `Mint48.interpEngine` (by application).

**Named sub-fields (not discharged).** None new. All
AW-side named steps are now closed or refuted as statements:
`OffTopCap82` refuted (mint_83), `HalvingStep83` refuted
(mint_84), `SampleHalfSelect85` / `HalfSelect86` refuted
(mint_87), `InterpOvershoot83` discharged (mint_88).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-88 -Command "cd lean; lake env lean -R .
  FrontierB3bMint88.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-88 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint87.olean` built on
  demand (same wrapper, `-o`), copied to
  `lean/.lake/build/lib/lean/`; per-source `olean` removed
  after the build; sister files not edited; no `.olean`
  committed.
- `#print axioms` (10 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_88 **discharges**
  `InterpOvershoot83` — the Mint48 engine reads `thrBit` on
  the raw overshoot windows (`k + r ≤ n + ⌈δn⌉ + 1`) because
  the `k + r ≤ n` interface hypothesis is unused in
  Mint47's proof (the unrestricted engine `interpUnrestricted88`
  + composed reading `positionedCorrect88` + good-pair
  firewall `overshootGoodPair88`). Remaining named
  residuals on the direct AW15 route: none. The cap-side
  steps (`OffTopCap82`, `HalvingStep83`,
  `SampleHalfSelect85`, `HalfSelect86`) are refuted as
  statements (mints 83/84/87), and the interpolation side is
  now unconditional across the overshoot — the whole-cube
  assembly stays conditional on the recursive/sharp
  construction fields (Mint46 `AW15_RecursiveConstruction`,
  threaded via Mint57), not on any window-positioning step.

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   all AW-side window/selector steps are closed or refuted as
   statements: the off-top cap `OffTopCap82`, the
   sample-selected halving `HalvingStep83`, the preset
   selector `HalfSelect86`/`SampleHalfSelect85` are refuted
   (mint_83/84/87); the Mint48 interpolator now reads
   `thrBit` on ANY positioned window including the raw
   overshoot windows (mint_88, unrestricted engine). The
   remaining assembly gap is the recursive/sharp
   construction shape itself (`AW15_RecursiveConstruction`,
   Mint57-threaded), with sampling tails, exact-cover coin
   map, fraction preservation, both panel orientations,
   sampled-weight window transport, union-bound reduction,
   and degree/error threading discharged around it.
   Covering route refuted (Mint42); exact `√`-budget
   refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction`
   itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
