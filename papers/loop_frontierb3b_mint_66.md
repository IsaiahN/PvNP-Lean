# Loop frontierb3b_mint_66: `WindowPointwiseLink65` closure attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — the final threading step,
Mint65's single remaining named field (`WindowPointwiseLink65`: on
window-good coins the composed gate computes `thrBit j x` pointwise).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields `SampledWeightToWindow66` / `UniformWindowPointwise66`

`lean/FrontierB3bMint66.lean` (`FrontierB3bMint.Mint66`; imports
`FrontierB3bMint65`, `FrontierB3bMint63`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`, `Quot.sound`, no
warnings).

**What was discharged (every reduction around the pointwise link).**

- (a) pointwise correctness of the interpolated/composed family on
  window-good coins (reduction, by application of the Mint63
  selector/interpolation panel): `composed_on_window_thr66`
  (Mint63 `selector_mul_thr63`: `A = 0`, `B = thrBit`, `G = 1` ⇒
  composed `= thrBit`), `composed_on_window_win66`
  (`selector_mul_window63`: NEAR `= 1`, `G = thrBit` ⇒ composed
  `= thrBit`), `composed_correct_on_window66`
  (`composed_correct63`, the disjunctive panel), `interp_carries_thr66`
  (Mint63 `interp_thr_value63`: the interpolator prescribes `thrBit`
  on the weight window, via Mint59/Mint48), `composed_degree66`
  (Mint63 `composedDegree63`: `≤ 2D + r`), and
  `window_panel_pointwise66` (the named analytic sub-step
  `SampledWeightToWindow66` + the panel ⇒ composed pointwise correct
  on every window-good coin).
- (b) error additivity into the detectable pointwise `∀ x` claim
  (reduction, Mint65 window-good fraction + Mint63 product
  reduction): `window_good_frac_allx66` (window-good coins
  `≥ 1 − ε/2` for every `x`, Mint65 `window_good_frac65`),
  `window_pointwise_good_allx66` (assuming the weakened
  `WindowPointwiseLink66`, every `j x` gets a bounded-degree family
  with good fraction `≥ 1 − ε`, via Mint65 `window_gives_good65`),
  `product_pointwise66` (Mint63 `product_good_fraction63` re-exported:
  pointwise outside both bad sets + `ε/4 + ε/4` budgets ⇒
  `≥ 1 − ε` on product coins), `uniform_pointwise_good_allx66`
  (assuming the uniform field, the `∀ j x` good-fraction claim on the
  sampled coin space, by the ⊆-cover of pointwise-correct coins by
  window-good coins).
- (Mint54 chain, consumed by application): `synthesis_threading66` —
  Mint32's corrected CAPP `CAPP_ThrThr_depth2_corrected` from
  `Mint54.AW15_AssemblyThreading` (Mint54 `synthesisOfThreading`,
  sharp → gamma → Mint43 → Mint32; assembly → tilde via
  `assemblyOfThreading`/`tildeOfThreading` not re-derived).
  `mint66_verdict` is content-carrying (composed panel both
  orientations + `∀ x` window-good fraction), not `True`.

**The named sub-fields (NOT discharged).** The single analytic
sub-step `SampledWeightToWindow66`: on window-good coins the sampled
weight makes the NEAR input `A = 0` with the subfamily draws correct,
so the discharged panel yields `thrBit` (the AW15 §3 window-filter
restriction).  Its AW15-strength uniform form
`UniformWindowPointwise66` (family fixed *before* `x`, pointwise
correct on every window-good coin) is the genuine remaining field —
what `AW15_AssemblyThreading_core` needs.  The weakened per-`(j,x)`
form `WindowPointwiseLink66` (alias for Mint65's
`WindowPointwiseLink65`) is **not** closed by an `x`-dependent
constant-gate cheat; the gap between the weakened and uniform
quantifier orders is recorded, not hidden.  Everything before and
after the analytic step (sampling tail both sides, window event,
layer tails, selector/interpolator panel, product encoding, union-bound
additivity, Mint54 chain) is discharged.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-66 -Command "cd lean; lake env lean -R .
  FrontierB3bMint66.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-66 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint65.olean` was missing; built via
  wrapper with `-o .lake/build/lib/lean/FrontierB3bMint65.olean`
  (`BUILD-END owner=mint-66 EXIT=0`, all trio axioms). All other deps
  (Mint63/59/57/54/…) present. Only in-repo Mint oleans + Mathlib; no
  cslib-frontier import (the `cslib-frontier` package path in the
  search list is a local dependency entry, not imported by this file).
- `#print axioms` (12 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.
- No `.olean` committed (build artifacts under `.lake/`).

## Pathmap addendum

- Tier B open-field list (updated): mint_66 discharges every reduction
  around Mint65's `WindowPointwiseLink65` — the pointwise correctness
  of the composed/interpolated family on window-good coins via the
  Mint63 selector/interpolation panel (both orientations + composed
  degree), the error additivity into the detectable `∀ x`
  good-fraction claim via the Mint65 window-good fraction and the
  Mint63 product reduction, and the Mint54 chain binding
  (assembly → tilde → Mint32 corrected CAPP) by application.  The
  remaining open step is the analytic window-filter restriction:
  `Mint66.SampledWeightToWindow66` (window-good sampled weight makes
  `A = 0` with subfamily draws correct), in AW15-strength uniform
  form `Mint66.UniformWindowPointwise66`.  `AW15_InterpEngine`
  **closed** (mint_48), `AW15_SamplingConcentration` **closed for all
  `n`** (mint_57), threading induction **discharged** (mint_57),
  one-step reductions **discharged** (mint_59), product encoding +
  selector panel + link reduction **discharged** (mint_63),
  sampled-window analytic tail **discharged** (mint_65), every
  reduction around the pointwise window link **discharged** (mint_66).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint66.SampledWeightToWindow66`
   (the window-filter restriction — window-good sampled weight makes
   `A = 0` with subfamily draws correct; AW15-strength uniform form
   `Mint66.UniformWindowPointwise66`) plus Mint57's
   `AW15_AssemblyThreading_core` full form (`Dfun` recurrence + base
   families; interp engine closed in mint_48, sampling concentration
   closed for all `n` in mint_57, threading induction discharged in
   mint_57, one-step reductions discharged in mint_59, product
   encoding + selector panel discharged in mint_63, sampled-window
   analytic tail discharged in mint_65, every reduction around the
   pointwise window link discharged in mint_66). Covering route
   refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
