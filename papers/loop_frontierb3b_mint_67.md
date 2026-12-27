# Loop frontierb3b_mint_67: `SampledWeightToWindow66` attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint66's single remaining
named field (`SampledWeightToWindow66`: window-good sampled weight makes
the NEAR selector `A = 0` with subfamily draws correct, for the composed
family). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `WindowFilterRestriction67`

`lean/FrontierB3bMint67.lean` (`FrontierB3bMint.Mint67`; imports
`FrontierB3bMint66`, `FrontierB3bMint48`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`, `Quot.sound`).

**What was discharged (everything except the statistical transfer
itself).**

- (named field, NOT discharged): `WindowFilterRestriction67` —
  definitionally Mint66's `SampledWeightToWindow66` (window-good sampled
  weight ⇒ `A = 0` + the disjunctive subfamily/interpolator panel on
  `composedGate63 A B G`). The transfer from sampled weight inside the
  window to threshold-window/NEAR-window identification exceeds this
  loop (AW15 §3 window-filter restriction) and is isolated as the
  single named field, not discharged.
- (degree accounting, no unbounded cheat): `gate_degreeBound_card67`
  (every gate over `Fin n × Fin 2` has degree bound `2n`, since every
  monomial is a subset of the `2n`-element index type) and
  `composed_degree67` (composed gate degree `≤ 2*(2n) + 2n` via Mint66
  `composed_degree66`).
- (reduction): `filter_to_pointwiseLink67` — the named field ⇒
  Mint65's `WindowPointwiseLink65` (constant-in-`σ` composed family
  with the explicit degree bound above, pointwise correct on
  window-good coins via Mint66 `composed_correct_on_window66`);
  `window_panel_pointwise67` (Mint66 `window_panel_pointwise66`
  re-exported).
- (outside-window / filtering bound): `window_bad_cases67` (a coin
  outside the window-filter good set lies in one of the two sampled
  tails) and `window_bad_fraction67` / `window_bad_quarter67`
  (Mint65 `window_bad65` / `window_bad_quarter65`: outside-window
  fraction `≤ ε/2`, resp. `≤ ε/4` at `ε/2`). This is the filtering
  bound the restriction acts inside of; selector behaviour on the
  complementary good set is the named field.
- (error additivity into Mint66's pointwise `∀ x` bound):
  `filter_to_good_allx67` — the named field ⇒ per-bit `≥ 1 − ε`
  good fraction for every `j, x` (via Mint66
  `window_pointwise_good_allx66` fed by the degree-accounted
  reduction), and `window_good_frac_allx67` (Mint66
  `window_good_frac_allx66` re-exported: window-good coins
  `≥ 1 − ε/2` for every `x`).
- (uniform wiring): `uniform_to_good_allx67` — Mint66's uniform field
  (`UniformWindowFilter67 := Mint66.UniformWindowPointwise66`) ⇒
  the uniform `∀ x` good-fraction claim (Mint66
  `uniform_pointwise_good_allx66`). The uniform form is **not**
  derived from the per-`(j,x)` field; the quantifier-order gap
  (family fixed before `x`) is recorded as the same named field.
- (Mint48/Mint54 reuse): `binomDetOne67` (Mint48
  `AW15_BinomDetOne_proved`), `interpEngine67` (Mint48
  `interpEngine`, unconditional `Mint46.AW15_InterpEngine`), and
  `synthesis_threading67` (Mint66 `synthesis_threading66`: Mint32's
  corrected CAPP from Mint54 `AW15_AssemblyThreading`).
  `mint67_verdict` is content-carrying (reduction + error additivity +
  uniform wiring), not `True`.

**The named sub-field (NOT discharged).** `WindowFilterRestriction67`
(the window-filter restriction — sampled weight in the window ⇒ NEAR
`A = 0` with subfamily draws correct), and its AW15-strength uniform
form `UniformWindowFilter67` (what `AW15_AssemblyThreading` needs).
The weakened per-`(j,x)` form is **not** closed by an `x`-dependent
constant-gate cheat; the degree bound is proved from the cardinal
bound. Everything before and after the analytic step (sampling tails
both sides, window event, layer tails, selector/interpolator panel,
product encoding, union-bound additivity, Mint48 engine, Mint54 chain)
is discharged.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-67 -Command "cd lean; lake env lean -R .
  FrontierB3bMint67.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-67 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: all in-repo Mint oleans on the import chain
  (MintA, MintB, Mint, Mint25–Mint66 as needed) built first via the
  wrapper (`mint67_build.ps1` loop, single slot acquisition);
  `EXIT=0` throughout. Only in-repo Mint oleans + Mathlib; no
  cslib-frontier import by this file.
- `#print axioms` (14 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.
- No `.olean` committed (build artifacts alongside sources).

## Pathmap addendum

- Tier B open-field list (updated): mint_67 discharges every reduction
  around Mint66's `SampledWeightToWindow66` — explicit cardinal degree
  accounting (`2n` / `2*(2n)+2n`), the outside-window two-tail
  characterisation and filtering bound (`≤ ε/2`, `≤ ε/4` at `ε/2`),
  the degree-accounted reduction to Mint65's `WindowPointwiseLink65`,
  the error additivity into Mint66's pointwise `∀ x` claim
  (`≥ 1 − ε` per bit), the wiring to Mint66's uniform form, and the
  Mint48/Mint54 chain binding (BinomDetOne + InterpEngine
  unconditional, assembly threading ⇒ Mint32 corrected CAPP).
  The remaining open step is the analytic window-filter restriction
  itself: `Mint67.WindowFilterRestriction67`, in AW15-strength
  uniform form `Mint67.UniformWindowFilter67`.
  `AW15_InterpEngine` **closed** (mint_48, re-exported mint_67),
  `AW15_SamplingConcentration` **closed for all `n`** (mint_57),
  threading induction **discharged** (mint_57), one-step reductions
  **discharged** (mint_59), product encoding + selector panel +
  link reduction **discharged** (mint_63), sampled-window analytic
  tail **discharged** (mint_65), every reduction around the pointwise
  window link **discharged** (mint_66), window-filter restriction
  reductions + degree accounting **discharged** (mint_67).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint67.WindowFilterRestriction67`
   (the window-filter restriction — window-good sampled weight makes
   `A = 0` with subfamily draws correct; AW15-strength uniform form
   `Mint67.UniformWindowFilter67`) plus Mint57's
   `AW15_AssemblyThreading_core` full form (`Dfun` recurrence + base
   families; interp engine closed in mint_48, sampling concentration
   closed for all `n` in mint_57, threading induction discharged in
   mint_57, one-step reductions discharged in mint_59, product
   encoding + selector panel discharged in mint_63, sampled-window
   analytic tail discharged in mint_65, every reduction around the
   pointwise window link discharged in mint_66, window-filter
   restriction reductions + degree accounting discharged in mint_67).
   Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
