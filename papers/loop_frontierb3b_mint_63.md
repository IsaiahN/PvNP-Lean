# Loop frontierb3b_mint_63: `OneStepPointwiseLink59` closure attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — the final threading step,
Mint59's single remaining named field (`AW15_AssemblyThreading_core` one-step
pointwise link: thrBit outside sampling-bad ∪ subfamily-bad coins, product-coin
encoding, Dfun existence). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `AnalyticWindow63` (AW15-strength form `UniformPointwiseLink63`)

`lean/FrontierB3bMint63.lean` (`FrontierB3bMint.Mint63`; imports
`FrontierB3bMint59` only; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`, no warnings).

**What was discharged (the whole link except the analytic window calculation).**

- (encoding) Product-coin encoding `Fin Rs × Fin Rt` (sampling coins ×
  subfamily coins): `prod_filter_fst_card` / `prod_filter_snd_card` /
  `prod_filter_both_card` (filter cards multiply) and `prod_fraction_fst` /
  `prod_fraction_snd` / `prod_fraction_good` (bad/good fractions on the product
  space equal the coordinate fractions). Degree is preserved under the
  identification (`product_degree63`: same `D`), so Mint59's `∃ D` form of the
  `Dfun` existence is transferred to the product family.
- (selector) Pointwise correctness of the composed gate
  `composedGate63 = gateMul (nearGate A B) G` on the window, both AW15
  orientations: `selector_mul_thr63` (`A = 0`, `B = thrBit`, `G = 1` ⇒
  composed `= thrBit`, via Mint59's `near_selects_B59`) and
  `selector_mul_window63` (NEAR `= 1`, `G = thrBit` ⇒ composed `= thrBit`,
  via Mint59's `near_one59`), plus `composed_correct63` (the disjunctive
  panel), `composedDegree63` (`≤ 2D + r`, Mint59's `compDegree59`), and
  `interp_thr63` (Mint59's `interp_apply59` unpacked to carry `thrBit` on
  the window).
- (link reduction) `product_good_fraction63`: on the product space, pointwise
  correctness outside the two bad sets + bad fractions `≤ ε/4` each + degree
  bound ⇒ good fraction `≥ 1 − ε`, via product fraction preservation, the
  ⊆-cover by the good product set, \((1-\varepsilon/4)^2 \ge 1-\varepsilon\),
  and Mint59's `oneStep_error59`. `oneStep63` re-exports Mint59's
  `oneStep_of_link59` as the final wiring. `mint63_verdict` is
  content-carrying (encoding + selector panel), not `True`.

**The named sub-field (NOT discharged).** `AnalyticWindow63` (alias for
Mint59's `OneStepPointwiseLink59`): the AW15 §3 calculation that the sampled
weight lands in the NEAR window, the subfamily draws are correct on the good
coins, and the interpolator prescribes `thrBit` on the window. That sampling-tail
+ window-transfer calculation exceeds this loop; everything before and after
it (selector, interpolation application, encoding, union bound, degree
recurrence threading via Mint57's `recursive_of_core57`) is discharged.

**Definitional mismatch recorded, not hidden.** Mint59 states the link with
`∃ P` *after* `∀ j x`, so its family may depend on `x` and the statement is
strictly weaker than the AW15 link `AW15_AssemblyThreading_core` needs.
Mint63 does **not** close the weakened statement by an `x`-dependent constant
gate (that is the `True`-trivial shape the brief forbids); it isolates the
AW15-strength uniform form as `UniformPointwiseLink63` (family fixed before
`x`, correct pointwise on every input with error `≤ ε`, folded with the
`Dfun` recurrence existence) as the genuine remaining sub-step. Mint57's
`AW15_AssemblyThreading_core` in its full form (`Dfun` recurrence + base
families + uniform link) therefore remains open.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-63 -Command "cd lean; lake env lean -R .
  FrontierB3bMint63.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-63 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint59.olean` was missing; built via wrapper
  with `-o .lake/build/lib/lean/FrontierB3bMint59.olean`
  (`BUILD-END owner=mint-63 EXIT=0`, all trio axioms). All other deps
  (Mint57/54/48/…) present. Only in-repo Mint oleans + Mathlib; no
  cslib-frontier import.
- `#print axioms` (11): trio (`propext`, `Classical.choice`, `Quot.sound`);
  no `sorryAx`.
- No `.olean` committed (build artifacts under `.lake/`).

## Pathmap addendum

- Tier B open-field list (updated): mint_63 discharges the product-coin
  encoding (fraction preservation on `Fin Rs × Fin Rt`) and the pointwise
  selector correctness of the composed family (both orientations), and
  transfers the `∃ D` degree form — the full one-step step modulo the single
  analytic window calculation `Mint63.AnalyticWindow63`. The AW15-strength
  uniform link `Mint63.UniformPointwiseLink63` (family before `x`, folded
  with the `Dfun` recurrence) is named as the genuine remaining sub-field,
  and the weakened per-`(j,x)` form of Mint59 is recorded as a definitional
  mismatch, not closed by a constant-gate cheat. `AW15_InterpEngine`
  **closed** (mint_48), `AW15_SamplingConcentration` **closed for all `n`**
  (mint_57), threading induction **discharged** (mint_57), one-step
  reductions **discharged** (mint_59), product encoding + selector panel +
  link reduction **discharged** (mint_63).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint63.AnalyticWindow63` (the AW15 §3
   sampled-window calculation; AW15-strength uniform form
   `Mint63.UniformPointwiseLink63`) plus Mint57's
   `AW15_AssemblyThreading_core` full form (`Dfun` recurrence + base
   families; interp engine closed in mint_48, sampling concentration closed
   for all `n` in mint_57, threading induction discharged in mint_57,
   one-step reductions discharged in mint_59, product encoding + selector
   panel discharged in mint_63). Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
