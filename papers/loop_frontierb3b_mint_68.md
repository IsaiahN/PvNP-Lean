# Loop frontierb3b_mint_68: `UniformWindowFilter68` attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint67's remaining named
step: the AW15-strength uniform statistical transfer, i.e. the
per-`(j,x)` window-filter field implying its uniform
(family-before-`x`) form `UniformWindowFilter67`. No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `UniformGluing68`

`lean/FrontierB3bMint68.lean` (`FrontierB3bMint.Mint68`; imports
`FrontierB3bMint67`, `FrontierB3bMint48`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`, `Quot.sound`).

**What was discharged (everything except the quantifier swap itself).**

- (named field, NOT discharged): `UniformGluing68` — the exact
  remaining sub-step: for fixed `(n, ε)`, a per-`(j,x)` pointwise
  presentation (each `x` may present its own family of degree `≤ D`)
  is glued into the one family fixed *before* `x` with the same
  uniform degree bound. The uniform target `UniformWindowFilter68`
  (definitionally Mint67's `UniformWindowFilter67` /
  Mint66's `UniformWindowPointwise66`) is NOT discharged here.
  **Why the discharged pieces do not close it:** the sampled-weight
  stability below is proved, but it is a bound on the window event,
  not a uniform family choice. A per-`(j,x)` presentation can be
  satisfied by `x`-dependent witnesses (indeed the weakened form is
  trivially satisfiable per `(j,x)` by gates that may depend on
  `x`), and no discharged theorem selects one `x`-independent
  bounded-degree family computing `thrBit` on all window-good
  coins. The gap is precisely the family-choice order, so the swap
  is isolated as the single named field `UniformGluing68`, not
  derived by citation of `SampledWeightStability68`.
- (source/target identities, discharged): `PointwiseWindowFilter68`
  (definitionally Mint67's `WindowFilterRestriction67`) and
  `UniformWindowFilter68` (definitionally Mint67's
  `UniformWindowFilter67`), with `rfl` identification theorems.
- (sampled weight stability across the family, discharged):
  `sampled_weight_stability68` — the window-good sampled-weight
  fraction is `≥ 1 − ε/2` uniformly over *every* input `x` (Mint65
  `window_good_frac65`); the outside stays the two tails
  (`window_bad_cases68` via Mint67) with fraction `≤ ε/2`
  (`window_bad_fraction68` via Mint67). The sampling bound is
  uniform in `x`; only the family order is not.
- (conditional upgrade, discharged): `upgrade68` —
  `PointwiseWindowFilter68` + `UniformGluing68` ⇒
  `UniformWindowFilter68`: Mint67's degree-accounted pointwise
  presentation (`filter_to_pointwiseLink67`, used via
  `pointwise_to_link68` to give Mint65's `WindowPointwiseLink65`)
  is glued by `UniformGluing68` for the fixed `(n, ε)`; degree
  bound and window-good pointwise correctness carry through
  unchanged. This is the whole of the claimed upgrade; the
  remaining analytic strength is exactly `UniformGluing68`.
- (products/compositions preserved, discharged):
  `composed_degree68` (explicit `2*(2n) + 2n` via Mint67),
  `composed_correct68` (Mint66's window panel), `product_degree68`
  (same `D` on the product family, via Mint63), and
  `product_preserved68` (product-space error additivity, via
  Mint66 `product_pointwise66`). Under the conditional upgrade
  these apply verbatim to the uniform family.
- (error additivity, discharged): `pointwise_to_good_allx68`
  (Mint67 `filter_to_good_allx67`: the per-`(j,x)` field ⇒
  per-bit `≥ 1 − ε` good fraction) and `uniform_to_good_allx68`
  (Mint67 `uniform_to_good_allx67`: the uniform form ⇒ the uniform
  `∀ x` good-fraction claim).
- (Mint48/Mint54 reuse): `binomDetOne68` (Mint67 `binomDetOne67`,
  unconditional `AW15_BinomDetOne`), `interpEngine68` (Mint67
  `interpEngine67`, unconditional `Mint46.AW15_InterpEngine`), and
  `synthesis_threading68` (Mint67 `synthesis_threading67`: Mint32's
  corrected CAPP from Mint54 `AW15_AssemblyThreading`).
  `mint68_verdict` is content-carrying (stability + conditional
  upgrade + uniform error additivity), not `True`.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-68 -Command "cd lean; lake env lean -R .
  FrontierB3bMint68.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-68 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: the full import chain for this file
  (`FrontierB3bShadow` → `MintA` → `MintB` → `Mint` →
  Mint25–Mint39, Mint42–Mint55, Mint57–Mint59, Mint63, Mint65–Mint67)
  was already built (`.lake/build/lib/lean/*.olean`, incl.
  `FrontierB3bMint67.olean`); no dependency rebuild was needed.
  Files outside the chain (incl. the sister-modified
  `FrontierB3bMint41.lean`, Mint56/60/61/62/64) were not built or
  edited. Only in-repo Mint oleans + Mathlib; no cslib-frontier
  import by this file.
- `#print axioms` (15 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.
- No `.olean` committed (build artifacts alongside sources).

## Pathmap addendum

- Tier B open-field list (updated): mint_68 discharges the
  sampled-weight stability of the window-filter restriction
  uniformly across the family (`≥ 1 − ε/2` window-good fraction for
  every `x`, two outside tails `≤ ε/2`), the conditional
  pointwise→uniform upgrade, preservation of products and
  compositions (degree + error additivity), and the Mint48/Mint54
  chain binding. The remaining open step is the family-choice swap
  itself: `Mint68.UniformGluing68` (target uniform form
  `Mint68.UniformWindowFilter68`). `AW15_InterpEngine` **closed**
  (mint_48, re-exported mint_67–68), `AW15_SamplingConcentration`
  **closed for all `n`** (mint_57), threading induction
  **discharged** (mint_57), one-step reductions **discharged**
  (mint_59), product encoding + selector panel + link reduction
  **discharged** (mint_63), sampled-window analytic tail
  **discharged** (mint_65), every reduction around the pointwise
  window link **discharged** (mint_66), window-filter restriction
  reductions + degree accounting **discharged** (mint_67),
  sampled-weight stability + conditional uniform upgrade
  **discharged** (mint_68).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint68.UniformGluing68`
   (the uniform gluing step — per-`(j,x)` pointwise presentation
   ⇒ one family fixed before `x`; target uniform form
   `Mint68.UniformWindowFilter68`) plus Mint57's
   `AW15_AssemblyThreading_core` full form (`Dfun` recurrence + base
   families; interp engine closed in mint_48, sampling concentration
   closed for all `n` in mint_57, threading induction discharged in
   mint_57, one-step reductions discharged in mint_59, product
   encoding + selector panel discharged in mint_63, sampled-window
   analytic tail discharged in mint_65, every reduction around the
   pointwise window link discharged in mint_66, window-filter
   restriction reductions + degree accounting discharged in mint_67,
   sampled-weight stability + conditional uniform upgrade discharged
   in mint_68). Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
