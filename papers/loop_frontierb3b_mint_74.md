# Loop frontierb3b_mint_74: `ComposedPointwise73` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint73's named field
`ComposedPointwise73` (the product-coin composed-gate pointwise
correctness, the last AW-side derivation step; Mint73's isolation
of `Mint72.OneStep72`, the AW15 §3 one-step recursive composed
family: sample + NEAR + interpolated per-bit gates, threaded
pointwise over the whole cube). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ProductCoin74`

`lean/FrontierB3bMint74.lean` (`FrontierB3bMint.Mint74`; imports
`FrontierB3bMint73`, `FrontierB3bMint54`, `FrontierB3bMint59`; kernel
`EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`, `choice`
(`Classical.choice`), `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- The composed gate exhibited. `ComposedGate74 A B G :=
  gateMul (nearGate A B) G` (the selector panel times the
  interpolator) with evaluation `near·G` (`composedGate_eval74`),
  degree `≤ 2D + r` (`composedGate_degree74`, Mint73
  `compDegree73` by application), selector firing
  (`near_fires74`, Mint73 `near_one73` by application), and exact
  interpolator existence on the window (`interp_value74`, Mint73
  `interp_apply73` by application).
- The per-step correctness derivation. `perStep_correct74`:
  `NEAR = 1` plus an exact interpolator value makes the composed
  gate compute that value (`1 · t = t`), discharged.
- The product-coin field, split. `ProductCoin74 Dfun` states the
  shared family `P` in exhibited form `P r j = ComposedGate74
  (A r j) (B r j) (G r j)`: balanced sample map `σOf` (bad
  `≤ ε/4`), selector/interpolator degree budgets, the composed
  degree `≤ Dfun n ε`, and per-`(j, x)` a subfamily-good set
  `B` (bad `≤ ε/4`) with two analytic conjuncts — (1) the
  selector band (on (not sampled-bad) `∧ B`: `A r j = 0`,
  `B r j = 1`) and (2) the interpolator reading (on the same
  good coins: `G r j = thrBit j x`). These two conjuncts carry
  all the remaining analytic content and are discharged
  nowhere. Note: Mint73's `SampleBad73` is one-sided (lower
  tail only); the band's upper side is not a sampling-window
  consequence and is folded into the selector-band conjunct.
- The reductions, all discharged by application.
  `composedPointwise73_of_productCoin74`: `ProductCoin74 →
  Mint73.ComposedPointwise73` (via `perStep_correct74` and
  `near_fires74`); `onestep72_of_productCoin74`: `ProductCoin74
  → Mint72.OneStep72` (via Mint73 `onestep73_of_composed73`);
  three-term error additivity `oneStep_error74`
  (`ε/4 + ε/4 + 0 ≤ ε/2 < ε`) plus `union_bound74`,
  `good_fraction74`, `two_layer_error74`, `geom_tail74`
  (Mint73 by application); degree budget
  `degree_budget74_of_construction` (Mint73 by application).
- The Mint54 chain (error additivity into Mint54), by
  application: `construction74_of_parts` (recurrence + base +
  base families + `ProductCoin74` reassemble
  `SharpProbabilisticConstruction72` via Mint72
  `construction72_of_parts`), then `recursive74_of_productCoin74`,
  `sharp74_of_productCoin74`, `assembly74_of_productCoin74`
  (Mint42 whole-cube assembly), `tilde74_of_productCoin74`
  (Mint27 Tilde), `synthesis74_of_productCoin74` (Mint32
  corrected CAPP, Mint72 via Mint54).

**Scope note.** The two analytic conjuncts of `ProductCoin74`
(selector band inclusion and interpolator threshold reading —
the AW15 §3 pointwise calculation that on good coins the
sampled weight sits in the NEAR band and the interpolator
recovers the threshold bit) are not proved in this loop; they
are the named field's content. What is proved is that the
composed gate is exhibited with its evaluation, degree, and
conditional correctness discharged, that the product-coin
field with its two named conjuncts implies Mint73's field
(and hence `OneStep72`), and that the whole Mint42 / CAPP
wiring closes around it.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-74 -Command "cd lean; lake env lean -R .
  FrontierB3bMint74.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-74 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint73.olean` was missing and was
  built first with the same wrapper command plus
  `-o .lake/build/lib/lean/FrontierB3bMint73.olean` (`EXIT=0`).
  Sister files were not built or edited, and no `.olean` is
  committed.
- `#print axioms` (15 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_74 **attempts**
  `ComposedPointwise73` (mint_73's isolation of `Mint72.OneStep72`,
  the AW15 §3 one-step composed family) and exhibits the
  composed gate and splits its remaining analytic content into
  the single named field `ProductCoin74` with two conjuncts:
  the selector band (sampled weight in the NEAR band on good
  coins) and the interpolator reading (threshold bit on good
  coins). Discharged around it: composed-gate evaluation /
  degree / conditional correctness (`composedGate_*74`,
  `perStep_correct74`), the one-sided sampling window
  (`sampleWindow74`, all `n`, no divisibility), the
  two-step reduction `ProductCoin74 → ComposedPointwise73 →
  OneStep72` (`composedPointwise73_of_productCoin74`,
  `onestep72_of_productCoin74`), three-term error additivity
  (`oneStep_error74`), degree/error budget threading
  (`degree_budget74_of_construction`, `geom_tail74`,
  `two_layer_error74`), and Mint54's chain into Mint42's
  whole-cube assembly / Mint27 Tilde / Mint32 corrected CAPP
  by application (`construction74_of_parts`,
  `assembly74_of_productCoin74`,
  `synthesis74_of_productCoin74`), compatible with mint_70's
  exact-degree-`n` refutation boundary. `AW15_InterpEngine`
  **closed** (mint_48), `AW15_SamplingConcentration` **closed
  for all `n`** (mint_57), threading induction **discharged**
  (mint_57), one-step reductions **discharged** (mint_59),
  product encoding + selector panel + link reduction
  **discharged** (mint_63), sampled-window analytic tail
  **discharged** (mint_65), every reduction around the pointwise
  window link **discharged** (mint_66), window-filter
  restriction reductions + degree accounting **discharged**
  (mint_67), sampled-weight stability + conditional uniform
  upgrade **discharged** (mint_68), uniform gluing (degree `n`)
  **discharged** (mint_69), exact-route `√`-budget **refuted**
  (mint_70), probabilistic sharp form **reduced to one named
  field** (mint_71), one-step clause **isolated with
  application + two-step threading discharged** (mint_72),
  composed pointwise link **isolated with sampling window
  discharged and union-bound reduction discharged** (mint_73),
  composed gate **exhibited with evaluation / degree /
  conditional correctness discharged, analytic content split
  into selector band + interpolator reading, Mint54 chain
  threaded** (mint_74). Covering route refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint74.ProductCoin74` (= Mint73's `ComposedPointwise73` =
   Mint72's `OneStep72` = Mint71's `SharpProbabilisticConstruction71`
   = Mint57's `AW15_AssemblyThreading_core`, the AW15 §3
   one-step composed family with error `δ+δ/4+⋯ ≤ (4/3)δ` and
   degree recurrence `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) +
   C·√(n·(L+30))` closing to `O(√(m ln 1/ε))` in its corrected
   probabilistic form, `Mint70.CorrectedBudget70`). The exact
   `√`-budget strengthening is **refuted** (mint_70); the
   probabilistic `√`-budget is **reduced to the single named
   product-coin field with two analytic conjuncts** (mint_74):
   the selector band and the interpolator reading. Sampling
   window, NEAR + interpolation, composed-gate verification,
   union-bound reduction, degree/error budget threading, and
   the `10 ∣ n` removal are discharged around it. Covering
   route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
