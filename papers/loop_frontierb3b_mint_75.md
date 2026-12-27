# Loop frontierb3b_mint_75: `ProductCoin74` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint74's named
field `ProductCoin74` (the product-coin composed-gate
correctness, the last AW-side derivation step; its two analytic
conjuncts: the selector band and the interpolator reading,
with Mint73's `SampleBad73` one-sided). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ProductCoin75`

`lean/FrontierB3bMint75.lean` (`FrontierB3bMint.Mint75`; imports
`FrontierB3bMint74`, `FrontierB3bMint48`; kernel `EXIT=0`,
0 `sorryAx`, trio axioms only: `propext`, `choice`
(`Classical.choice`), `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- The UPPER TAIL (the Mint74 fold-in, discharged). With
  `complOf75 x = ¬x` (coordinate-wise), `weight (¬x) +
  weight x = n` and `sampleWeight (¬x) + sampleWeight x = s`
  (`weight_compl75`, `sampleWeight_compl75`, by `Finset.sum`
  additivity), the difference of the two inequalities shows
  `UpperBad75 n x ε σ ↔ Mint73.SampleBad73 n (¬x) ε σ`
  (`upper_iff75`): the NEAR band's upper side is Mint57's
  lower bound on the complemented input. Hence the canonical
  upper-tail window `upperWindow75` (fraction `≤ ε/4`) and
  the two-sided band window `bandWindow75` (fraction
  `≤ ε/2`, union of the two tails), both on the canonical
  sample space. The one-sided window is re-exported as
  `sampleWindow75`; `bandGood75_imp75` records that
  two-sided-good means the sampled mean is in the open band.
- The INTERPOLATOR READING (discharged, conditional on window
  coverage). `interp_read75`: Mint48's exact interpolation
  (`Mint48.interpEngine`) with the weight-threshold profile
  `c i = [j ≤ k+i]` gives a gate `G` of monomial degree `< r`
  with `G.eval (oneHotVec x) = thrBit j x` whenever
  `weight x = k + i`, since `thrBit j x` depends only on the
  weight. What remains of the reading is the window
  POSITIONING (the per-`r` window must contain the true
  weight), named in the field below.
- The product-coin field, restated with both tails.
  `ProductCoin75 Dfun` keeps Mint74's exhibited composed
  gate, degree budgets, and per-`(j, x)` structure, but with
  the two-sided band `BandBad75 = SampleBad73 ∨ UpperBad75`
  and the error split subfamily `≤ ε/8` + upper `≤ ε/8` +
  sampled-lower `≤ ε/4`. The `ε/8 + ε/8` split is exactly
  what folds the upper tail into the subfamily-good set at
  `≤ ε/4` in the reduction. Remaining of the field: the
  balanced two-sided coin map (`σOf` good on both tails over
  `Fin Rr`), the selector band (`A = 0`, `B = 1` on
  two-sided-good ∧ B coins), and the window positioning for
  the reading (`G = thrBit j x` on the same coins).
- The reductions, all discharged.
  `composedPointwise73_of_productCoin75`: `ProductCoin75 →
  Mint73.ComposedPointwise73` (upper tail folded into
  `B' = Bset ∧ ¬UpperBad`, bad fraction `≤ ε/8 + ε/8 = ε/4`
  by a direct card/union argument; band + reading clauses
  feed Mint74's `perStep_correct74` / `near_fires74`);
  `onestep72_of_productCoin75`: `ProductCoin75 → Mint72.
  OneStep72` (via Mint73 `onestep73_of_composed73`);
  `band_error75` (`ε/8 + ε/8 ≤ ε/4`, `ε/4 + ε/4 ≤ ε/2 < ε`);
  `union_bound75`, `good_fraction75`, `geom_tail75`,
  `two_layer_error75`, `degree_budget75_of_construction`
  (Mint73 by application).
- The Mint54 chain (error additivity into Mint54), by
  application: `construction75_of_parts` (recurrence + base +
  base families + `ProductCoin75` reassemble
  `SharpProbabilisticConstruction72` via Mint72
  `construction72_of_parts`), then `recursive75_of_productCoin75`,
  `sharp75_of_productCoin75`, `assembly75_of_productCoin75`
  (Mint42 whole-cube assembly), `tilde75_of_productCoin75`
  (Mint27 Tilde), `synthesis75_of_productCoin75` (Mint32
  corrected CAPP, Mint72 via Mint54).

**Scope note.** The named field `ProductCoin75` carries what
is left: a queried coin map under which BOTH sampling tails
are balanced (the canonical tails are discharged here, but
transferring them onto an arbitrary `σOf : Fin Rr → (Fin s
→ Fin n)` is the balancedness bookkeeping), the selector
band on two-sided-good coins (the recursive threshold gates
`A`, `B` themselves), and the window positioning that turns
`interp_read75` into the per-coin reading. What is proved is
that the analytic tails (both of them) and the interpolator
reading on a positioned window are discharged, that the
two-sided product-coin field with the `ε/8 + ε/8` split
implies Mint73's field (and hence `OneStep72`), and that the
whole Mint42 / CAPP wiring closes around it.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-75 -Command "cd lean; lake env lean -R .
  FrontierB3bMint75.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-75 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint74.olean` and the rest of
  the chain were already present; no dependency builds were
  needed. Sister files were not built or edited, and no
  `.olean` is committed.
- `#print axioms` (17 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_75 **attempts**
  `ProductCoin74` (mint_74's isolation of `ComposedPointwise73`
  = `Mint72.OneStep72`, the AW15 §3 one-step composed family)
  and discharges its analytic tails and its reading engine,
  splitting the remainder into the single named field
  `ProductCoin75` with the two-sided band: the upper tail is
  folded in by complementation (`upper_iff75`,
  `upperWindow75` — Mint57's lower bound on `¬x`), the
  two-sided canonical window is `≤ ε/2` (`bandWindow75`), and
  the interpolator reads `thrBit` on any positioned window
  (`interp_read75`, Mint48 with the weight-threshold
  profile). `ProductCoin75` (balanced two-sided coin map,
  selector band, window positioning) reduces to
  `ComposedPointwise73 → OneStep72` with the upper tail
  folded into the subfamily-good set at `ε/8 + ε/8 ≤ ε/4`
  (`composedPointwise73_of_productCoin75`,
  `onestep72_of_productCoin75`), and the Mint54 chain is
  threaded by application (`construction75_of_parts`,
  `assembly75_of_productCoin75`,
  `synthesis75_of_productCoin75`), compatible with mint_70's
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
  threaded** (mint_74), both analytic tails **discharged**
  (upper by complementation) + interpolator reading on a
  positioned window **discharged** (mint_75). Covering route
  refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint75.ProductCoin75` (= Mint74's `ProductCoin74` =
   Mint73's `ComposedPointwise73` = Mint72's `OneStep72` =
   Mint71's `SharpProbabilisticConstruction71` = Mint57's
   `AW15_AssemblyThreading_core`, the AW15 §3 one-step composed
   family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget
   strengthening is **refuted** (mint_70); the probabilistic
   `√`-budget is **reduced to the single named two-sided
   product-coin field** (mint_75): balanced two-sided coin map,
   selector band (recursive `A`, `B`), and window positioning.
   Both sampling tails, the interpolator reading on a
   positioned window, the composed-gate verification,
   union-bound reduction, degree/error budget threading, and
   the `10 ∣ n` removal are discharged around it. Covering
   route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
