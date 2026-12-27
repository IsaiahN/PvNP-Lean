# Loop frontierb3b_mint_76: `ProductCoin75` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint75's named
field `ProductCoin75` (the balanced two-sided coin map transfer:
Mint75 discharged the canonical two-sided tails, the selector
band form, and the window-conditioned interpolator reading, and
left the balancedness bookkeeping — transferring the canonical
tails onto an arbitrary queried coin map
`σOf : Fin Rr → (Fin s → Fin n)`). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ProductCoin76`

`lean/FrontierB3bMint76.lean` (`FrontierB3bMint.Mint76`; imports
`FrontierB3bMint75`, `FrontierB3bMint48`; kernel `EXIT=0`,
0 `sorryAx`, trio axioms only: `propext`, `choice`
(`Classical.choice`), `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- The FILTER-CARD MULTIPLICATION (the change-of-measure core).
  For the fiber decomposition over the canonical sample space,
  `∑_r 1 = ∑_τ ∑_{r : σOf r = τ} 1` (`Finset.sum_fiberwise_of_maps_to`),
  the bad-filter card over `Fin Rr` is at most `K` times the
  canonical bad-filter card for a `K`-balanced coin map
  (`Balanced76`: every fiber has card `≤ K`;
  `card_filter_map_le76`), and exactly `K` times for an exact
  `K`-cover (`ExactCover76`: every fiber has card exactly `K`;
  `card_filter_map_eq76`) — Mint73's product-coin encoding
  pattern.
- FRACTION PRESERVATION under change-of-measure. Under an exact
  `K`-cover, `Rr = K · n^s` (`Rr_eq_cover76`, summing the fibers
  with `P = True`) and the bad fraction over `Fin Rr` EQUALS the
  canonical bad fraction (`fraction_preserved76`); under
  `K`-balance with `K · n^s ≤ Rr` the bad fraction is at most
  the canonical bound (`balanced_fraction76`).
- The TRANSFERRED TWO-SIDED WINDOWS: upper-bad fraction `≤ ε/4`,
  sampled-bad fraction `≤ ε/4`, band-bad fraction `≤ ε/2` over
  an arbitrary exact-cover `σOf` (`upper_fraction76`,
  `lower_fraction76`, `band_fraction76`) — Mint75's canonical
  windows (`upperWindow75`, `bandWindow75`) transported through
  `fraction_preserved76`. The canonical windows themselves are
  re-exported (`upperWindow76`, `lowerWindow76`, `bandWindow76`).
- The SELECTOR BAND (Mint74 by application): the NEAR selector
  fires on `A = 0, B = 1` (`selector_fires76`) and the composed
  gate `ComposedGate74` passes the interpolator value through
  exactly (`perStep76`).
- The WINDOW POSITIONING (conditional, Mint75 by application):
  two-sided-good means the sampled mean is in the open band
  (`band_good76_imp76`, Mint75 `bandGood75_imp75`) and Mint48's
  interpolation reads `thrBit` on every positioned window
  (`interp_read76`, Mint75 `interp_read75`). The positioning
  itself (per-`r` window containing the true weight) is named
  in the field below.
- The product-coin field, restated with the transfer discharged.
  `ProductCoin76 Dfun` keeps Mint75's exhibited composed gate,
  degree budgets, the two-sided band, and the per-`(j, x)`
  structure, but replaces the balanced-fraction conjuncts with
  the exact cover (`ExactCover76 σOf K` — the transferred tails
  are discharged above), keeping subfamily-bad `≤ ε/8`, the
  selector-band clause on two-sided-good ∧ B coins, and the
  interpolator-reading clause (window positioning included).
  Note: the canonical tails are `ε/4` each, so Mint75's
  `ε/8 + ε/8` subfamily fold-in is replaced by a direct
  `ε/2 + ε/8 = 5ε/8 ≤ ε` accounting below.
- The reductions, all discharged.
  `onestep72_of_productCoin76`: `ProductCoin76 →
  Mint72.OneStep72` directly (transferred band `≤ ε/2` +
  subfamily `≤ ε/8` give good fraction `≥ 1 − 5ε/8 ≥ 1 − ε`
  by Mint73's `good_fraction73` pattern; band + reading
  clauses feed Mint74's `perStep_correct74` / `near_fires74`);
  `band_error76` (`ε/2 + ε/8 ≤ ε`, `ε/8 + ε/8 ≤ ε/4`,
  `ε/4 + ε/4 ≤ ε/2`); `union_bound76`, `good_fraction76`,
  `geom_tail76`, `two_layer_error76`,
  `degree_budget76_of_construction` (Mint73 by application).
- The Mint54 chain (error additivity into Mint54), by
  application: `construction76_of_parts` (recurrence + base +
  base families + `ProductCoin76` reassemble
  `SharpProbabilisticConstruction72` via Mint72
  `construction72_of_parts`), then `recursive76_of_productCoin76`,
  `sharp76_of_productCoin76`, `assembly76_of_productCoin76`
  (Mint42 whole-cube assembly), `tilde76_of_productCoin76`
  (Mint27 Tilde), `synthesis76_of_productCoin76` (Mint32
  corrected CAPP, Mint72 via Mint54).

**Scope note.** The named field `ProductCoin76` carries what is
left: the existence of an exact-cover coin map endowed with
the recursive selector gates `A`, `B` and interpolators `G`
satisfying the band and reading clauses — i.e. the queried
coin map built as an exact cover of the canonical sample
space, the selector band itself, and the window positioning
that turns `interp_read76` into the per-coin reading. What is
proved is that the two-sided tails transfer between the
canonical and product coin distributions under balance (with
exact fraction preservation for covers), that the composed-gate
verification and the Mint54 wiring close around it, and that
the whole reduction `ProductCoin76 → OneStep72` is by
application.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-76 -Command "cd lean; lake env lean -R .
  FrontierB3bMint76.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-76 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint75.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o .lake/build/lib/lean/FrontierB3bMint75.olean`);
  `FrontierB3bMint74.olean` and the rest of the chain were
  already present. Sister files were not built or edited, and
  no `.olean` is committed.
- `#print axioms` (25 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_76 **attempts**
  `ProductCoin75` (mint_75's balanced two-sided coin map: the
  last AW-side step after the two-sided band and the
  interpolated reading were discharged) and discharges the
  coin-distribution change-of-measure: filter-card
  multiplication under balance (`card_filter_map_le76`) and
  exact fraction preservation under an exact cover
  (`fraction_preserved76`, `Rr = K · n^s`), so the canonical
  upper/lower/band tails transfer to arbitrary balanced
  `σOf` (`upper_fraction76`, `lower_fraction76`,
  `band_fraction76` at `ε/4`, `ε/4`, `ε/2`). The remainder is
  the single named field `ProductCoin76` (exact-cover coin
  map + selector band + window positioning), reducing
  directly to `OneStep72` with error `ε/2 + ε/8 ≤ ε`
  (`onestep72_of_productCoin76`), and the Mint54 chain is
  threaded by application (`construction76_of_parts`,
  `assembly76_of_productCoin76`,
  `synthesis76_of_productCoin76`), compatible with mint_70's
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
  positioned window **discharged** (mint_75), two-sided tails
  **transferred** to arbitrary balanced coin maps with exact
  fraction preservation under covers (mint_76). Covering route
  refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint76.ProductCoin76` (= Mint75's `ProductCoin75` =
   Mint74's `ProductCoin74` = Mint73's `ComposedPointwise73` =
   Mint72's `OneStep72` = Mint71's `SharpProbabilisticConstruction71`
   = Mint57's `AW15_AssemblyThreading_core`, the AW15 §3 one-step
   composed family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget
   strengthening is **refuted** (mint_70); the probabilistic
   `√`-budget is **reduced to the single named exact-cover
   product-coin field** (mint_76): exact-cover coin map,
   selector band (recursive `A`, `B`), and window positioning.
   Both sampling tails (canonical and transferred), the
   fraction preservation, the interpolator reading on a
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
