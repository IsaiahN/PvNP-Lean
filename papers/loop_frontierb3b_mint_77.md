# Loop frontierb3b_mint_77: `ProductCoin76` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint76's named
field `ProductCoin76` (exact-cover coin map + selector band +
window positioning: Mint76 discharged the change-of-measure
transfer — filter-card multiplication under balance, exact
fraction preservation under an exact `K`-cover — and the
transferred two-sided windows, leaving the exact-cover coin map
itself, the selector gates, and the window positioning as the
residue). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ProductCoin77`

`lean/FrontierB3bMint77.lean` (`FrontierB3bMint.Mint77`; imports
`FrontierB3bMint76`, `FrontierB3bMint48`; kernel `EXIT=0`,
0 `sorryAx`, trio axioms only: `propext`, `choice`
(`Classical.choice`), `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- The EXACT-COVER COIN MAP, canonically. The canonical sample
  space carries an exact `1`-cover: `canonicalOf77 n` is the
  inverse of `finFunctionFinEquiv`, enumerating `Fin s → Fin n`
  by `Fin (n^s)`, and every fiber is the singleton
  `{finFunctionFinEquiv τ}` (`canonical_cover77`). Hence an
  exact-cover coin map EXISTS for every `10 ≤ n`
  (`cover_exists77`, with `Rr = n^s`, `K = 1`), and an exact
  cover is balanced (`balanced_of_cover77`, Mint76 by
  application).
- The `K`-COVER EQUIVALENCE. Any two exact covers give the same
  bad fraction for every predicate (`cover_fraction_eq77`):
  both fractions equal the canonical fraction by Mint76's
  `fraction_preserved76` (`fraction_preserved77` re-exported;
  the `K`-cover equality `card_filter_map_eq76` makes the coin
  map's identity irrelevant at the fraction level). The
  canonical cover's transferred band-bad fraction is `≤ ε/2`
  (`canonical_band77`, Mint76 `band_fraction76` at the canonical
  cover).
- The SELECTOR BAND + INTERPOLATOR through the product coins
  (Mint74 by application): on `A = 0, B = 1` coins the NEAR
  selector fires (`selector_fires77`, Mint74 `near_fires74`)
  and the composed gate passes the interpolator value through
  exactly (`composed_correct77`, Mint74 `perStep_correct74`) —
  applicable coin-wise through any product coin map.
- The WINDOW POSITIONING (conditional, Mint75/48 by
  application): two-sided-good means the sampled mean is in the
  open band (`band_good77_imp77`, Mint75 `bandGood75_imp75`),
  hence the sampled weight lies in the positioned window
  `(w/n − δ)·s < sw < (w/n + δ)·s` at the sample scale
  (`window_position77`); Mint48's interpolation reads `thrBit`
  on every positioned window (`WindowContains77`,
  `interp_read_positioned77`, Mint76 `interp_read76`). The
  positioning itself — a per-coin window `(k, r)` containing
  the true weight, realized by the `A, B, G` families — is
  named in the field below.
- The product-coin field, restated with the cover discharged.
  `ProductCoin77 Dfun` fixes the coin map to the canonical
  identity `1`-cover `canonicalOf77` (cover no longer a
  conjunct), keeping degree budgets, subfamily-bad `≤ ε/8`,
  the selector-band clause on two-sided-good ∧ B coins, and
  the interpolator-reading clause on the same coins (window
  positioning included).
- The reductions, all discharged.
  `productCoin76_of_productCoin77`: `ProductCoin77 →
  ProductCoin76` by the canonical cover (`canonical_cover77`);
  `onestep72_of_productCoin77`: `ProductCoin77 →
  Mint72.OneStep72` via Mint76 `onestep72_of_productCoin76`
  (band `ε/2` + subfamily `ε/8 = 5ε/8 ≤ ε`);
  `band_error77` (`ε/2 + ε/8 ≤ ε`, `ε/8 + ε/8 ≤ ε/4`,
  `ε/4 + ε/4 ≤ ε/2`); `union_bound77`, `good_fraction77`,
  `geom_tail77`, `two_layer_error77`,
  `degree_budget77_of_construction` (Mint73 by application).
- The Mint54 chain (error additivity into Mint54), by
  application: `construction77_of_parts` (recurrence + base +
  base families + `ProductCoin77` reassemble
  `SharpProbabilisticConstruction72` via Mint76
  `construction76_of_parts`), then `recursive77_of_productCoin77`,
  `sharp77_of_productCoin77`, `assembly77_of_productCoin77`
  (Mint42 whole-cube assembly), `tilde77_of_productCoin77`
  (Mint27 Tilde), `synthesis77_of_productCoin77` (Mint32
  corrected CAPP, Mint76 via Mint54).

**Scope note.** The named field `ProductCoin77` carries what is
left: the recursive selector gates `A`, `B` and interpolators
`G` on the canonical cover satisfying the selector-band and
reading clauses — i.e. the selector band itself and the window
positioning that turns `interp_read_positioned77` into the
per-coin reading. What is proved is that the exact-cover coin
map exists canonically and that all exact covers are
fraction-equivalent (Mint76's `K`-cover ⇒ fraction
preservation), that the composed-gate verification applies
through the product coins, that the window positioning holds
at the sample scale on two-sided-good coins, and that the
whole reduction `ProductCoin77 → ProductCoin76 → OneStep72` is
by application.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-77 -Command "cd lean; lake env lean -R .
  FrontierB3bMint77.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-77 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint76.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o .lake/build/lib/lean/FrontierB3bMint76.olean`);
  `FrontierB3bMint75.olean` and the rest of the chain were
  already present. Sister files were not built or edited, and
  no `.olean` is committed.
- `#print axioms` (20 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_77 **attempts**
  `ProductCoin76` (mint_76's exact-cover coin map + selector
  band + window positioning, the last AW-side named step) and
  discharges the exact-cover coin-map component: the canonical
  sample space carries an exact identity `1`-cover
  (`canonical_cover77`, `cover_exists77`), every exact cover is
  fraction-equivalent to the canonical one (`cover_fraction_eq77`,
  Mint76 `fraction_preserved76` — the `K`-cover ⇒ fraction
  preservation), and the canonical cover's band transfers at
  `ε/2` (`canonical_band77`). The selector band and the
  interpolator are applied through the product coins
  (`selector_fires77`, `composed_correct77`, Mint74) and the
  window positioning is discharged at the sample scale on
  two-sided-good coins (`window_position77`,
  `interp_read_positioned77`). The remainder is the single
  named field `ProductCoin77` (selector band + interpolator
  gates on the canonical cover + window positioning, with the
  cover discharged), reducing via `ProductCoin76` to
  `OneStep72` with error `ε/2 + ε/8 ≤ ε`
  (`onestep72_of_productCoin77`), and the Mint54 chain is
  threaded by application (`construction77_of_parts`,
  `assembly77_of_productCoin77`, `synthesis77_of_productCoin77`),
  compatible with mint_70's exact-degree-`n` refutation
  boundary. `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` **closed for all `n`** (mint_57),
  threading induction **discharged** (mint_57), one-step
  reductions **discharged** (mint_59), product encoding +
  selector panel + link reduction **discharged** (mint_63),
  sampled-window analytic tail **discharged** (mint_65), every
  reduction around the pointwise window link **discharged**
  (mint_66), window-filter restriction reductions + degree
  accounting **discharged** (mint_67), sampled-weight stability
  + conditional uniform upgrade **discharged** (mint_68),
  uniform gluing (degree `n`) **discharged** (mint_69),
  exact-route `√`-budget **refuted** (mint_70), probabilistic
  sharp form **reduced to one named field** (mint_71), one-step
  clause **isolated with application + two-step threading
  discharged** (mint_72), composed pointwise link **isolated
  with sampling window discharged and union-bound reduction
  discharged** (mint_73), composed gate **exhibited with
  evaluation / degree / conditional correctness discharged,
  analytic content split into selector band + interpolator
  reading, Mint54 chain threaded** (mint_74), both analytic
  tails **discharged** (upper by complementation) + interpolator
  reading on a positioned window **discharged** (mint_75),
  two-sided tails **transferred** to arbitrary balanced coin
  maps with exact fraction preservation under covers (mint_76),
  exact-cover coin map **discharged canonically** with the
  `K`-cover fraction equivalence (mint_77). Covering route
  refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint77.ProductCoin77` (= Mint76's `ProductCoin76` =
   Mint75's `ProductCoin75` = Mint74's `ProductCoin74` =
   Mint73's `ComposedPointwise73` = Mint72's `OneStep72` =
   Mint71's `SharpProbabilisticConstruction71` =
   Mint57's `AW15_AssemblyThreading_core`, the AW15 §3 one-step
   composed family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget
   strengthening is **refuted** (mint_70); the probabilistic
   `√`-budget is **reduced to the single named canonical-cover
   product-coin field** (mint_77): the selector band (recursive
   `A`, `B`), the interpolator gates `G`, and the window
   positioning on the canonical identity cover. The exact-cover
   coin map (existence + `K`-cover fraction equivalence), both
   sampling tails (canonical and transferred), the fraction
   preservation, the interpolator reading on a positioned
   window, the composed-gate verification, union-bound
   reduction, degree/error budget threading, and the `10 ∣ n`
   removal are discharged around it. Covering route refuted
   (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
