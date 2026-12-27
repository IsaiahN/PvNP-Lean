# Loop frontierb3b_mint_78: `ProductCoin77` attack (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint77's named
field `ProductCoin77` (the canonical-cover product coin with the
selector gates `A, B`, the interpolators `G`, and the window
positioning on the discharged canonical cover: Mint77 discharged
the exact-cover coin map canonically and the `K`-cover fraction
equivalence, leaving the composed gate at the sharp budget and
the window-positioning transport). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `ProductCoin78`

`lean/FrontierB3bMint78.lean` (`FrontierB3bMint.Mint78`; imports
`FrontierB3bMint77`, `FrontierB3bMint63`, `FrontierB3bMint48`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`choice` (`Classical.choice`), `Quot.sound`; 0 errors,
0 warnings).

**What was discharged.**

- The CANONICAL COVER + FRACTION PRESERVATION (Mint77 / Mint76
  by application): `canonicalOf77` is an exact `1`-cover
  (`canonical_cover78`), an exact-cover coin map exists
  (`cover_exists78`), every exact cover is fraction-equivalent
  (`cover_fraction_eq78` / `fraction_preserved78`, Mint76's
  `K`-cover equality `card_filter_map_eq76`), and the canonical
  cover's band transfers at `ε/2` (`canonical_band78`).
- The INTERPOLATOR ENGINE (Mint48 by application):
  `AW15_BinomDetOne` (`binomDetOne78`) and `AW15_InterpEngine`
  (`interpEngine78`), with Mint63's `interp_thr63`
  (`interp_thr63_78`).
- The SELECTOR PANEL, BOTH ORIENTATIONS: the composed gate
  `ComposedGate74 A B G = NEAR(A,B)·G` evaluates as
  `NEAR(eval)·G(eval)` (`composed_eval78`) with degree
  `≤ 2D + r` (`composed_degree78`); orientation 1 (`A = 0`,
  `B = t`, `G = 1`: NEAR selects `B` by Mint59
  `near_selects_B59`) is discharged (`selector_mul_thr78`, Mint63
  `selector_mul_thr63`); orientation 2 (`A = 0`, `B = 1`,
  `G = t`: Mint74 `perStep_correct74`) is discharged
  (`selector_window78`, Mint77 `composed_correct77`); the full
  combined panel is discharged (`compCorrect78`, Mint63
  `composed_correct63`). Mint63's product-coin fraction
  preservation is re-exported (`prod_fraction_fst78`).
- The WINDOW POSITIONING, TRANSPORTED TO THE SAMPLED-WEIGHT
  WINDOW STEP (conditional, Mint75/77 by application):
  two-sided-good means the sampled mean is in the open band
  (`band_good78`), hence the sampled weight lies in the
  positioned window at the sample scale (`window_position78`);
  transported back to the sampled-weight window, the true
  weight lies in `((sw/s) − δ)·n < w < ((sw/s) + δ)·n` with
  `δ = (√10·√(ln 1/ε))/√n` (`weight_in_window78`). On such a
  positioned window Mint48's interpolation reads `thrBit` with
  degree `< r` (`interp_read_positioned78`), and with the
  selector band the composed gate reads `thrBit`
  (`positioned_correct78`). A positioned window exists trivially
  at radius `n+1` (`window_all78`, with `weight ≤ n` at
  `weight_le78`); the SHARP sizing (`r ≤ Dfun n ε`) is the
  named residue below.
- The product-coin field, restated with explicit windows.
  `ProductCoin78 Dfun` keeps Mint77's canonical cover, degree
  budgets, subfamily-bad `≤ ε/8`, selector-band clause, and
  interpolator-reading clause, and adds explicit per-coin
  positioned windows `(kOf, rOf)` with sizing
  `0 < rOf ≤ Dfun n ε` and `kOf + rOf ≤ n` (so an interpolator of
  degree `< rOf` is within the sharp budget, by
  `positioned_correct78`), plus per-coin window containment on
  two-sided-good ∧ B coins.
- The reductions, all discharged. `productCoin77_of_productCoin78`:
  `ProductCoin78 → ProductCoin77` (forget the windows);
  `productCoin76_of_productCoin78`,
  `onestep72_of_productCoin78` via Mint77; `band_error78`
  (`ε/2 + ε/8 ≤ ε`, `ε/8 + ε/8 ≤ ε/4`, `ε/4 + ε/4 ≤ ε/2`);
  `union_bound78`, `good_fraction78`, `geom_tail78`,
  `two_layer_error78`, `degree_budget78_of_construction`
  (Mint77 by application).
- The Mint54 chain (error additivity into Mint54), by
  application: `construction78_of_parts` (recurrence + base +
  base families + `ProductCoin78` reassemble
  `SharpProbabilisticConstruction72` via Mint77
  `construction77_of_parts`), then `recursive78_of_productCoin78`,
  `sharp78_of_productCoin78`, `assembly78_of_productCoin78`
  (Mint42 whole-cube assembly), `tilde78_of_productCoin78`
  (Mint27 Tilde), `synthesis78_of_productCoin78` (Mint32
  corrected CAPP, Mint77 via Mint54).

**Scope note.** The named field `ProductCoin78` carries what is
left: the SHARP window sizing — a per-coin window `(kOf, rOf)`
with `rOf ≤ Dfun n ε` and `kOf + rOf ≤ n` that contains the true
weight on two-sided-good ∧ B coins — together with the selector
gates `A, B` and interpolators `G` realizing it on the canonical
cover. The trivial radius-`n+1` window (`window_all78`) exceeds
the sharp budget; the exact `√`-budget strengthening is refuted
(mint_70), so the sizing must come from the probabilistic
`√`-budget. What is proved is that the composed-gate panel is
correct in both AW15 orientations at the sharp degree budget,
that the sampled-weight window transports to a true-weight
window, that the conditional interpolator reading holds on every
positioned window with the composed gate reading `thrBit`, and
that the whole reduction `ProductCoin78 → ProductCoin77 →
ProductCoin76 → OneStep72` is by application.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-78 -Command "cd lean; lake env lean -R .
  FrontierB3bMint78.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-78 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint77.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o .lake/build/lib/lean/FrontierB3bMint77.olean`);
  `FrontierB3bMint76.olean` and the rest of the chain were
  already present. Sister files were not built or edited, and
  no `.olean` is committed.
- `#print axioms` (34 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_78 **attempts**
  `ProductCoin77` (mint_77's canonical-cover product coin with
  the selector gates + interpolators + window positioning, the
  last AW-side named step) and discharges the composed-gate
  panel at the sharp budget (evaluation formula
  `NEAR(eval)·G(eval)`, degree `2D + r`, both AW15 orientations
  with the combined panel), the interpolator engine
  (`AW15_BinomDetOne` / `AW15_InterpEngine`), and the window
  positioning transported to the sampled-weight window step
  (true weight in `((sw/s) − δ)·n < w < ((sw/s) + δ)·n`, with
  the composed reading on every positioned window). The
  remainder is the single named field `ProductCoin78`
  (explicit per-coin positioned windows with sharp sizing
  `rOf ≤ Dfun n ε`, `kOf + rOf ≤ n` on the canonical cover,
  with the cover + selector band jointly discharged),
  reducing via `ProductCoin77 → ProductCoin76` to `OneStep72`
  with error `ε/2 + ε/8 ≤ ε` (`onestep72_of_productCoin78`),
  and the Mint54 chain threaded by application
  (`construction78_of_parts`, `assembly78_of_productCoin78`,
  `synthesis78_of_productCoin78`), compatible with mint_70's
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
  fraction preservation under covers (mint_76), exact-cover
  coin map **discharged canonically** with the `K`-cover
  fraction equivalence (mint_77), composed-gate panel in both
  orientations at the sharp budget + sampled-weight window
  transport **discharged** (mint_78). Covering route refuted
  (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route: reduced
   to `Mint78.ProductCoin78` (= Mint77's `ProductCoin77` =
   Mint76's `ProductCoin76` = Mint75's `ProductCoin75` =
   Mint74's `ProductCoin74` = Mint73's `ComposedPointwise73` =
   Mint72's `OneStep72` = Mint71's
   `SharpProbabilisticConstruction71` = Mint57's
   `AW15_AssemblyThreading_core`, the AW15 §3 one-step composed
   family with error `δ+δ/4+⋯ ≤ (4/3)δ` and degree recurrence
   `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(L+30))` closing to
   `O(√(m ln 1/ε))` in its corrected probabilistic form,
   `Mint70.CorrectedBudget70`). The exact `√`-budget
   strengthening is **refuted** (mint_70); the probabilistic
   `√`-budget is **reduced to the single named sharp-sizing
   field** (mint_78): explicit per-coin positioned windows with
   `rOf ≤ Dfun n ε` and `kOf + rOf ≤ n` on the canonical
   identity cover, with the selector gates `A, B` and the
   interpolators `G` realizing them. The exact-cover coin map
   (existence + `K`-cover fraction equivalence), both sampling
   tails (canonical and transferred), the fraction
   preservation, the composed gate in both panel orientations,
   the window positioning transported to the sampled-weight
   window step, the interpolator reading on a positioned
   window, the union-bound reduction, degree/error budget
   threading, and the `10 ∣ n` removal are discharged around
   it. Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
