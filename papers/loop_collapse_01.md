# WATSON loop collapse_01 - RichPad verdicts for product and weighted both-clocks

QUESTION: Do linear-both clocks (natural s+x+1, weighted s+2x and
2s+x) and product-type clocks (s*(x+1), and the variant s*x) unify
under the padded-pump richness characterization RichPad
(loop_richness_01), or do they split? Effect terms: if every
both-clock fails RichPad by the same size-excess mechanism, the
RichPad side of slots 4 and 5 in clock_grouping_coverage.md is one
class (the not-RichPad both-clocks). If some both-clock satisfies
RichPad, the linear family or the product family splits and the
minimum covering set grows. Convention stated: clockProd is
s*(x+1) as in CombinedClockShadow; the s*x variant is tested
separately and is degenerate (clock 0) at input 0.

DOMAIN CENSUS (per object, never averaged):
- D1 product clock s*(x+1): actor padded pumps at the minimal pair
  (zero, 0), clock value 1; currency RichPad; anchor
  `not_richPad_clockProd` (kernel, this loop).
- D2 product variant s*x: actor padded pumps at (zero, 1), clock
  value 1 (input 0 excluded by the 1 <= kappa guard); anchor
  `not_richPad_clockProd0` (kernel, this loop).
- D3 weighted linear s+2x: actor padded pumps at (zero, 0), clock
  value 1; anchor `not_richPad_clockLinS2X` (kernel, this loop).
- D4 weighted linear 2s+x: actor padded pumps at (zero, 0), clock
  value 2; anchor `not_richPad_clockLin2SX` (kernel, this loop).
- D5 natural clock s+x+1: replay of the RichnessShadow verdict at
  (zero, 0), clock value 2, q' = 5; anchor `not_richPad_clockNat`
  (kernel, this loop; same proof as RichnessShadow).
- D6 product pump capacity: actors padded pumps and the
  rfind'-wrapped pump at input 0; currency empty attainment at every
  clock value K; anchors `prod_pump_range_odd`,
  `prod_pump_range_even`, `prod_pump_capacity` (kernel, this loop).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_richness_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/RichnessShadow.lean` (read in full, READ ONLY): RichPad
  definition, padPair size lemma (size grows by 2 per padding step,
  so padded-pump sizes for fixed q' form the odd arithmetic
  progression 2q'+1, 2q'+3, ...), and the natural/size/2^size
  refutations. Prediction from that file: every clock that is at
  least its code size fails RichPad at the minimal pair already at
  q' = 1, because a padded pump then has size at least 3 while the
  minimal clock values of the both-clocks are 1 or 2. Corroborated
  exactly: all five refutations D1-D5 go through at the minimal
  pair, with no parity or primality argument needed (the
  prime-value factorization route suggested in the brief is
  sufficient but not necessary; size excess alone refutes).
- `lean/CombinedClockShadow.lean` (read in full, cited not
  imported): clockProd definition s*(x+1), pump ranges, and the
  proved gap points (4,4) and (5,4) with `clockProd_not_attainable`.
  Prediction: pump capacity at odd K is the full interval
  [0, (K-1)/2] via size-K padding at input 0. Corroborated and
  extended here to every K (`prod_pump_capacity`): even K uses the
  rfind'-wrapped pump (size 2q'+2, empty output 0, `pump_empty_zero`
  and `rfindpump_tmCost`), so the empty spectrum under clockProd
  contains [0, floor((K-1)/2)] at every K >= 1.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- RichPad FAILS for every both-clock tested (kernel):
  clockProd s*(x+1) (`not_richPad_clockProd`, axioms propext +
  Quot.sound), clockProd0 s*x (`not_richPad_clockProd0`), weighted
  s+2x (`not_richPad_clockLinS2X`), weighted 2s+x
  (`not_richPad_clockLin2SX`), and natural s+x+1 replayed
  (`not_richPad_clockNat`, same proof as RichnessShadow). The
  weighted sums do NOT split from the natural clock on RichPad,
  and the product clock does NOT satisfy RichPad either. On the
  RichPad characterization, linear-both and product-both are the
  same side: both are not-RichPad, by the same size-excess
  mechanism (padded-pump size at least 2q'+1 exceeds the small
  minimal clock value; each of these clocks is at least its code
  size whenever its value is positive).
- Product empty pump capacity (kernel): every q' with 2q'+1 <= K
  is empty-attained at clockProd value K, for every K >= 1
  (`prod_pump_capacity`). This is a lower bound on the empty
  spectrum only; it is not an empty maximum (prec/rfind towers at
  input 0 attain more, loop_collapse_02).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0 sorryAx.
  Axioms: standard trio on the RichPad refutations and pump ranges
  except the three disclosed `native_decide` oracle witnesses of
  loop_collapse_02, which carry Lean.ofReduceBool. No other
  native_decide. Design/shadow only: no filler existence claimed,
  no P=NP or P!=NP claim, no circuit lower bound. SlotIIAtom and
  docs not edited.

REMAINING: RichPad failure is necessary-side evidence only
(RichPad implies attainability, richness_01; the converse is not
proved in general). Whether the not-RichPad both-clocks share one
attainability mechanism (gap persistence) or differ there is the
subject of loop_collapse_02. TM2 and consumed richness forms
remain as named in loop_richness_02.

Closures searched: RichPad status of clockProd, clockProd0,
clockLinS2X, clockLin2SX, clockNat; product pump capacity at all K.
Not searched: any other product-type clock form (e.g. s*(x+1)+c
shifts, s^2*(x+1)), TM2-grade or consumed-grade richness forms.
