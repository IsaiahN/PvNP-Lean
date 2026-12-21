# WATSON loop collapse_02 - product-clock attainability: spectra, coefficients, persistence UNKNOWN

QUESTION: For the product clock kappa_prod(c,x) = size(c)*(x+1),
do empty and oracle spectra differ at arbitrarily large clock
values K (gap persistence, the same mask-gadget mechanism as the
linear both-clocks), or does attainability hold above some bound
(K-derivation by saturation)? Effect terms: persistence for both
linear and product clocks would collapse slots 4 and 5 of
clock_grouping_coverage.md to one both-class (minimum 6);
persistence for one and saturation for the other would separate
them (minimum 7 stands with product named as the separator).
A spectra-only answer is UNKNOWN with the deciding lemma named.

DOMAIN CENSUS (per object, never averaged):
- D1 oracle witnesses at composite K: actors single codes at
  representations (8,1) for K=16, (6,3) for K=24, (6,5) for K=36
  under structured oracles; currency oracle reach; anchors
  `prodK16_oracleAttains` (16), `prodK24_oracleAttains` (18),
  `prodK36_oracleAttains` (26) in BothCollapseShadow.lean
  (disclosed native_decide), plus the replayed anchor
  `prodK4_oracle` (kernel decide).
- D2 exhaustive empty spectra at small representations (PL replica,
  python re-implementation of OEvalnQ validated against the known
  CombinedClockShadow witnesses (4,4), (9,2), (16,3), (25,4),
  (36,7)): actors all codes of exact size s <= 8; currency empty
  maxima at the small-s representations of K=16, 24, 36.
  At K=16: s=1 (x=15) max 1, s=2 (x=7) max 1, s=4 (x=3) max 3,
  s=8 (x=1) max 10 (exhaustive over 670955 codes of size 8).
  At K=24: s=6 (x=3) max 7, s=8 (x=2) max 13 (exhaustive).
  At K=36: s=4 (x=8) max 5, s=6 (x=5) max 11 (exhaustive).
- D3 the (K,0) representation: actors pump codes, rfind'-wrapped
  pumps, and prec/rfind towers of size up to K; currency empty
  attainment at (size K, input 0). Pump interval [0,(K-1)/2]
  attained (kernel, loop_collapse_01). Towers exceed it: the tower
  family prec succ (... (prec query query)) wrapped in
  rfind'(comp right (rfind' .)) of size 2d+7 empty-attains
  3d+11 at input 0 (PL replica: sizes 9,11,13,15,17,19 attain
  14,17,20,23,26,29), and a size-16 code built from the depth-2
  tower empty-attains 18 at (16,0) (PL replica, single code
  verified). Exhaustive size-10 codes at (K=16, x=0) reach 17
  (PL replica, 39267455 codes). Size-K codes at K=16, 24, 36 were
  NOT enumerated (count grows exponentially in K).
- D4 size-4 delta gadget family: actor rfind'(pair query query)
  at (4, m-1) for K=4m under delta-at-input and interval oracles;
  currency oracle reach vs pump capacity. Delta-at-input reach is
  exactly 4 at every tested m (1 <= m <= 20, PL replica),
  including the proved anchor at K=4. Interval-oracle (n <= D)
  reach at K=4m for m=4,9,16,25,36 is 6,8,10,12,14 (PL replica),
  growing like Theta(sqrt(K)) (steps are the m values with
  pair(a,m) <= K), while pump capacity (K-1)/2 grows linearly.
- D5 nested prec gadgets at fixed small size: actors prec/rfind
  towers of size 6 and 8 at representations (6,x) and (8,x) under
  interval/delta oracles (the D1 witnesses at K=24,36 are of this
  form). Their reach at the tested points (18 at K=24, 26 at
  K=36) exceeds the D2 small-representation empty maxima, but the
  prec guard (cg input pair(a, pair(pred,i)) must stay <= fuel)
  bounds prec iteration counts by roughly K^{1/4} per nesting of
  the pair encoding, and the rfind stop condition cannot be made
  to fire after a long run once the per-step cf output is constant
  in the step index. No parametrized family with reach exceeding
  the (K,0) empty spectrum at arbitrarily large K was found in
  this loop (PL replica search over structured oracles and size
  <= 8 codes at K up to 144 for the D4 gadget; size <= 8 codes
  with delta/interval/pair-interval oracles at K=16,24,36).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_combinedclock_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_combinedclock_01.md` and
  `lean/CombinedClockShadow.lean` (read in full): product pump
  ranges (`prod_pump_range`, `prod_pump_range_odd`), proved gap
  points (4,4) and (5,4) with completeness tables at sizes <= 4
  and <= 5, PL replica spectra to K=25, persistence UNKNOWN at
  every combined clock. Prediction there: at odd/prime K the
  pure-size representation gives linear pump capacity, unlike the
  squared clocks. Corroborated and sharpened here: pump capacity
  is linear at every K (loop_collapse_01, extending the odd case
  to even K), and the empty (K,0) spectrum is in fact reached by
  prec/rfind towers well beyond the pump interval (D3), so the
  brief's "empty max via pump approx K/2" is a lower bound, not
  the maximum. The candidate empty-bound shape from that loop
  (q <= s*(m+1)+s with m the second unpair component) held with no
  violations over size <= 6, x <= 40 in this loop's replica but is
  too weak at x=0 (bound 2s) to decide any K here.
- `papers/clock_grouping_coverage.md` slots 4/5 (read in full):
  the collapse question and the minimum-set arithmetic (6 if
  linear and product unify, 7 as listed otherwise). This loop
  answers the RichPad half (loop_collapse_01: both not-RichPad)
  and leaves the attainability half open below.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- Attainability for clockProd: NOT attainable (kernel, cited from
  CombinedClockShadow: gap points (4,4) and (5,4) proved there,
  `clockProd_not_attainable`). Gap PERSISTENCE for clockProd:
  UNKNOWN. Oracle reach at K=16, 24, 36 exceeds every exhaustive
  small-representation empty maximum (D1 vs D2: 16 > 10, 18 > 13,
  26 > 11 at the tested representations), but the remaining
  representations of the same K include (K,0), whose empty
  spectrum is NOT bounded by any proved lemma: towers attain
  values above the oracle witnesses there (D3: 18 at (16,0)
  against witness 16), and size-K codes were not enumerated.
  Whether the specific witness values 16, 18, 26 lie in the empty
  spectrum at their K is undecided. Saturation (attainability
  above a bound) is equally unproved: no oracle-side upper bound
  at the small-size representations is known in kernel.
- Coefficients (D4): the size-4 delta gadget suggested in the
  brief reaches exactly 4 at every K=4m (delta oracle) and
  Theta(sqrt(K)) under interval oracles, against linear pump
  capacity (K-1)/2 and tower empty reach Theta(K) at (K,0). This
  gadget family therefore does NOT persist. Nested prec gadgets
  reach 26 at K=36 but are guard-limited (D5); no family with
  proved reach above the (K,0) empty spectrum at arbitrarily
  large K is known. Persistence for clockProd is neither proved
  nor refuted by this loop.
- Named deciding lemmas (either one settles persistence for
  clockProd; neither is proved here):
  (E) EmptyBoundProd: an explicit bound B(s,x) with
      tmCost (fun _ => false) (s*(x+1)) c x = (K,q) implying
      q <= B(s,x) for all c, valid and sharp enough at x=0 that
      B(K,0) is below a designed oracle gadget family reach at
      some representation s*(x+1)=K for infinitely many K; the
      tower values in D3 show B(K,0) must be at least linear in K
      with constant >= 3/2 asymptotically if the tower pattern
      continues, so any gadget family must beat that, not the
      pump interval.
  (O) OracleBoundProd: an explicit bound on oracle-attained q at
      every representation s*(x+1)=K by (K-1)/2 (or by values
      already in the tower/pump empty spectrum), which would
      derive attainability above an explicit bound.
  The sister empty-bound room (SquaredBoundShadow, for the squared
  clocks) is the natural home for (E)-shaped lemmas; its x=0 cases
  would need the tower-sharp form above, not a size/2 form (the
  size/2 form is false: size 9 tower attains 14 at input 0).
- COLLAPSE VERDICT (overall, scoped): RichPad-level collapse is
  PROVED (loop_collapse_01: natural, s+2x, 2s+x, s*(x+1) and s*x
  are all not-RichPad by the same size-excess mechanism; no
  weighted sum splits). Attainability-level collapse is NOT
  decided: gap persistence is UNKNOWN for clockProd (this loop)
  just as it is for the linear clocks (loop_combinedclock_01),
  and saturation is unproved for both. The task's COLLAPSE form
  requires proved gap persistence by a shared mechanism, and the
  SEPARATION form requires a proved difference (RichPad holding,
  or attainability deriving for one family); neither is met.
  Hence the minimum covering set stays at 7 as listed in
  clock_grouping_coverage.md, with slots 4 and 5 unified on the
  RichPad side only, pending lemma (E) or (O) above. This is an
  UNDERIVABLE-at-this-budget status for the persistence question,
  not a separation theorem.
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0 sorryAx;
  oracle witnesses at K=16,24,36 are disclosed native_decide
  (Lean.ofReduceBool), all RichPad and pump theorems kernel.
  PL replica values in D2-D5 are evidence grade only, labelled as
  such; no kernel claim rests on them. Design/shadow only: no
  filler existence claimed, no P=NP or P!=NP claim, no circuit
  lower bound. SlotIIAtom and docs not edited; sister files
  (ConsumedCandidateShadow, SquaredBoundShadow when it lands)
  untouched.

REMAINING: lemma (E) or (O) for clockProd; the same persistence
question for the linear clocks (loop_combinedclock_01 named
experiments); whether tower empty spectra at (K,0) for the linear
clocks similarly exceed pump intervals (they do at their
representations by the same tower family, PL replica unchecked
this loop).

Closures searched: RichPad for all five both-clocks (kernel);
product pump capacity at all K (kernel); oracle reach at
K=16,24,36 (kernel/native witnesses); exhaustive empty spectra at
small representations of K=16,24,36 and size <= 10 codes at
(16,0) fuel 16 (PL replica); size-4 delta gadget reach for
K=4m, m <= 36 (PL replica); tower empty reach at (K,0) (PL
replica). Not searched: exhaustive size-K codes at K=16,24,36;
oracle gadgets of size >= 9 at large K; random-mask oracle
spectra (only structured oracles); any proof of (E) or (O).
