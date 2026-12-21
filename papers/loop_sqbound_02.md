# WATSON loop sqbound_02 - squared clocks path A: square-root-base bound, prec iteration lemma, proved gadget families, empty collapse lemma missing

QUESTION: Path A of sqbound_01's named experiment. Find and prove
an empty-specific bound Phi(s,x) on empty-oracle query counts at
squared clock fuel (order k^(3/2) at s+x+1=k was the target
shape), exploit that empty answers (always false) constrain
prec/rfind' iteration, and kernel-verify an oracle gadget family
f(k) with f(k) above the Phi bound for all large k. Effect
terms: Phi below gadget gives GAP-PERSISTS-PROVED for both
squared clocks (no bounded-violator candidate at those clocks);
a crossing (empty reach at least gadget reach beyond some k0)
would instead support DERIVED-ABOVE-B0 for the squared clocks,
splitting them from the linear family at attainability level.

DOMAIN CENSUS (per object, never averaged):
- D1 psi bound: actors all codes, all fuels, all oracles;
  currency q <= codeSize c * (sqrt F + 3)^(erank c) * fFac F c x,
  erank = rank minus 1 at top prec/rfind', fFac = prec rounds
  (snd(unpair x)+1), remaining rfind' steps bound
  ((sqrt F+3) - snd(unpair x)), else 1. Anchors `psi_bound`,
  `psi_tmCost_bound`, `psi_factor_le` (kernel).
- D2 iteration lemmas: actors successful prec/rfind' sub-evaluations
  at fuel F+1, any oracle; currency prec rounds
  m <= sqrt(sqrt F) (`prec_iter_le`, from the cg guard
  pair a (pair m i) <= F), rfind' step index j <= sqrt F at
  every successful step (inside `psi_bound`), pair bounds
  b*b <= pair a b (`sq_snd_le_pair`, `snd_unpair_le_sqrt`).
- D3 gadget inner search: actor rfind' query at threshold oracle
  fun n => n <= T; currency exact stop index and query count
  (`rfind_query_threshold`, kernel induction on steps).
- D4 gadget families: actors gadget2b = rfind' (comp right
  (rfind' query)) padded by pair-with-zero (replayed padPair),
  inputs 2 (sq1) and 3 (sq0), first component a=1 search;
  currency M(M+1)/2+1 queries at clockSq1 value (M+2)^2 and
  (M-1)M/2+1 at clockSq0 value (M+2)^2, for every a>=2,
  M=a^2+a (kernel: `gadget2b_eval_from`, `gadget2b_family_sq1`,
  `gadget2b_family_sq0`; at a=2 this is the (64,22) point whose
  empty exclusion was proved in sqbound_01).
- D5 compiled replica probes (evidence grade only, this loop):
  deep prec tower empty lower bounds at clockSq1 (depth-2
  towers prec succ (prec succ queryTree L) maximised over L:
  156 at k=40, 216 at k=50, 276 at k=60, 396 at k=80, all at
  x=10) and nested-rfind threshold searches (G2b best threshold
  466 at k=32..40, plateau per threshold jump). Replica
  validated against sqbound_01 family values (22 at k=8, 79 at
  k=14, 211 at k=22) before use.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` sqbound_01 state (this room's
  file, HEAD 856b6958): rank bound, wide-tree refutation, finite
  gaps (64,22) and (16,9). Prediction from that loop: the
  rfind' case is where emptiness must enter, because the rank
  proof's rfind' step bound is oracle-uniform.
- `lean/CombinedClockShadow.lean` padPair segment (read this
  loop, READ ONLY): pair-with-zero padding preserves tmCost
  exactly. Prediction: gadget size can be padded to any
  representation size of the right parity without changing
  query counts. Corroborated by D4 (used at inputs 2 and 3).
- `papers/loop_collapse_02.md` verdict excerpts (opened this
  loop): RichPad-level collapse proved for both-clocks,
  attainability collapse undecided, minimum covering set stays
  7 pending a named lemma. Prediction: an attainability-level
  separation for squared clocks (persistence) would not disturb
  the RichPad collapse but would keep squared clocks distinct
  at attainability level.
- Lean core definitions printed this loop: Nat.pair is the
  max-block pairing (if a<b then b*b+a else a*a+a+b);
  Nat.unpair_pair, Nat.le_sqrt (m <= sqrt n iff m*m <= n).
  Prediction: snd(unpair x) <= sqrt x, and a successful prec
  round count is at most sqrt(sqrt F) (D2, proved).
- Sources not opened this loop: sister-room files beyond the
  collapse verdict excerpts above; never ABSENT.

VERDICT (per squared clock):
- Phi status: the proved bound is `psi_bound` (D1, kernel,
  standard trio): q <= s * (sqrt F + 3)^(erank c) * fFac F c x
  for every oracle. It is NOT empty-specific. The cases that
  lose emptiness are named: (i) rfind' case: the step bound
  steps <= sqrt F - m uses only that each predicate evaluation
  at pair a j succeeds, hence pair a j <= F; under the empty
  oracle a successful search must additionally hit a zero of
  the predicate within fuel, and for nested rfind' predicates
  (cf = rfind' query under empty returns its starting second
  component after one query) the hitting time collapses to
  O(sqrt x), not sqrt F. No such hitting-time bound is proved
  here. (ii) prec case: the cg factor uses pair pred i <=
  sqrt F from the cg guard only; `prec_iter_le` (D2, proved,
  oracle-uniform) improves prec rounds themselves to
  sqrt(sqrt F), but incorporating it only lowers the prec
  levels of the exponent, not the rfind' levels. At clock fuel
  F=k^2, psi_bound max over representations is about
  k * (k+3)^(erank) * (k+3), which exceeds the gadget family
  below for erank >= 1, so psi_bound alone does not separate.
- Gadget side: PROVED for both clocks (D4, kernel, no native):
  for every a>=2, M=a^2+a, k=M+2, oracle reach at K=k^2 is at
  least M(M+1)/2+1 (clockSq1, input 2, threshold (M-2)^2+1) and
  (M-1)M/2+1 (clockSq0, input 3). Both are about k^2/2.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN. Gadget family
  proved for infinitely many k (all k=a^2+a+2, a>=2); empty
  exclusion at those k beyond k=8 ((64,22), sqbound_01) is not
  proved. Exact missing lemma (EmptyPhi): for every code c and
  input x with s+x+1=k=a^2+a+2, empty query count at fuel k^2
  is at most M(M+1)/2. Replica empty lower bounds (D5, depth-2
  towers about k^(7/4) scale, 396 at k=80) lie far below the
  gadget values (2629 at k=74 from D4 formula), so no crossing
  evidence; but deep towers are only lower bounds, and no
  empty upper bound below the gadget is proved. The missing
  induction step is the rfind' hitting-time bound in (i)
  above, specialised to fuel (s+x+1)^2: steps of a successful
  empty search at pair a m are O(sqrt x) once nested-rfind'
  predicate collapse is accounted, not O(sqrt F).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same missing
  lemma at its representations (s+x=M+2, input 3 gadget above;
  finite gap (16,9) from sqbound_01 unchanged). No crossing
  evidence either.
- DERIVED-ABOVE-B0: not earned for either clock. Saturation
  would require empty reach at least the gadget values above
  some k0 (empty towers attaining about k^2/2 queries); replica
  empty tower values are an order of magnitude below gadget
  values at k=74..80, and no empty attaining family is proved.
- Collapse implication: the proved gadget families show oracle
  reach of order k^2/2 at infinitely many squared clock values
  for both squared clocks. Combined with the collapse room's
  RichPad-level collapse (level proved, attainability
  undecided, minimum stays 7), a future EmptyPhi proof would
  split squared attainability from linear attainability and
  keep a squared slot in the minimum set on attainability
  grounds; its absence leaves the squared slot unresolved
  exactly as in sqbound_01. This loop neither merges nor
  splits the squared slot; it removes the gadget side from
  the missing lemma (gadget side now kernel-proved for all a).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged from sqbound_01 and still
itemized in the file header (wideTree evals, conjBound
inequalities, sq1K64 table/oracle, sq0K16 table/oracle);
all sqbound_02 additions (psi_bound, prec_iter_le,
rfind_query_threshold, gadget2b_eval_from,
gadget2b_family_sq1/sq0, padPair replay) are kernel standard
trio per #print axioms. Design/shadow only: no filler
existence claimed, no P=NP or P!=NP claim, no circuit lower
bound. Docs and ledger not updated this loop.

Closures searched: psi bound for all codes/fuels/oracles
(kernel); prec iteration bound (kernel); threshold inner
search exact evaluation (kernel); two-level gadget families
at both squared clocks for all a>=2 (kernel); replica deep
tower empty lower bounds k<=80 and nested-rfind threshold
replica k<=40. Not searched: any empty hitting-time/collapse
bound for nested rfind' under the empty oracle (named above),
Lean table at K=81, gadget depth 3 families in Lean (replica
G3 values at k<=16 do not exceed the depth-2 family formula),
sq0 gaps above K=16 beyond the D4 family values.
