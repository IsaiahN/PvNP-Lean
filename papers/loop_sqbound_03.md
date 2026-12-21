# WATSON loop sqbound_03 - squared clocks path A continued: nested rfind' collapse lemmas proved, O(sqrt x) hitting bound refuted (iterated triangular hitting), EmptyPhi still open

QUESTION: Path A item 1 (continued): prove an empty-specific
bound Phi(s,x) at squared clock fuel by formalising (a) a
hitting-time lemma for rfind' cf under the empty oracle,
(b) nested collapse of rfind' query forms under the empty
oracle, and (c) integration into the psi induction with the
rfind' factor replaced by an empty-specific steps bound,
yielding Phi below the sqbound_02 gadget values
M(M+1)/2+1 at s+x+1=k=M+2, M=a^2+a - or exhibiting the exact
threshold where Phi crosses the gadget. Effect terms:
GAP-PERSISTS-PROVED for (s+x+1)^2 (and the sq0 analogue), or
a proved crossing supporting DERIVED-ABOVE-B0.

DOMAIN CENSUS (per object, never averaged):
- D1 nested collapse (kernel, this loop): actors rfind' query,
  comp right/left (rfind' query), and the outer searches
  rfind' (comp right/left (rfind' query)) at input pair 1 m;
  currency exact empty evaluations: inner search returns m
  after 1 query (`empty_rfind_query`), predicates return
  snd(unpair m) resp. fst(unpair m) after 1 query
  (`empty_comp_right_rfind_query`,
  `empty_comp_left_rfind_query`), outer searches stop at the
  first triangular resp. square index V>=m with V-m+1 queries
  (`empty_rfind_comp_right_eval`,
  `empty_rfind_comp_left_eval`, induction on V-m).
- D2 hitting-time probes (compiled replica, correct Lean
  pairing, validated in sqbound_01): actors all predicate
  codes cf of size <= 6 at inputs pair a m, a,m<=14, clock fuel
  (size+x+1)^2; currency outer search steps vs candidate bound
  2*sqrt(x+1)+size(cf)+2. Maximum excess +13 attained by
  cf = comp (rfind' (prec right query)) right at m=7, x=49..55:
  35 steps to v=42, 123 queries. Countdown actors with correct
  prec subtraction (SUB, steps = a-m <= sqrt x; COUNT_SQ
  a^2-j, steps <= 4, square guards fail from a=5): guards, not
  predicate design, block long countdowns of that shape.
- D3 hitting refutation witness (Lean, native): actor
  rfind' (comp (rfind' (prec right query)) right) at input 55,
  clock fuel 3969=63^2; currency OEvalnQ = some(42,123):
  35 steps > 2*sqrt(56)+6+2 = 23. Anchor `empty_hitting_long`
  (native chunk 8). Mechanism: inner predicate prec right query
  at pair a2 t is 0 for t>=1 (empty query step) but at t=0
  equals snd(unpair a2); the inner search therefore returns 0
  only when snd(unpair(snd(unpair j))) = 0, i.e. at doubly
  triangular indices (first from m=7 is 42 = pair 6 0 with
  6 = pair 2 0).
- D4 psi bound and gadget families (sqbound_02, kernel):
  psi_bound with oracle-uniform rfind' factor, prec_iter_le,
  gadget2b families attaining M(M+1)/2+1 (sq1) resp.
  (M-1)M/2+1 (sq0) at K=(M+2)^2 for all a>=2.
- D5 empty lower-bound replicas (sqbound_02): depth-2 prec
  towers 396 queries at k=80; D3 witness 123 queries at k=63.
  Lower bounds only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01/02. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  7e2d9998, edited this loop): psi_bound rfind' case is the
  integration point; predication factor (sqrt F+3)-snd(unpair x)
  there is the oracle-uniform steps bound to be replaced.
- `lean/CombinedClockShadow.lean` (READ ONLY, sqbound_01/02):
  OEvalnQ semantics; prediction that prec right query under
  empty has value 0 at every positive round (last step is an
  empty query), used in D3 mechanism. Corroborated by D3
  witness evaluation.
- Lean core Nat.pair/unpair (printed sqbound_02): triangular
  indices are exactly {pair t 0}, squares {pair 0 t}; first
  triangular/square at or after m is within 3*sqrt m+2 resp.
  2*sqrt m+1 (D1 lemma hypotheses, stated with V given).
- Compiled replica this loop (correct max-block pairing):
  exhaustive predicate search size<=6 (D2), corrected prec
  subtraction/square countdowns (D2). Replica validated
  against sqbound_01/02 kernel values before use.
- Sources not opened this loop: sister-room files beyond
  records already cited in sqbound_02; never ABSENT.

VERDICT (per squared clock):
- Hitting-time bound O(sqrt x): REFUTED as stated. D3 witness:
  35 steps from m=7 at x=55 (bound candidate 23), code size 7
  total, clock fuel. Hitting governed by iterated unpair maps:
  depth-1 nested form (D1) hits triangular/square indices in
  O(sqrt m) steps, but composing rfind' (prec right query)
  delays hitting to doubly triangular indices, and further
  nesting iterates the triangular map. A correct general
  hitting bound must therefore be in terms of iterated
  triangular/square hitting (steps up to iterated-sqrt scale
  in depth, truncated at clock fuel by the guard v <= sqrt F),
  not a single O(sqrt x).
- Nested collapse (b): PROVED for comp right/left
  (rfind' query) forms (D1, kernel): 1 query per outer step,
  steps to first triangular resp. square. This covers the
  gadget2b predicate shape under the empty oracle (its empty
  search is short), but not arbitrary predicates cf in the
  psi induction.
- EmptyPhi (a)+(c): NOT proved. No integration into psi_bound
  is claimed: the psi rfind' factor (sqrt F+3)-snd(unpair x)
  remains the best proved general steps bound, and D3 shows
  it cannot be improved to O(sqrt x) uniformly in cf. The
  exact missing lemma is now: a hitting-time bound for
  rfind' cf under empty at clock fuel in terms of iterated
  triangular/square hitting depth of cf (equivalently, a
  bound on the least zero of the fuel-free empty value
  function of cf along pair a j, for j up to sqrt F), strong
  enough that the resulting Phi(k) is below M(M+1)/2+1 at
  k=M+2. Replica evidence (D2 countdown guards fail;
  D3 witness 123 queries at k=63 against gadget 1597 at
  k=58 resp. 2629 at k=74) suggests a separating Phi of
  order k^(3/2) to k^2 exists, but no such bound is proved.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN (gadget family
  proved sqbound_02; empty exclusion beyond (64,22) not
  proved; no crossing evidence: D3 empty witness 123 queries
  at k=63 is an order of magnitude below gadget values at
  neighbouring family points).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same status
  (family proved sqbound_02 at input 3; finite gap (16,9)
  sqbound_01; D3 mechanism applies verbatim at (s+x)^2 fuel
  3844=62^2 by the same evaluation, not separate Lean chunk).
- DERIVED-ABOVE-B0: not earned for either clock (no saturation
  proof; D3/D5 empty values remain well below gadget values
  at all tested k).
- Collapse implication: unchanged from sqbound_02. Squared
  slot remains unresolved in the minimum-7 set: gadget
  families (proved) plus a future iterated-hitting EmptyPhi
  would split squared attainability from linear; the D3
  mechanism shows Phi cannot come from a single-step
  O(sqrt x) hitting bound, so the collapse room should not
  count the squared slot as covered by any such lemma.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks: sqbound_01 items (1)-(7) unchanged
itemized in header, plus (8) `empty_hitting_long`; all other
sqbound_03 additions (empty_rfind_query,
empty_comp_right/left_rfind_query,
empty_rfind_comp_right/left_eval, pair_fst/snd_zero) are
kernel standard trio per #print axioms. Design/shadow only:
no filler existence claimed, no P=NP or P!=NP claim, no
circuit lower bound. Docs and ledger not updated this loop.

Closures searched: nested collapse for comp right/left
rfind' query forms (kernel, exact evaluations); hitting
bound over all size<=6 predicates on a,m<=14 grid at clock
fuel (replica, refuted at size 6); corrected prec-subtraction
and square countdown predicates (replica, guards block);
psi integration point identified and left unchanged with
reason. Not searched: general iterated-triangular hitting
bound in Lean, Lean table at K=81, depth>=2 countdown
families beyond D3, sq0 native hitting witness chunk.
