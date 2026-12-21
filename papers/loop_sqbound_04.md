# WATSON loop sqbound_04 - squared clocks path A: hitDepth defined, depth-1 hitting corollaries proved, iterated-depth EmptyPhi open (pair simultaneous-zero obstruction)

QUESTION: Path A item 1 (continued): define hitting depth of a
predicate code under the empty oracle recursively, formalise
queries_empty(rfind' cf, pair a m) <= H(cf, a, m) by induction
on cf, integrate to a global Phi(s,x) below the gadget values
M(M+1)/2+1 at k=M+2 (M=a^2+a) for clockSq1 and the sq0 analogue,
or exhibit the exact crossing threshold if iterated hitting
depth lets empty reach gadget values. Effect terms:
GAP-PERSISTS-PROVED, or DERIVED-ABOVE-B0 above a named crossing.

DOMAIN CENSUS (per object, never averaged):
- D1 hitDepth (kernel definition this loop): actors all codes;
  currency structural depth: leaves 0, pair/comp/prec =
  max(children)+1, rfind' = child+1. Anchor `hitDepth_le_size`
  (hitDepth c <= codeSize c, kernel).
- D2 first-index existence (kernel): actors triangular indices
  {pair t 0} and square indices {pair 0 t}; currency existence
  of first index >= m within 3*sqrt m+2 resp. 2*sqrt m+1
  (`exists_first_triangular`, `exists_first_square`, Nat.find).
- D3 depth-1 step corollaries (kernel): actors outer searches
  rfind' (comp right/left (rfind' query)) at pair 1 m under
  displayed fuel guards; currency stop at first triangular/
  square with V-m+1 <= 3*sqrt m+3 resp. 2*sqrt m+2 queries
  (`empty_rfind_comp_right_steps`, `empty_rfind_comp_left_steps`,
  from sqbound_03 eval lemmas + D2).
- D4 psi bound + gadget families (sqbound_02, kernel):
  psi_bound (oracle-uniform), gadget2b families ~k^2/2 at
  K=k^2, k=M+2, M=a^2+a, both clocks.
- D5 replica probes (evidence grade only, this loop):
  exhaustive predicate search size<=6 (sqbound_03, retained):
  maximum hitting excess is the doubly triangular cf of
  sqbound_03 (35 steps, m=7 to v=42). Corrected prec-subtraction
  countdown SUB (size 19): steps = a-m <= sqrt x at clock fuel
  (20 steps at a=20). Square countdown COUNT_SQ (size 49):
  steps <= 4 (square sub-evaluations exhaust fuel by a=5).
  Depth-0 pair-of-unpair-terms example (analysis, not Lean):
  pair (comp left right) (comp left (comp right right)) has
  empty value 0 exactly at fourth powers, hitting about
  m^(3/4) steps from m - simultaneous-zero (pair) delay with
  no prec/rfind' constructors at all.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01/02/03. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  acf9e951, edited this loop): psi_bound integration point,
  sqbound_03 collapse lemmas used as D3 base cases.
- Lean core Nat.find / Nat.find_spec / Nat.find_min' and
  Nat.lt_succ_sqrt / Nat.sqrt_le' (printed/checked this loop):
  first-index existence API for D2.
- `papers/loop_collapse_02.md` verdict (sqbound_02): RichPad
  collapse proved, attainability undecided, minimum stays 7.
- Compiled replica this loop (correct max-block pairing,
  validated sqbound_01): D5 countdowns with corrected prec
  subtraction (pred via pair (0,z) then prec zero (comp left
  right) was verified against values pred(i)=i-1 before use).
- Sources not opened this loop: sister-room files beyond
  records cited in sqbound_02/03; never ABSENT.

VERDICT (per squared clock):
- H(cf,a,m) by recursion on cf: NOT proved in general. Proved
  pieces: depth-1 forms (D3, kernel, conditional on displayed
  fuel guards) and the psi bound (sqbound_02, oracle-uniform).
  The general induction breaks at the pair case: predicate
  pair cf1 cf2 vanishes exactly at simultaneous zeros of its
  components, whose first index is not bounded by the
  components' individual hitting indices (D5 fourth-power
  example: depth-0 pair code, hitting about m^(3/4); deeper
  unpair nesting iterates the exponent). Comp case needs a
  value-range bound for the inner component (output values
  under empty can be quadratic via pair), and prec/rfind'
  cases need the sqbound_03 iterated-triangular analysis.
  hitDepth (D1) is therefore bookkeeping only this loop; no
  bound of the form steps <= (2*sqrt x + s)^(2^hitDepth) is
  proved, and with size s up to k such a bound would not beat
  the gadget values at family points anyway.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN. Status:
  gadget family M(M+1)/2+1 proved for all a>=2 (sqbound_02);
  empty upper bound below it not proved (psi_bound exceeds it
  for erank>=1; D3 covers only depth-1 nested predicates).
  No crossing proved: replica empty values (123 queries at
  k=63 from sqbound_03 witness; depth-2 tower 396 at k=80
  sqbound_02) remain far below gadget values (1597 at k=58,
  2629 at k=74), and iterated-depth families examined
  (countdowns, unpair terms) are guard-blocked or polynomial
  below k^2 at clock fuel. DERIVED-ABOVE-B0 not earned.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same status
  (family (M-1)M/2+1 proved sqbound_02; finite gap (16,9)
  sqbound_01; D2/D3 are clock-independent).
- Exact missing lemma (EmptyPhi-iter): bound on the least zero
  of the fuel-free empty value function of cf along
  pair a j (for successful evaluations at clock fuel), in
  terms of iterated triangular/square hitting depth of cf
  including pair simultaneous-zero depth, strong enough that
  the integrated Phi(k) is at most M(M+1)/2 at k=M+2. Depth-1
  case is D3; depth>=2 pair/comp/prec/rfind' composition of
  hitting delays is open.
- Collapse implication: unchanged. Squared slot unresolved in
  the minimum-7 set; gadget side proved (sqbound_02), empty
  side now known to require iterated-hitting analysis (this
  loop + sqbound_03), so no single-step hitting lemma can be
  counted as covering the squared slot.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged from sqbound_03 (items
(1)-(8) in header); sqbound_04 additions (hitDepth,
hitDepth_le_size, exists_first_triangular/square,
empty_rfind_comp_right/left_steps) are kernel standard trio
per #print axioms. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated this loop.

Closures searched: hitDepth definition + size bound (kernel);
first triangular/square existence with explicit step bounds
(kernel, Nat.find); depth-1 nested search step corollaries
(kernel, conditional guards); replica countdown families with
corrected subtraction (guards block a^2 countdowns);
pair simultaneous-zero obstruction identified by explicit
fourth-power example (analysis). Not searched: general
iterated-depth hitting bound, Lean table at K=81, empty
upper bounds below gadget at family points k>8, crossing
computations beyond replica ranges cited.
