# WATSON loop sqbound_06 - squared clocks path A: pair fourth-power hitting proved (kernel), prec/rfind' composition and global Phi still open

QUESTION: Path A item 1 (continued): (1) pair simultaneous-zero
bound for rfind' (pair cf1 cf2) under empty via unpair
coordinates, checked against the fourth-power stops 2->16 and
17->81; (2) prec/rfind' composition of hitting (H must upper-
bound the sqbound_03 witness shape, 35 steps m=7->42);
(3) integrate to Phi(s,x) at both squared clocks vs gadget
M(M+1)/2+1 at k=M+2: GAP-PERSISTS if Phi<gadget for all large
k, or a proved crossing (DERIVED-ABOVE-B0).

DOMAIN CENSUS (per object, never averaged):
- D1 cf4 pair instance (kernel, this loop): actor
  cf4 = pair (comp left right) (comp left (comp right right))
  (size 9, hitDepth 3, no query leaves) paired with
  queryTree L; currency exact empty evaluations
  (`cf4_eval`: value pair(fst(unpair j), fst(unpair(snd(unpair
  j)))) with 0 queries under guard pair a j<=f;
  `queryTree_empty_eval`: value 0, L+1 queries;
  `cf4_pair_eval`: combined predicate) and hitting
  (`empty_rfind_cf4_eval`: stops at first fourth power V>=m
  with (V-m+1)*(L+1) queries, induction on V-m, fuel guards
  as hypotheses, 1<=f explicit).
- D2 first fourth power (kernel): actor Nat.find existence;
  currency V <= (sqrt(sqrt m)+1)^4 with
  V.unpair.1=0 and V.unpair.2.unpair.1=0 and minimality
  (`exists_first_fourth_power`); witness pair 0 (pair 0 t)
  with t=sqrt(sqrt m)+1, m<=t^4 by sqrt iteration bounds.
- D3 depth-1 hitting (sqbound_04, kernel): first triangular/
  square within 3*sqrt m+2 / 2*sqrt m+1 steps; corollaries
  empty_rfind_comp_right/left_steps.
- D4 psi bound, prec_iter_le, vBoundU (sqbound_02/05,
  kernel): oracle-uniform query/value bounds; rfind' factor
  (sqrt F+3)-snd(unpair x) unchanged this loop.
- D5 gadget families (sqbound_02, kernel): ~k^2/2 oracle
  reach at K=k^2, k=M+2, M=a^2+a, both clocks.
- D6 replica probes (evidence grade only): cf4 values/stops
  (0 at j=0,1,16; rfind stops 2->16, 17->81, replica-checked
  sqbound_05); sqbound_03 doubly triangular witness (35 steps,
  123 queries at k=63); deep prec towers (396 at k=80).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-05. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  21a7dffb, edited this loop): queryTree (sqbound_01),
  hitDepth/depth-1 corollaries (sqbound_04), vBoundU
  (sqbound_05) as the pieces assembled here.
- Lean core Nat.find API and Nat.lt_succ_sqrt (checked
  sqbound_04): first-index existence for D2.
- Compiled replica this loop (correct pairing, validated
  sqbound_01): D6 cf4 stops 2->16, 17->81 cross-checked
  against D1/D2 kernel lemmas (fourth powers 16, 81 are the
  first hits from m=2 resp. m=17 in both).
- Sources not opened this loop: sister-room files beyond
  records cited sqbound_02-05; never ABSENT.

VERDICT (per squared clock):
- Item (1) pair simultaneous-zero: PROVED for the cf4 shape
  (D1+D2, kernel): predicate pair(cf4, queryTree L) at searched
  indices pair a j vanishes exactly at fourth powers, first
  hit V satisfies V <= (sqrt(sqrt m)+1)^4 (steps about
  4*m^(3/4) for large m, matching stops 2->16 (14 steps) and
  17->81 (64 steps)), queries (V-m+1)*(L+1). General pair
  bound for arbitrary cf1,cf2 by induction on both structures
  simultaneously: NOT proved. The induction that the proof
  supports is the coordinate one used in D1/D2: component
  zero conditions are equations in iterated unpair components
  of j; simultaneous hitting is first joint solution, whose
  gap grows with unpair depth (fourth powers at depth 3 here).
  A general Phi_pair in terms of hitDepth cf1,cf2 and
  coordinate ranges is named but unproved.
- Item (2) prec/rfind' composition: NOT proved in general.
  The sqbound_03 witness shape comp (rfind' (prec right
  query)) right is covered only by its sqbound_03 native
  evaluation (35 steps, doubly triangular hitting), not by a
  kernel H formula: inner prec predicate (value snd(unpair a2)
  at round 0, 0 afterwards under empty) makes the inner search
  return snd(unpair j) when positive and 1 otherwise, so the
  outer predicate vanishes exactly at doubly triangular
  indices. Formalising that inner evaluation (prec right query
  rounds lemma) is the named next step; vBoundU (sqbound_05)
  supplies the comp value-range ingredient but not hitting.
- Item (3) integration: no Phi below gadget is proved, and
  no crossing is proved. Scaling check for the proved
  family: cf4L at clock representations (L about k/4,
  m about sqrt(k/2)) gives queries about
  (k/4) * 4 * (k/2)^(3/8) = O(k^(11/8)), far below gadget
  k^2/2; deep prec towers (replica about k^(7/4) at depth 2,
  approaching k^2 with depth and shrinking constants) remain
  the only families in replica range of the gadget constant,
  and neither a separating Phi nor a crossing family is
  proved. psi_bound remains the best proved general bound.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN (gadget
  family proved; empty exclusion beyond (64,22) unproved;
  pair case now proved for cf4 shape, prec/rfind' composition
  and general pair open).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same status
  (family proved; D1-D3 clock-independent; finite gap
  (16,9) stands).
- DERIVED-ABOVE-B0: not earned either clock (no saturation
  proof; no proved crossing family).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. The cf4 family shows empty hitting
  delays of order m^(3/4) are real and formalisable, so any
  future EmptyPhi-iter must allow iterated-coordinate gaps;
  it does not supply empty reach at gadget values.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged (items (1)-(8) header);
sqbound_06 additions (queryTree_empty_eval, cf4_eval,
cf4_pair_eval, pair_eq_zero_iff, exists_first_fourth_power,
empty_rfind_cf4_eval) are kernel standard trio per #print
axioms. Design/shadow only: no filler existence claimed, no
P=NP or P!=NP claim, no circuit lower bound. Docs and ledger
not updated this loop.

Closures searched: pair simultaneous hitting for cf4 shape
exact (kernel); first fourth power bound (kernel); depth-1
triangular/square hitting (sqbound_04); value-range bound
(sqbound_05); scaling comparison cf4L vs gadget (calculation
in verdict, replica stops cross-checked). Not searched:
general pair induction, prec right query inner evaluation
lemma, iterated H assembly, Lean table at K=81, crossing
computations at large k beyond replica ranges cited.
