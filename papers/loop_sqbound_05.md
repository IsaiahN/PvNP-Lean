# WATSON loop sqbound_05 - squared clocks path A: value-range bound proved, pair simultaneous-zero analysis (fourth powers), iterated H assembly open

QUESTION: Path A item 1 (continued): (1) pair simultaneous-zero
bound for rfind' (pair cf1 cf2) under empty via unpair
coordinates; (2) comp value-range bound val_empty(cf,x) <=
V(cf,x) by structural induction; (3) assemble H(cf,a,m) by
recursion on cf (prec/rfind' via triangular composition,
pair via (1), comp via (1)+(2)); (4) integrate to Phi(s,x) at
clockSq1/clockSq0 and compare with gadget M(M+1)/2+1 at
k=M+2, or exhibit the crossing. Effect terms: GAP-PERSISTS-
PROVED, or DERIVED-ABOVE-B0 above a named crossing.

DOMAIN CENSUS (per object, never averaged):
- D1 value-range (kernel, this loop): actors all codes, all
  fuels, empty oracle (query output 0 used); currency output
  bound vBoundU F c B for inputs <= B: leaves sqrt B / B+1,
  pair exact pairing of bounds, comp feeds inner bound to
  outer (monotonicity `vBoundU_mono`), prec bounded by
  max(vBoundU cf F, vBoundU cg F) (output is a cf output at
  a<=F or cg output at guarded input <=F), rfind' bounded by
  sqrt F (stop index guard). Anchors `vBoundU`,
  `eval_empty_output_le_vBoundU` (kernel).
- D2 pair simultaneous-zero analysis (replica + calculation,
  this loop): actor cf4 = pair (comp left right)
  (comp left (comp right right)) (size 9, hitDepth 3, no query
  leaves); currency empty values at pair 3 j: 0 exactly at
  j = 0,1,16,81 (fourth powers, replica-checked j<=19 and
  rfind stops 2->16, 17->81), because fst(unpair j)=0 and
  fst(unpair(snd(unpair j)))=0 iff j is a fourth power.
  First hit from m is at most (m^(1/4)+1)^4, i.e. steps about
  4*m^(3/4) for large m. Not a Lean theorem about cf4.
- D3 depth-1 hitting (sqbound_04, kernel): first triangular/
  square within 3*sqrt m+2 / 2*sqrt m+1 steps; nested searches
  stop there with +1 queries under guards.
- D4 psi bound + gadget families (sqbound_02, kernel):
  psi_bound oracle-uniform; gadget2b families ~k^2/2 at
  K=k^2 (k=M+2) both clocks.
- D5 hitting probes (sqbound_03, replica + native witness):
  doubly triangular predicate 35 steps m=7->42, q=123 at
  k=63; corrected SUB countdown steps=a-m; a^2 countdown
  guard-blocked (steps<=4).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-04. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  e115d936, edited this loop): psi_bound, prec_iter_le,
  hitDepth, depth-1 corollaries as integration points.
- Lean core Nat.pair/unpair (printed sqbound_02): pair a b =
  max-block; snd/fst unpair characterisations used in D2
  (fourth powers from iterated unpair components).
- Compiled replica this loop (correct pairing, validated
  sqbound_01): D2 cf4 values/stops; sqbound_03 D5 retained.
- Sources not opened this loop: sister-room files beyond
  records cited sqbound_02-04; never ABSENT.

VERDICT (per squared clock):
- Item (2) comp value-range: PROVED (D1, kernel). Empty
  outputs are bounded by vBoundU (monotone envelope; prec via
  max of component bounds at fuel, rfind' via sqrt F). This
  closes the comp case's value-range ingredient: in a hitting
  induction, comp predicate values at searched indices are
  bounded by vBoundU of the inner code at those inputs.
- Item (1) pair simultaneous-zero: analysed, not proved in
  general. The coordinate picture (D2) shows simultaneous
  conditions are equations in iterated unpair components of
  the searched index j (components at depth d are about
  j^(1/2^d)); first simultaneous hits lie in
  triangular/square/fourth-power-type sequences with gaps
  about 2^d * m^(1-1/2^d) at depth d. A general bound
  steps_pair <= (m + H1 + H2 + a + 2)^2 is consistent with
  D2 (fourth powers (m^(1/4)+1)^4 <= that square for large m)
  but is not proved here: induction on cf for pair needs a
  simultaneous-hit existence bound from coordinate ranges,
  and arbitrary prec/rfind' components violate pure
  coordinate forms (sqbound_03 doubly triangular predicate
  is depth-2 composition, hitting 42 from m=7). No Lean
  theorem for cf4 or general pair is claimed.
- Item (3) iterated H assembly: NOT proved. H(prec/rfind')
  via triangular composition and H(pair) via (1) remain
  open; H(comp) now has its value-range ingredient (D1) but
  still needs the simultaneous/coordinate hitting bound for
  the outer predicate. The psi rfind' factor is unchanged.
- Item (4) integration/crossing: no Phi below gadget is
  proved, and no crossing is proved. Replica/analysis
  evidence (D2 fourth-power hitting with a query-tree factor
  would give queries about L * m^(3/4) with L up to s/2,
  i.e. below k^2/2 at clock representations for the tested
  shapes; sqbound_03 witness 123 at k=63) suggests empty
  reach stays below gadget values, but iterated-depth
  families (deep prec towers sqbound_02, about k^(7/4) to
  k^(15/8) replica) approach k^2 with shrinking constants,
  so a crossing at constant level near k^2/2 cannot be
  excluded by the proved bounds.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN (gadget
  family proved sqbound_02; EmptyPhi-iter missing lemma as
  in sqbound_04, now split into: pair simultaneous-hit bound
  via unpair coordinates (D2 shape), comp value-range
  (PROVED D1), prec/rfind' triangular composition).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same split
  (family + finite gap (16,9) stand; D1/D3 clock-independent).
- DERIVED-ABOVE-B0: not earned either clock (no saturation
  proof; no crossing computation at representative large k
  with proved asymptotics - D2/D5 are replica/analysis).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set; value-range bound (D1) is now a
  proved ingredient any future EmptyPhi-iter proof can use
  for comp cases, but hitting-time inputs remain open.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged (items (1)-(8) header);
sqbound_05 additions (vBoundU, vBoundU_mono,
eval_empty_output_le_vBoundU, pair_mono) are kernel standard
trio per #print axioms. Design/shadow only: no filler
existence claimed, no P=NP or P!=NP claim, no circuit lower
bound. Docs and ledger not updated this loop.

Closures searched: value-range bound for all codes/fuels
under empty (kernel, D1); pair simultaneous-zero coordinate
analysis with cf4 replica values/stops (D2); depth-1 hitting
(sqbound_04); psi integration point unchanged with reason.
Not searched: Lean formalisation of general pair
simultaneous-hit bound or cf4 evaluation lemma, iterated
prec/rfind' hitting composition in Lean, Lean table at
K=81, crossing computations beyond replica ranges cited.
