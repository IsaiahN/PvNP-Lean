# WATSON loop 13c-03 — TM2ConstructivePoly predicate (INVENTED) and three TM2 exhibits (checker room, item d)

QUESTION: What is the TM2-grade analogue of TMConstructivePoly, stated so
the three existing concrete TM2 checkers satisfy it by their existing
simulation theorems, with time bounds explicit?
Effect terms: without a TM2-grade predicate, TM2 checker exhibits float
unrelated to the OCode-grade predicate (SlotIIAtom.lean:3055); with one,
grade comparisons and the remaining bridges (13c-04) have a fixed target.

DOMAIN CENSUS: D2 checker at TM2 grade, predicate sub-gap (actors:
BoolOracleFinTM2 machines, unary encodings, Polynomial Nat time bounds,
halt configurations; currency: predicate fit vs exhibit reuse; anchor:
FormalPapers BoolOracleTM2ComputableInPolyTime in the pinned checkout
PaperLib/Computability/CountingComplexity/Oracle.lean:382-391, read this
pass). D1/D3 unchanged. Work in lean/CheckerBridges.lean only; machines
checkerTM2 (S20), eqChkTM2 (S23), leChkTM2 (S24) are reused, not duplicated.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- FormalPapers Oracle.lean:382-391 (actually opened this pass): structure
  BoolOracleTM2ComputableInPolyTime bundles tm, alphabet equivalences,
  Polynomial time, and outputsFun with BoolOracleTM2OutputsInTime
  (line 350-352) at time.eval (ea a).length. Prediction: our predicate
  should mirror machine+poly+output-on-every-input, with time in input
  length. Corroborates the shape below. Difference, stated: the
  FormalPapers output form is exact haltList equality; the S23/S24
  machines halt at configurations carrying counter residue (eqHaltCfg
  SlotIIAtom.lean:2559, leHaltCfg :2813), so exact haltList form would
  exclude them. Our predicate therefore constrains the output stack and
  halting label, allowing residue elsewhere.
- SlotIIAtom.lean searched this pass: no TM2ConstructivePoly predicate
  exists (grep TMConstructivePoly shows only the OCode-grade items).
  Absence confirmed; predicate invented below and labelled INVENTED.

VERDICT (from the figures), increment taken this pass (CheckerBridges.lean):
- TM2ConstructivePoly (INVENTED): exists tm, p, enc, verdict symbols
  z != o, with |enc c| = c.1 + c.2 + 1, and for every c a halted cfg
  reached by tm2Run at the empty oracle within t <= p.eval (c.1+c.2+1),
  output stack [z] iff Qb c = true else [o].
- tm2ConstructivePoly_zeroPair: checkerTM2 at p = X + 1 (time a+b+2 on
  unary length a+b+1), via tm2_checker_zeroPair (SlotIIAtom.lean:2042).
- tm2ConstructivePoly_eq: eqChkTM2 at p = X + 2 (time a+b+3), via
  tm2_eqChecker_sim (SlotIIAtom.lean:2699); residue on stack 2 allowed.
- tm2ConstructivePoly_le: leChkTM2 at p = X + 2 (time a+b+3), via
  tm2_leChecker_sim (SlotIIAtom.lean:2952); residue allowed.
- All three are linear bounds in unary size, stated explicitly; no
  quadratic bound was needed. Simulations reused, not reproved.
  Fig 6 :32: the three instruments already returning something are now
  measured by one predicate.
- Verification: lake build SlotIIAtom EXIT=0; lake env lean
  CheckerBridges.lean EXIT=0; 0 sorryAx; standard trio per #print axioms
  (unaryEnc_length propext/Quot.sound only).
- Remaining: TM2-to-OCode bridge (13c-04, conditional). No filler claimed;
  exhibits are for the zero-pair, equality, and le properties only.

Closures searched: FormalPapers Oracle.lean lines 340-424 and imports;
SlotIIAtom.lean TMConstructivePoly grep. No P=NP or P not equal NP claim;
no circuit lower bound attempted.
