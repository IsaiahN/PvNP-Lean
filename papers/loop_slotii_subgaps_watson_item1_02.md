# WATSON loop item1_02 - tinkers after the kills, behaviour-grade escape, form repairs (after 97a9d5c7, shadow checked)

QUESTION: After loop item1_01 killed C1-C5 at TM grade, does any
tinker inside the current form survive, and if not, where exactly
must the form change?
Effect terms: a surviving tinker would route effort to checker and
evaluator construction. A clean negative routes effort to the clock
design (per-code or TM2 grade) and stops Q invention at this grade,
which is the expensive search to waste.

DOMAIN CENSUS: one sub-loop per tinker, verdicts per tinker, never
averaged.
- D1 clock tinkers (T1 fuel 0, T3 larger fuel or huge q, T4
  exhaustion-only falsity): actors the single `fuel` field;
  currency the bits coordinate; anchor `tmCost` definition.
- D2 class restriction (T2): actors `Alg = OCode x Nat`; currency
  class width; anchor `universalProofTM` quantifier over all codes.
- D3 behaviour grade (T5): actors free behaviour functions
  `engOracleCost`, `engAlgCost`; currency stipulation versus
  computation; anchor absence of `tm_consistent` in `CodeSlot`.
- D4 repaired clocks (R1 per-code clock, R2 TM2 grade, R3 clocked
  subclass): actors clocks that move with code or input; currency
  bits coordinate against query count; anchor sister room A TM2
  simulation, not read as a result here.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with Fig 6
:32 and Fig 8 :40-42, as in loop item1_01. The pump lemma is the
worse instrument already returning something (Fig 6 :32): it settles
the spectrum question at this grade and the finer candidates are
improvements attempted on top of it. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateShadow.lean` (written and kernel-checked this
  loop): `pump_eval` and `pump_tmCost` confirm prediction 1 of loop
  item1_01 (whole vertical spectrum at fuel >= 1);
  `no_tmBarrierSlot` confirms the joint kill; and
  `engineeredCodeBarrierSlot` confirms the opposite prediction for
  the behaviour grade, where a stipulated `oracleCost` inhabits
  `CodeBarrierSlot` with room to spare. Corroborates: the load-bearing
  joint is `tm_consistent` plus the single global fuel, in both
  directions (too strong at TM grade, absent at behaviour grade).
- `lean/SlotIIAtom.lean` sections 13-14 and 20-25 (read this loop):
  TM2 query counting (`stepAuxQ`, `tmStepQ`) exists in tree, so R2 is
  buildable in principle; no per-code clock field exists. Prediction:
  R1/R2 are form repairs requiring new fields, not candidate tweaks.
  Corroborated by the field list itself.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (from the figures), per tinker:
- T1 fuel 0: KILL. All costs `(0,0)`; `cost_nonconstant` fails.
- T2 restrict Alg: NOT A CANDIDATE. `Alg` is fixed by the form;
  recorded as form repair R3, UNKNOWN spectrum question.
- T3 larger fuel / huge q: KILL. Pump lemma covers all fuel >= 1
  and all q; code size is unbounded in `Alg`.
- T4 exhaustion-only falsity: KILL. Exhaustion costs `(fuel,0)`,
  attained at the empty oracle by the zero code.
- T5 behaviour grade: KILL as filler, KEEP as evidence. The
  engineered inhabitant is a stipulated toy, kernel-checked, with
  no machine computing its `oracleCost`. It must not be presented
  as a filler.
- R1-R3 repaired clocks: OPEN QUESTION, no candidate survives.
  Sharpest surviving direction: per-code or TM2-grade clock where
  pumping queries also moves the bits coordinate, leaving a real
  spectrum-gap question. UNKNOWNs, each with its deciding
  experiment in `papers/candidates_item1/candidates.md`: small-clock
  empty-versus-oracle spectrum computation (R1), TM2 spectrum
  computation (R2), clocked-subclass spectrum (R3); plus the
  `AEvalnQ` construction and the finite-table `OCode` checker, both
  UNKNOWN and now moot at TM grade.
Classification under Fig 8 :40-42: the TM-grade failure is
underivable-in-principle inside the single-fuel form; the repaired
form question is unreachable-at-this-budget (the term is not yet in
any closure we hold, and the remedy is the named spectrum
computation, which is new search in a new closure).
Shadow recheck: `lake env lean CandidateShadow.lean` EXIT=0,
0 sorryAx. Design/shadow only: no existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. The engineered behaviour
inhabitant is labelled toy everywhere it appears.

Closures searched: SlotIIAtom TM2 fragments (sections 13-14, 20-25);
the shadow file. Sister room A TM2 simulation results were not
opened this loop (NOT FOUND here, not ABSENT, and not used).
