# WATSON loop item1_07 - evasion attack: attainability is extra (root verdict)

QUESTION: Does a machine-grounded schema instance evade the
conditional pump of item1_06, i.e. satisfy A1+A2+A3+A5 with
machine-computed costs and ONE Qb while violating attainability
A4? If yes, the coverage theorem is false without A4 and A4 is
the named deciding axiom. If no evasion exists, the collapse
step would be the coverage lemma.
Effect terms: an evasion revives the phase candidate scoped to
its model (toy clock) and prices the root endpoint as conditional
on A4. No evasion would close the root: constraints jointly
inconsistent with any machine-computed filler.

DOMAIN CENSUS (per object, never averaged):
- D1 evasion clock: actors the singling clock (7 at branchPair,
  8 elsewhere); currency clock-value sparsity of the U spectrum;
  anchor `clockSing`, `evasionBarrier`.
- D2 non-attainability: actors branchPair and arbitrary U codes
  at clock 7; currency the single empty cost (7,1); anchor
  `evasion_not_attainable`.
- D3 simultaneity of the evasion: actors equal clocks/preds;
  currency spec constraint A3; anchor `evasion_simultaneous`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_06. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- The item1_06 schema and pump attainment lemmas (kernel-checked,
  relied on here): prediction - a clock assigning the breaking
  clock value to exactly one code, whose empty query count
  differs from its oracle count, violates A4 while keeping A1.
  Corroborated by construction: `branch_oracle_cost` (7,3) versus
  `branch_empty_cost` (7,1) at the singled-out pair.
- RUN 1617 (read item1_03): staging does not fill slot (ii). The
  evasion is simultaneous in clocks, so it does not even use
  staging; it uses clock non-uniformity, which is modelling
  (single fuel was our choice). Prediction: A3 can hold while
  A4 fails. Corroborated by `evasion_simultaneous` plus
  `evasion_not_attainable`.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (root outcome, scoped):
- Evasion SUCCEEDS, kernel-checked (`lake env lean
  CandidateCoverageShadow.lean` EXIT=0, 0 sorryAx, exact command;
  `evasionBarrier`, `evasion_simultaneous`,
  `evasion_not_attainable` all standard trio). Honest statement:
  the phase form admits a machine-computed inhabitant (toy:
  stipulated singling clock and Qb, costs machine-computed), and
  the coverage theorem "schema implies empty" is FALSE without
  axiom A4 (attainability). A4 is EXTRA: independent of
  A1 machine-grounding + A2 ONE Qb + A3 simultaneity + A5 spec
  parts, with the evasion instance as the separating model.
- Endpoint theorem, final form: A1 + A2 + A3 + A5 + A4 jointly
  inconsistent with a SchemaBarrier (item1_06). Dropping A4, the
  evasion inhabitant exists. A4 derives only under extra clock
  regularity (constant clock, or input-only clock with pump
  closure and clock>input; item1_06), each regularity itself a
  named modelling choice (A4'), not a consequence of grounding.
- Spec-derived axioms: A2 (ONE Qb, RUN 1607/1610), A3
  (simultaneity, RUN 1607 conjunction / RUN 1617 anti-staging),
  A5 (cheap f, bounded violators, nonconstant cost: RUN 1607
  parts). Modelling axioms: A1 (tmCost grounding at TM grade),
  A4/A4' (attainability / clock regularity). The single global
  fuel of TMCodeSlot was one modelling choice; attainability is
  another, and the pump needs it in every regime tested.
- Candidate consequence: C6 engineered clock (item1_03) is this
  evasion at V1; V2 staging and V3 subclass toys evade A4 by
  clock separation and pump exclusion respectively. No phase
  inhabitant is a filler: each violates A4 or A3 by design, and
  the stipulated parts are labelled toy throughout.
- Remaining open (named, not evaded): whether any independently
  motivated clock regularity A4' (short of constancy/input-only)
  both derives attainability and is itself forced by the PPT
  reading of RUN 1607. Deciding experiment: exhibit such a
  regularity with a derivation of A4 from it, or a second evasion
  against it. Stall evidence: none; the root question as posed
  is decided by the evasion instance.
Design/shadow only: no existence claimed for any filler (the
evasion is a toy schema instance, labelled as such), no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: singling-clock evasion, attainability
independence. Not searched: TM2-grade evaluators as schema
instantiations (sister room A territory, named only); checker
constructions for the toy Qbs (finite-table UNKNOWN stands).
