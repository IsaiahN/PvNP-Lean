# WATSON loop 13c-06 — TM2SimByOCode instances for eq/le and concrete TM2-to-OCode translations (checker room, item e close)

QUESTION: Do the three existing TM2 checker machines each have a proved
OCode simulation, so the TM2-to-OCode direction is unconditional for every
machine that currently exists in-tree?
Effect terms: without instances, the 13c-04 bridge is conditional-only
even where all pieces exist; with them, TM2 exhibits and OCode exhibits
for the same three properties are interconverted by proved theorems.

DOMAIN CENSUS: D2 checker, grade-transfer instances (actors: eqChkTM2,
leChkTM2, eqCode, subCode, halt uniqueness, concrete bridge; currency:
instance discharge vs general hypothesis; anchor: TM2SimByOCode at
13c-04, tm2_eqChecker_sim SlotIIAtom.lean:2699, tm2_leChecker_sim :2952
in pre-v18 numbering). D1/D3 unchanged. Work in
lean/CheckerBridges.lean only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- SlotIIAtom.lean committed v20 (884b13d4, read this pass via git log):
  translateCodeExt is now total (rfind' case wired,
  translateCodeExt_total) and tm2_execute_translateCodeExt composes
  eval_translateCodeExt with PartrecToTM2.tr_eval, giving TM2 execution
  simulation for every Nat code at eval grade (route b; direct route a
  labelled not claimed by that room). Prediction: the OCode-to-TM2
  direction is now available at eval grade to that room's credit, while
  the TM2-to-OCode direction at unary tm2Run grade (our TM2SimByOCode)
  remains a separate obligation. Corroborates the split below; no
  duplication of their machines attempted here.
- FormalPapers Oracle.lean (read 13c-03): no TM2-to-code simulation
  stated. Corroborates.

VERDICT (from the figures), increment taken this pass (CheckerBridges.lean):
- eqChkTM2_step_none_of_halted / leChkTM2_step_none_of_halted: halted
  configurations step-irreducible for both machines.
- evaln_eqCode_poly / evaln_subCode_poly: eqCode/subCode at eqLePoly
  fuel, discharging 13c-05 hypotheses via pair_nested_le.
- tm2SimByOCode_eqChkTM2 (instance, unconditional): embed eqCode at
  eqLePoly simulates eqChkTM2, via halt uniqueness over
  tm2_eqChecker_sim.
- tm2SimByOCode_leChkTM2 (instance, unconditional): embed subCode at
  eqLePoly simulates leChkTM2, via halt uniqueness over
  tm2_leChecker_sim.
- TMConstructivePoly.of_tm2_of_sim' (concrete bridge, proved from its
  single-machine hypothesis argument): exhibit clause + simulation
  instance yields TMConstructivePoly.
- tmConstructivePoly_zeroPair_of_tm2, tmConstructivePoly_eqProp_of_tm2,
  tmConstructivePoly_leProp_of_tm2: proved one-direction TM2-to-OCode
  translations for all three existing properties, composing the 13c-03
  exhibit clauses with the 13c-04/13c-06 simulation instances.
- Fig 6 :32: the three TM2 instruments now return OCode-grade verdicts
  through proved translations; nothing was rebuilt from description.
- Verification: lake build SlotIIAtom EXIT=0 (committed v20); lake env
  lean CheckerBridges.lean EXIT=0; 0 sorryAx; standard trio per
  #print axioms for every new theorem.
- Merge note: SlotIIAtom.lean has been edited by the simulation room
  repeatedly during this pass (v18-v20 landed while 13c-02..06 were in
  flight), so it has NOT been untouched for a full build cycle from this
  room's perspective; CheckerBridges.lean stays banked standalone and a
  merge into SlotIIAtom.lean is the named follow-up for whoever merges
  next. No merge attempted this pass.

Closures searched: SlotIIAtom.lean v20 log/translation status;
FormalPapers Oracle.lean (13c-03 record). No P=NP or P not equal NP
claim; no circuit lower bound attempted.

## Checker room closing state (items from loop 13b list)

- poly-grade of_code bridge: DONE 13c-01 (of_code_poly, of_erase_code).
- query-free side condition for erase route: DONE 13c-01 (explicit
  hypothesis + erase_embed exhibit).
- prec/rfind' fuel invariants: DONE 13c-02 (step recurrences, iteration
  bounds, prec poly corollary).
- TM2ConstructivePoly predicate: DONE 13c-03 (INVENTED predicate, three
  exhibits at linear bounds).
- general pair/comp/prec/rfind' TM2 compilation: simulation room owns;
  eval-grade route b landed at their v20 (tm2_execute_translateCodeExt,
  not duplicated here); direct unary-grade compilation not claimed by
  either room.
- TM2-to-OCode bridge: DONE conditionally in general
  (of_tm2_of_sim, hypothesis TM2SimByOCode owed for arbitrary machines)
  and DONE unconditionally for all three existing machines
  (13c-04 checkerTM2 instance; 13c-06 eq/le instances; concrete bridge
  of_tm2_of_sim' + three translation corollaries).
- Genuinely stalled remainder: the universal simulation hypothesis
  (for all BoolOracleFinTM2 machines) has no composition route in-tree;
  it is owed by a general TM2-to-OCode simulation theorem, opposite
  direction to the simulation room's v20 route b. Existence of any
  filler (D3) remains open and untouched by design.
