# WATSON loop 13c-04 — Conditional TM2-to-OCode bridge (checker room, item e)

QUESTION: What is the most general honest TM2-to-OCode bridge composable
now, with no fake generality and no duplication of the simulation room's
machines in SlotIIAtom.lean?
Effect terms: an unlabelled bridge would claim a simulation theorem that
does not exist; a missing bridge leaves the two constructivity grades
(13c-01 OCode, 13c-03 TM2) unrelated. The middle path: prove the bridge
from an explicit named hypothesis, and instantiate the hypothesis where
the machines already exist.

DOMAIN CENSUS: D2 checker, grade-transfer sub-gap (actors:
TM2ConstructivePoly exhibits, OCode checkers, tm2Run halt configurations;
currency: conditional composition vs owed simulation; anchor:
TM2SimByOCode hypothesis below, simulation room's compilation work in
SlotIIAtom.lean S26/S27 translation sections as committed at v19).
D3 unchanged. Work in lean/CheckerBridges.lean only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- SlotIIAtom.lean (committed v19, 7540ff2b, read this pass via git log
  and grep): prec translation wired into translateCodeExt at eval grade
  (precTrans_eval), pair/left/right covered, rfind' still none; TM2-side
  prec/rfind' machine compilation remains the simulation room's, in
  progress in their working tree during this pass (their file failed to
  build transiently mid-pass; committed v19 builds EXIT=0). Prediction:
  a general TM2-to-OCode simulation is not yet available to compose
  against. Corroborates the conditional form below.
- FormalPapers Oracle.lean:382-391 (read 13c-03): no TM2-to-code
  simulation is stated there either. Corroborates.

VERDICT (from the figures), increment taken this pass (CheckerBridges.lean):
- TM2SimByOCode (CONDITIONAL named hypothesis): tm on unary encodings is
  simulated by an OCode checker at polynomial fuel in c.1 + c.2, output 0
  iff output stack is [z]. Labelled hypothesis, explicit argument
  everywhere; never claimed proved in general.
- TMConstructivePoly.of_tm2_of_sim (CONDITIONAL bridge, proved from the
  hypothesis): TM2ConstructivePoly S + simulations for all machines
  (hypothesis argument) yields TMConstructivePoly S.
- tm2Run_halt_unique (proved, unconditional): halted configurations are
  step-irreducible (checkerTM2_step_none_of_halted pattern), tm2Run from
  a halted config at positive fuel is none (tm2Run_none_of_halted), runs
  concatenate (tm2Run_add_of_eq), hence any halted reachable configuration
  equals the exhibited halt configuration at the same time. This is the
  determinism content any simulation instance needs.
- tm2SimByOCode_checkerTM2 (instance, unconditional): the hypothesis
  holds for checkerTM2 with chk = embed addCode at the quartic bound, by
  halt uniqueness over tm2_checker_zeroPair plus evaln_addCode.
- Fig 8 :40-42: the general bridge is unreachable-at-budget (simulation
  hypothesis owed), not underivable; the budget item is named exactly.
- Verification: lake build SlotIIAtom EXIT=0 (against committed v19);
  lake env lean CheckerBridges.lean EXIT=0; 0 sorryAx; standard trio.
- Remaining, owed by name: TM2SimByOCode instances for eqChkTM2/leChkTM2
  (need poly OCode eq/le codes); general simulation for arbitrary
  machines (simulation room: TM2 prec/rfind' compilation in
  SlotIIAtom.lean, eval-grade prec translation landed at v19, rfind'
  translation still none). No filler claimed.

Closures searched: SlotIIAtom.lean git log/grep for translation status;
FormalPapers Oracle.lean (13c-03). No P=NP or P not equal NP claim; no
circuit lower bound attempted.
