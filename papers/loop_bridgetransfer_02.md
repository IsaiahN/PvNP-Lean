# Loop bridgetransfer_02: transfer fired over the landed circuit instantiation and spectra

DECIDES: per beta candidate (size, steps, consumed), whether the
conditional transfer fires as EMPTY-BY-TRANSFER,
CONDITIONALLY-EMPTY (named hypotheses), or FORCED-SHAPE, and the
B1 to B4 discharge status over the landed sister objects.
HOURS: one application pass over landed sister files.
PRIOR CASE: loop_bridgetransfer_01 (BridgeData, T1 to T3),
loop_bridgeinst_01/_02 (BridgeInstShadow), BridgeSpectraShadow
headlines, loop_fintable_03 (FiniteTableCheckerShadow),
loop_tm2table_04 (TM2TableShadow).
ANALOGUE: n/a (application of conditional theorems to named
concrete objects; sister verdicts cited by theorem name).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
Labels below are per beta and per named hypothesis set only.

QUESTION (effect terms): with BridgeInstShadow (concrete Circ,
Alg = Circ x Nat, QbBridge, bridgeBeta) and BridgeSpectraShadow
(per-beta verdicts) landed, which BridgeData fields are discharged,
which are false for the candidate class, and which transfer
verdict fires for each of the size, steps, and consumed betas?

DOMAIN CENSUS (actors: Circ, assignment, evalC accounting
(value, queries, steps), beta candidates, QbBridge; currencies
bits = beta coordinate, actions = queries, unsummed):

- BridgeInstShadow (landed during loop_01, read here):
  Alg = Circ x Nat, assign code i = Nat.testBit code i (:113);
  bridgeBeta p = empty-oracle steps (:406-407); oracleCostBridge
  = (bridgeBeta p, queries under O) (:411-412); QbBridge false
  exactly at (0,1) and (3,6) (:419-420); universalBridge (:436),
  boundedViolatorsBridge N = 10 (:452), costA_bool =
  algCostBridge_bool (:609), breakRelBridge/breakAlgBridge at
  (3,6) (:635, :662), bridgeOracleSlot + bridgeBarrierFree
  concrete (:674-694). TM grade explicitly NO-CONCRETE-CONTENT,
  named GAP_CIRCUIT_TM_GROUNDING (:76-79).
- BridgeSpectraShadow (landed, read here): own Circ stand-in with
  aligned accounting (lazy iteC); Obj = Circ x (Nat -> Bool).
  Headlines: size breaking-attainable, not separated, not
  spectrum-rich, RichPadC false; steps breaking-attainable by
  NOT padding; consumed separated at (3,6), RichPadC false.
- FiniteTableCheckerShadow: tmConstructivePoly_of_falseSet_bool
  (:996) and tmConstructivePoly_of_falseSet (:988): agreement
  forall c, Qb c = false iff c in F discharges B3 at OCode grade.
- TM2TableShadow: tm2ConstructivePoly_of_table (:465) and the
  reject-table corollary (:521): same agreement discharges B3 at
  TM2 grade. Both cited by name, not imported (no library).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the replayed CircApp objects
as the improved instrument (same accounting as the sister
stand-in, costs still returned). Fig 8 :40-42 separates the two
failure kinds in the discharge table: GAP_CIRCUIT_TM_GROUNDING is
underivable-from-slot (go outside: a Circ to OCode coding), while
the RichPadC failures are unreachable-at-budget facts about the
named betas (the term is not in those fibers, proved). Fig 5 :65-66
licenses the B3 agreement lemma as an ordinary bound term, tested
below for the replayed QbBridge shape. WORLD: none opened.

## DISCHARGE TABLE (B1 to B4 over landed objects)

Replay note: BridgeSpectraShadow machinery is replayed in
BridgeTransferShadow.CircApp (Circ, evalC, sizeC, queries/steps
bounds, oracleChain/notChain gadgets, frozen-clock boundary,
RichPadC, the three beta verdicts), with one proof repair (iteC
reduction lemmas added where the replayed simp set did not reduce
the branch). BridgeInstShadow is cited by theorem name (Alg-level
oracle, Nat-code assignments); accounting alignment is by the
sister header (same Circ/evalC, lazy iteC), and every bound used
here is quantified over all assignments, so the Nat-code
restriction in BridgeInst does not weaken the verdicts.

- B0 coding retraction (encode/decode to OCode x Nat): OPEN.
  No Circ to OCode coding exists in either sister file. BridgeData
  as stated is therefore NOT instantiated; the fired verdicts
  below are over CircApp objects directly, at index-oracle grade.
- B1 primary (tm_grounded, TM-BETA tmCost form): FALSE-FOR-CANDIDATE-CLASS
  as stated for circuits. BridgeInstShadow :76-79: NO-CONCRETE-CONTENT
  at TM grade, named GAP_CIRCUIT_TM_GROUNDING. Missing lemma
  (exact): a coding Circ -> OCode preserving value, steps, and
  queries under relabelled oracles, with beta transported.
  B1 variant (consumed costFun/evalB2 form): CONDITIONAL on the
  same coding; the frozen-empty shape itself is PROVED at circuit
  grade (b1_consumed_grounded, b1_size_grounded below, both rfl).
- B1 steps frozen form: FALSE, kernel counterexample
  (b1_steps_not_frozen): branchCirc has empty steps 3 and
  always-true steps 7, so no frozen beta represents costSteps.
- B2 costA_bool: PROVED in sister (Alg-oracle grade):
  BridgeInstShadow.algCostBridge_bool (:609), via clamped
  algebraic evaluator AevalC_bool_embed (:562). Over the replayed
  index-oracle objects here: OPEN, predicate CircCostABool stated,
  no algebraic evaluator replayed from Spectra.
- B3 checker: CONDITIONAL. Agreement lemma PROVED here for the
  replayed QbBridge shape (qBridge_false_iff, qBridge_true_iff_not_mem:
  forall c, qBridge c = false iff c in [(0,1),(3,6)]). Discharge
  route by name: FiniteTableCheckerShadow.tmConstructivePoly_of_falseSet_bool
  (OCode grade) and TM2TableShadow reject-table corollary (TM2
  grade), once the sister QbBridge is identified with qBridge
  (definitionally identical text; identification is by inspection,
  not kernel-checked across files). Generic transfer here:
  tmConstructivePoly_of_checkerOf, checkerOf_congr.
- B4 status:
  - size (kappaSize): PROVED breaking-attainable
    (CircApp.size_attainableBreaking), PROVED not separated,
    PROVED not spectrum-rich, PROVED not RichPadC
    (CircApp.size_not_richPadC). Sister mirror:
    BridgeInstShadow.no_break_sizeBeta (:510).
  - steps (run-measured): PROVED breaking-attainable
    (CircApp.steps_attainableBreaking); no frozen beta (above).
  - consumed (kappaCons = bridgeBeta shape): PROVED separated
    (CircApp.consumed_separated at (3,6)), PROVED not
    breaking-attainable, PROVED not RichPadC
    (CircApp.consumed_not_richPadC). Sister mirror:
    BridgeInstShadow.branchCirc_beta = 3 (:625),
    breakRelBridge at (3,6) (:635).

## FIRED VERDICTS (per beta)

- size: EMPTY-BY-TRANSFER (breaking form), theorem size_no_barrier.
  Literal T1 does NOT fire (RichPadC false, proved); the discharged
  substitute is breaking attainability via queries_le_size.
  Named hypothesis consumed: universality over empty size costs.
  Matches sister BridgeInstShadow.no_break_sizeBeta.
- steps: EMPTY-BY-TRANSFER (run-measured form), theorem
  steps_no_barrier. Named hypothesis: universality over empty
  steps costs. Frozen-beta B1 is FALSE (counterexample above), so
  no frozen-clock transfer is claimed.
- consumed: FORCED-SHAPE, theorems consumed_forced_shape and
  qBridge_forced_shape (instantiated at the replayed QbBridge:
  finite false set, gap (3,6) oracle-attained at branchCirc, no
  empty kappaCons-fiber witness at beta 3, cheap violator (0,1),
  break costs below bound). No emptiness concluded. This is the
  T2 shape: attainability fails, impossibility does not transfer,
  and the sister concrete filler (bridgeBarrierFree) is exactly
  the forced shape (false set {(0,1),(3,6)}, N = 10).
- CONDITIONALLY-EMPTY summary: size and steps are empty under
  their universality hypotheses alone (discharge complete at
  circuit grade); consumed is not empty and cannot be made empty
  by T1, since its RichPad hypothesis is FALSE (proved). The
  remaining CONDITIONAL layer for all three is B0/B1: no
  BridgeData (OCode/tmCost grade) instantiation exists until
  GAP_CIRCUIT_TM_GROUNDING is supplied.

Kernel: lake env lean BridgeTransferShadow.lean (from lean/)
EXIT=0; standard trio or subset on all audited theorems
(including CircApp verdicts, b1_steps_not_frozen,
size_no_barrier, steps_no_barrier, consumed_forced_shape,
qBridge_false_iff, qBridge_forced_shape); 0 sorryAx; no
native_decide in this file.

## VERDICT

Application complete at circuit grade: B1 frozen shapes PROVED
(size/consumed) and frozen steps FALSE; B1 tmCost form
FALSE-FOR-CANDIDATE-CLASS pending GAP_CIRCUIT_TM_GROUNDING; B2
PROVED in sister at Alg grade, OPEN over replayed objects; B3
agreement PROVED for replayed shape, CONDITIONAL on named sister
checker theorems plus definitional identification; B4 discharged
per beta (size breaking-attainable/RichPad false; steps
run-measured attainable; consumed separated/RichPad false).
Fired: size EMPTY-BY-TRANSFER, steps EMPTY-BY-TRANSFER,
consumed FORCED-SHAPE. No unconditional concrete BridgeData
claim; no P=NP/P!=NP claim; no circuit lower bound. Sister files
untouched (BridgeInstShadow, BridgeSpectraShadow,
FiniteTableCheckerShadow, TM2TableShadow read only; their
uncommitted tree state is not this loop's to commit).

Closures searched: all three beta verdicts replayed kernel-green;
B1 frozen counterexample; B3 agreement for QbBridge shape; T2
shape instantiated at qBridge. Not searched: Circ to OCode coding
(GAP_CIRCUIT_TM_GROUNDING), algebraic evaluator over replayed
index-oracle objects, import-level B3 application.
