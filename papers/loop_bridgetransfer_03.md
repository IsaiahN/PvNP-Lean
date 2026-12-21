# Loop bridgetransfer_03: B3 discharged modulo rfl identification, B1 oracle-free discharged, verdicts refired

DECIDES: updated B1 and B3 discharge status over the landed
fintable_04, tm2table_05, bridgecoding_01 and bridgecandidate_01
objects, and the refired per-beta verdicts with the reverse coding
direction still open.
HOURS: one update pass; sister files read only.
PRIOR CASE: loop_bridgetransfer_01/_02 (BridgeData, T1 to T3,
application with B1 false-for-candidate and B3 conditional),
loop_bridgecoding_01 (B0 route a, B1 fragments),
loop_bridgecandidate_01 (candidate complete at B-consumed).
ANALOGUE: n/a (discharge update; transport across pointwise Qb
equality is the SlotIIAtom section 25/31 unfold pattern).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
Conditional labels preserved exactly as stated below.

QUESTION (effect terms): fintable_04 and tm2table_05 landed
concrete checkers for the bridge Qb, bridgecoding_01 landed a Nat
coding with the oracle-free B1 discharge and a named oracle
fragment gap, and bridgecandidate_01 landed a complete candidate
at the consumed beta. Which BridgeData fields are now discharged
(kernel, here or by named sister theorem), which are false, and
which remain conditional, per beta?

DOMAIN CENSUS (actors: qBBridgeReplay/QbBridge/qBridge spellings,
carrier slotBridgeQb, Circ coding encode/decode, oracle-free
fragment, embed codes; currencies bits/actions unsummed):

- FiniteTableCheckerShadow (fintable_04 landed): bridgeFalseTable
  [(0,1),(3,6)] (:1113), qBBridgeReplay (:1117), slotBridgeQb
  carrier via falsePairSlot (:1128),
  tmConstructivePoly_slotBridgeQb (:1151) standard trio.
- TM2TableShadow (tm2table_05 landed): qBBridgeReplay (:805),
  slotBridgeQb (:817), tm2ConstructivePoly_slotBridgeQb (:829)
  at p = X + 1, steps a + b + 2.
- BridgeInstShadow: QbBridge (:420), bridgeOracleSlot (:674),
  algCostBridge_bool (:609).
- BridgeCodingShadow (bridgecoding_01): encode/decodeAux/decode
  (:246-278), decode_encode (:341), exists_evalCode (:738),
  evalCode_tm2 (:759), embed_snd_eq_zero (:779), embed_tmCost
  (:916), oracleFree (:928), queries_eq_zero_of_oracleFree (:939),
  b1_oracleFree_discharged (:977), b1_oracle_fragment_gap (:995).
- BridgeCandidateShadow (bridgecandidate_01): concrete candidate
  complete at B-consumed (CircBetaBarrierSlot, P-concrete*
  frozen-empty clause, false-set {(0,1),(3,6)}, f = (0,1), N = 10).
- This file loop_02 additions: qBridge (:419 replay shape),
  CheckerOf, b1_steps_not_frozen. SlotIIAtom imported:
  TMConstructivePoly section 25 (:3055), TM2ConstructivePoly
  section 31 (:4127), tmCost section 11.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the rfl identification as an
instrument improvement only (same checker returned, carrier slot
improved); it derives nothing new. Fig 8 :40-42 separates the
remaining gaps: the oracle-fragment tmCost mismatch is
unreachable-at-budget for the embed route (term not found, not
proved impossible), while the reverse coding direction is
underivable from route a alone (go outside: a surjectivity coding
is owed). Fig 5 :65-66 licenses GAP_ORACLE_FRAGMENT as a bound
ordinary term (stated exactly, then proved for this route).
Triangulated across three low-overlap lines, one Tether pool.
WORLD: none opened this loop (bridgecoding_01 opened the clone;
cited there, not reopened).

## 1. B3 DISCHARGE UPDATE (identification: DEFEQ BY RFL)

All four Qb spellings are textually identical lambdas
`fun c => !(c = (0, 1) || c = (3, 6))`: BridgeInstShadow QbBridge
(:420), FiniteTable qBBridgeReplay (:1117), TM2Table
qBBridgeReplay (:805), this file qBridge (loop_02). New kernel
lemmas in BridgeTransferShadow: qBBridgeReplay and qBbridgeInstForm
replayed verbatim; qBridge_eq_qBBridgeReplay : qBridge =
qBBridgeReplay := rfl (no axioms); qBBridgeReplay_eq_qBbridgeInstForm
:= rfl. Transport across pointwise Qb equality proved by unfolding
sections 25/31: tmConstructivePoly_congr_Qb, tm2ConstructivePoly_congr_Qb,
checkerOf_congr (loop_02), tmConstructivePoly_of_checkerOf,
tm2ConstructivePoly_of_tm2CheckerOf (new TM2CheckerOf predicate).
Instantiated forms, CONDITIONAL on the named sister exhibits
(stated exactly as CheckerOf/TM2CheckerOf of qBBridgeReplay;
discharged in tree by FiniteTableCheckerShadow
tmConstructivePoly_slotBridgeQb :1151, whose carrier slotBridgeQb
has Qb = qBBridgeReplay by the falsePairSlot construction, and
TM2TableShadow.tm2ConstructivePoly_slotBridgeQb :829):
b3_occode_instantiated, b3_tm2_instantiated. So B3 status:
DISCHARGED modulo (i) the rfl identification (kernel, axiom-free)
and (ii) import-level citation of the two named sister theorems
(shadow files are not libraries in this repo; nothing is
re-proved here). The agreement lemma itself was already proved in
loop_02 (qBridge_false_iff, qBridge_true_iff_not_mem).

## 2. B1 UPDATE (bridgecoding_01 incorporated)

- B0 coding (route a): replayed in CircApp from
  BridgeCodingShadow section 2 (encode :246, decodeAux :258,
  decode :278, decodeAux_encode :280, decode_encode :341,
  encode_injective :345). Restated: b0_decode_encode_circApp.
  Direction discharged: decode o encode = id on Circ (kernel).
  Direction still OPEN: BridgeData.encode_decode (surjectivity
  onto all of OCode x Nat) is NOT discharged and NOT claimed;
  embed-route codings land in a proper subset of OCode.
- B1 oracle-free fragment: DISCHARGED at circuit grade.
  Replayed: oracleFree (:928), queries_eq_zero_of_oracleFree
  (:939, propext only here), CodingReplay.embed_snd_eq_zero
  (:779) and embed_tmCost (:916) verbatim. New theorem
  b1_oracleFree_discharged_circApp: oracle-free c gives an embed
  code with costK kappaCons O (c,a) = tmCost O' (kappaCons (c,a))
  (embed code) x for all O, O', x. (Any embed code works by
  embed_tmCost; the sister proof takes its code from exists_evalCode.)
- B1 oracle fragment: GAP_ORACLE_FRAGMENT stated exactly as
  BridgeCodingShadow.b1_oracle_fragment_gap (:995) in CircApp
  replay form (tmCost at fuel kappaCons(branchCirc) via any embed
  code is not the always-true cost (3,6)) and PROVED here as
  gap_oracle_fragment_proved via CodingReplay.embed_tmCost.
  Status: proved mismatch for the embed coding route; NOT an
  impossibility for arbitrary query-counting codings. The full
  BridgeData B1 (tm_grounded) and B1-variant (consumed costFun
  form) therefore stand: DISCHARGED for the oracle-free fragment,
  CONDITIONAL on a query-counting coding (the named GAP) outside it.
- B1 frozen shapes: size/consumed rfl (loop_02, unchanged);
  steps frozen FALSE (b1_steps_not_frozen, loop_02; sister mirror
  BridgeCodingShadow.steps_not_frozen_bridge :221).

## 3. REFIRRED VERDICTS (updated discharge table)

- B0: decode_encode DISCHARGED (route a, kernel); encode_decode
  OPEN. Full BridgeData instantiation still blocked on B0 reverse.
- B1: oracle-free tmCost DISCHARGED (above); oracle fragment
  CONDITIONAL on GAP_ORACLE_FRAGMENT resolution (query-counting
  coding owed); size/consumed frozen rfl; steps frozen FALSE.
- B2: PROVED in sister BridgeInstShadow.algCostBridge_bool
  (Alg-oracle grade); OPEN over replayed index-oracle objects.
- B3: DISCHARGED modulo rfl identification + named sister checker
  theorems (section 1 above), at both OCode and TM2 grades.
- B4: spectra verdicts unchanged (loop_02): size breaking-
  attainable + RichPadC false; steps run-measured attainable;
  consumed separated at (3,6) + RichPadC false.

Verdicts per beta (restated, hypotheses named):
- size: EMPTY-BY-TRANSFER (breaking form, size_no_barrier):
  no concrete barrier instance at size beta for any Qb universal
  over empty size costs, all fragments included (the proof uses
  only queries_le_size + the gadget spectrum). B3/B1 updates do
  not weaken this; it is unconditional over its named universality
  hypothesis at circuit grade.
- steps: EMPTY-BY-TRANSFER (run-measured form, steps_no_barrier):
  same shape over empty steps costs. Frozen-beta B1 remains FALSE.
- consumed: FORCED-SHAPE (consumed_forced_shape,
  qBridge_forced_shape): finite false-set, gap (3,6) witnessed,
  no empty fiber witness. Candidate EXISTS at this beta and grade:
  bridgecandidate_01 CircBetaBarrierSlot complete, and
  BridgeInstShadow.bridgeBarrierFree concrete at OracleSlot grade.
  Conditional boundary preserved: full BridgeData (tmCost form)
  at consumed beta remains CONDITIONAL on GAP_ORACLE_FRAGMENT
  (oracle fragment grounding) and on B0 reverse; the candidate's
  P-concrete* clause is the section 38-style replacement, exactly
  as labelled there (FILLER-UNDER-EXTENDED-SPEC, EXT-G + P-concrete*).

Unconditional statement now available (circuit grade, index
oracle): no concrete barrier instance at size or steps beta under
the named universality hypotheses; at consumed beta every filler
has the forced finite shape and concrete fillers exist at
OracleSlot/barrier grade (sister theorems cited). At full
BridgeData/tmCost grade: CONDITIONALLY-EMPTY at size/steps
pending the same universality hypotheses and B0 reverse, and
CONDITIONAL on GAP_ORACLE_FRAGMENT at consumed.

Kernel: lake env lean BridgeTransferShadow.lean (from lean/)
EXIT=0; audited: qBridge_eq_qBBridgeReplay (no axioms),
tmConstructivePoly_congr_Qb, tm2ConstructivePoly_congr_Qb,
b3_occode_instantiated, b3_tm2_instantiated, CodingReplay.embed_tmCost,
CircApp.decode_encode, CircApp.queries_eq_zero_of_oracleFree
(propext), gap_oracle_fragment_proved,
b1_oracleFree_discharged_circApp, b0_decode_encode_circApp
(standard trio where evaluator lemmas intrude); 0 sorryAx in file;
no native_decide added. Sister files read only, not edited.

## VERDICT

Work item 4 complete: B3 discharged modulo rfl identification and
named sister checker theorems (exact names above); B1 discharged
for the oracle-free fragment with GAP_ORACLE_FRAGMENT stated and
proved for the embed route, conditional boundary preserved for
the oracle fragment; B0 route-a decode_encode discharged,
encode_decode OPEN; verdicts refired (size/steps
EMPTY-BY-TRANSFER, consumed FORCED-SHAPE with concrete candidate
in sister). No P=NP/P!=NP claim, no circuit lower bound, no
filler claim beyond the sister-labelled candidate.

Closures searched: rfl identification across all four Qb spellings;
pointwise-Qb transport at both grades; embed query-zero replay;
Nat coding replay; oracle-free tmCost discharge; oracle gap
re-proof. Not searched: query-counting OCode coding resolving
GAP_ORACLE_FRAGMENT; surjective B0 coding (encode_decode);
import-level B3 application (shadow files are not libraries).
