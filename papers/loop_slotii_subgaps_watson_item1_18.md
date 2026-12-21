# WATSON loop item1_18 - secondary classes: N3 size-clock and N4 consumed-clock complete variants

QUESTION: Candidates N3 (size clock, AEvalnQ algCost) and N4
(consumed clock, evalB2A algCost): are all TM-mirrored fields
kernel-green in single instances, upgrading the item1_08/11
toys (stipulated algCost) to evaluator-defined candidates?
Effect terms: secondary classes are where attainability is
independent (item1_08/11), so complete variants there are the
ceiling objects: they show exactly which fields remain
stipulated (Qb finite sets, clocks) versus computed
(oracleCost, algCost evaluators). If algCost evaluators could
not be built, the toys would stay stipulation-grade.

DOMAIN CENSUS (per candidate, never averaged):
- D1 N3 fields: actors sizeClock, AEvalnQ, AtStar witness
  rfind'(pair(query,query)); currency (4,4) spectrum gap;
  anchor candidateN3, AEvalnQ_atStar_size4 (some(1,4)).
- D2 N4 fields: actors evalB2A (Int consumed evaluator),
  AtLoop (2 below 15); currency (4,16) gap; anchor candidateN4,
  evalB2A_atLoop (exists consumed, queries 16), loop_oracle_cost.
- D3 bool embeddings: actors AEvalnQ_bool_embed (item1_16),
  evalB2A_bool_embed (this loop); currency costA_bool; anchor
  algCostSizeEv/algCostCons theorems.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-17. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Compiled AEvalnQ search this loop (probe counts, removed):
  AtStar pattern (2 at query 0) attains queries=4 at size 4
  for 5 code/input pairs; index identification gave
  rfind'(pair(query,query)) at input 0 (pair queries at 0,0
  return 2,2; second iteration returns 0,0 stop; total 4).
  Prediction from item1_14/17 value-2 downstream visibility:
  corroborated, kernel-proved as AEvalnQ_atStar_size4.
- evalB2A loop witness (this loop): compiled #eval value
  some(15,16,64) confirmed the consumed count before the
  kernel simp+decide proof (evalB2A_atLoop, existential form).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per candidate, per field):
- N3 (size clock): CANDIDATE-COMPLETE (variant). Fields:
  tmU/tmB PASS, universal PASS (size4 spectrum, disclosed
  native_decide chunk from item1_08 inside dependency chain),
  hf PASS at f=(0,1), two/nonconstant PASS (inherited fields
  rechecked in instance), costA_bool PASS (AEvalnQ_bool_embed),
  breakRel PASS (witness_oracle_cost), breakAlg PASS
  (AtStar AEval witness above), bounded PASS (N=9).
  Axioms: standard trio plus the disclosed native_decide
  axiom of size4_all_ok in its dependency chain - stated here
  and in the ledger, not hidden. SPEC-CHANGE vs SIM.
- N4 (consumed clock): CANDIDATE-COMPLETE (variant). Fields:
  tm_consistent PASS (costFun definitional), universal PASS
  (costFun_empty_ne bound), hf PASS f=(0,1), two PASS,
  nonconstant PASS (clockFun loopPair=4 vs zero=1),
  costA_bool PASS (evalB2A_bool_embed, kernel),
  breakRel PASS (loop_oracle_cost (4,16)), breakAlg PASS
  (AtLoop evalB2A witness queries 16), bounded PASS (N=21).
  All standard trio. Consumed-clock slot form is a variant
  structure defined in this loop (oracleCost:=costFun,
  evaluator fuel allotment separate from consumed clock).
- Both: no filler claim for slot (ii) (variant forms,
  RUN 1617 caveat where staging/class forms differ; N3/N4 are
  simultaneous one-Qb instances of size/consumed clocks).
  Checker obligations on paper only (finite false sets).
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx. Design/shadow only: no P=NP or P!=NP claim, no
circuit lower bound. Docs/matrix/ledger updated this loop.

Closures searched: AEvalnQ size-4 witness (compiled search +
kernel proof), evalB2A evaluator + bool embedding + loop
witness. Not searched this loop: checker instantiations,
TM2-full slot (sister room, PENDING in matrix).
