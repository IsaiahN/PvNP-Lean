# WATSON loop collapse_39 - PHASE 2 fortify (post-verdict fill-in, classification A2 residual): precRight actuals GAP-SIDE at clock reps (precRight_eval_pair_zero E0 snd0 eval=(0,1); precRight_eval_succ_one m=0 eval=(0,3); tmCost_precRight_snd0_le_one tmCost<=1 at snd0 inputs; tmCost_precRight_clock_lt clock actual (6t+7,1) cost 1 < altQ forall t — NO saturation, round-output snd collapses to 0 under actual query semantics at visited inputs); sharp4 round-aware functional defined + BudOk4 admissible (roundInp via out0Val, Env5sharp4aux prec clause mirrors actual single-step recursion: snd0 -> cf only, else cf + prevE at pair a y + cg at roundInp; BudOk4_of_stopSumB4 kernel); family soundness at snd0 inputs (tmCost_le_Env5sharp4_precRight_snd0 kernel); sharp4 clock evaluation =1 < altQ forall t (Env5sharp4_precRight_clock_lt). CORRECTION DISCLOSURE: draft E1 (cost 3 at all snd=m+1) and tmCost<=3 (all inputs) statements were FALSE and were replaced before landing: OEvalnQ prec recurses on snd predecessor (Nat.rec on snd, fuel-1), so attained cost grows with snd (levels m+1 cf evals + cg rounds); correct statements are E0 (snd0), E1 at m=0 only, snd0 tmCost<=1. General-codes sharp4 soundness NOT proved. Verdict UNKNOWN, minimum stays 7. No P=NP/P!=NP claim.

CORRECTION NOTE (user, 2026-12-22, during this loop):
literal P=NP settlement is the critical path; v4 asserted
theorem is a milestone, not the endpoint. Finish current
loop (collapse_39) to its done-when, then STOP — no
collapse_40 until main signals settlement-route relevance.
Slot priority to settlement census room (builds via
wrapper only, waits between attempts respected).

ZOOM DECISION: actual-trajectory stratum. Round inputs
charged as they actually occur (pair a (pair n i),
n=snd predecessor, i=lower-level output), not over
all z<=F-1 (loop_38 phantom maxima).

DOMAIN CENSUS (per object, never averaged):
- D1 precRight actual eval equations (kernel):
  `precRight_eval_pair_zero` (E0): forall k G a,
  a<=G -> pair a 0<=G ->
  OEvalnQ empty (G+1) (precRight k) (pair a 0)
  = some (0,1) (snd0 branch: cf=query at a).
  `precRight_eval_succ_one`: forall k G a,
  a<=G+1 -> pair a 0<=G -> pair a 1<=G+1 ->
  OEvalnQ empty (G+2) (precRight (k+1)) (pair a 1)
  = some (0,3) (cf query 1 + recursive snd0 1 +
  cg R_k at round pair a (pair 0 0)=pair a 0, E0).
  NOTE (correction): general-m cost-3 form is
  false (see header); prec recursion on snd
  predecessor makes cost grow with snd.
  `tmCost_precRight_snd0_le_one` (kernel):
  forall k F a, (tmCost empty F (R_k) (pair a 0)).2<=1
  (eval-cases: none->0; some+E0->1; guard fails via
  OEvalnQ_none_of_gt / prec_eval_levels cf-exists
  contrapositive).
  `tmCost_precRight_clock_lt` (kernel):
  forall t, (tmCost empty (6t+7) (R_{3t+3}) 0).2
  < altQ (2t+1) (actual clock cost =1 by E0 at
  a=0,G=6t+6; altQ>1 via altQ_eq + 3<=3^(2t+1)).
  ACTUALS DISPOSITION: gap-side at clock reps,
  no saturation (attained cost 1 at clock input;
  round outputs y=cf(a)=0, i=0, round snd=pair 0 0
  snd =0 along actual trajectory from input 0).
- D2 sharp4 definitions (kernel defs):
  `roundInp F cf cg x` = pair (fst x) (pair
  (out0Val cf (fst x) F) (out0Val (prec cf cg)
  (pair (fst x) (out0Val cf (fst x) F)) (F-1)))
  — NOTE: roundInp as defined here uses cf-output
  form (evalB-style round input); OEvalnQ actual
  round input at level (m+1) is pair a (pair m i)
  with i lower-level output (m = snd predecessor).
  On precRight family both coincide at visited
  inputs in the snd0/success cases used below
  (out0Val query =0 under guards, outputs 0);
  general-codes identification is part of the
  remaining soundness term (D4).
  `BudOk4`: prec clause = cf budget at fst AND
  (snd=0 OR cg budget at roundInp); other clauses
  as BudOk3. `stopSumB4`: prec clause max(cf
  budget, if snd=0 then 0 else cg budget at
  roundInp). `BudOk4_of_stopSumB4` (kernel):
  stopSumB4<=v -> BudOk4 v (prec case via
  le_max_left + if_neg at roundInp).
  `Env5sharp4aux`/`Env5sharp4`: prec clause
  snd0 -> cf aux only; else cf aux + prevE at
  pair fst (out0Val cf fst F) + cg aux at
  roundInp. `Env5sharp4aux_query_eq_one` (kernel,
  depth>=1 query aux=1).
- D3 sharp4 on precRight (kernel):
  `Env5sharp4aux_precRight_ge_one`: aux4>=1 on
  family (2k+1<=d). `Env5sharp4_precRight_snd0_eq_one`:
  Env5sharp4 (F+1) (precRight k) x =1 whenever
  snd x=0 (snd0 clause -> query aux=1).
  `tmCost_le_Env5sharp4_precRight_snd0` (kernel
  family soundness at snd0 inputs):
  tmCost (pair a 0) <= Env5sharp4 (pair a 0)
  (fuel0 case tmCost_zero; succ case snd0 eq_one
  + D1 snd0 cost <=1).
  `Env5sharp4_precRight_clock_lt` (kernel):
  Env5sharp4 (6t+7) (R_{3t+3}) 0 =1 < altQ (2t+1)
  forall t. Sharp4 evaluation on family at clock:
  PASS (< altQ, value 1).
- D4 general soundness: NOT proved. Exact
  remaining term (verbatim): general
  tmCost<=Env5sharp4 for arbitrary codes (prec
  case qb+qi+qz decomposition against roundInp
  budgets via prec_eval_levels, with OEvalnQ
  snd-predecessor round input pair a (pair n i)
  identified against BudOk4 roundInp cf-output
  form; pair/comp/rfind cases analogous to
  eval_empty_le_Psi-v5_aux). Family (precRight)
  snd0 soundness proved (D3); snd>=1 family
  soundness via recursion equation not formalized.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-38. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: evalB prec clause + prec_eval_levels
  (lines 330/19204), OEvalnQ_none_of_gt (banked),
  query_eval_zero + rfindPrecChain_tmCost simp
  patterns (banked), out0Val/out0Val_spec (banked),
  precRight/codeSize_precRight + Env5sharp3aux
  precRight_ge (loop_38), BudOk3_of_stopSumB3
  pattern (loop_35, adapted to BudOk4).
- papers/loop_collapse_35.md.._38.md; REMAINING_TASKS.md
  Phase 2 (as tasked); user correction note above.
- Sibling rooms' files untouched, not staged
  (pathspec commit per loop_37 index.lock lesson).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- precRight actuals: GAP-SIDE at clock reps,
  kernel (D1 clock cost 1 < altQ forall t). No
  saturation family from precRight (attained
  tmCost at clock input 0 is 1; round-output snd
  along actual trajectory from 0 is 0).
- Sharp4 status: definitions + BudOk4 admissibility
  kernel (D2); family soundness at snd0 inputs
  kernel (D3); sharp4 clock evaluation PASS
  (=1 < altQ forall t, D3). General-codes
  soundness NOT proved (D4 named term verbatim).
- Comparison: UNKNOWN, minimum stays 7. Neither
  GAP-PERSISTS product (general sharp4 comparison
  not established; Env5sharp3 bound-form crossing
  loop_38 stands for that bound function) nor
  SATURATION (no tmCost attainment >= altQ).
  No filler claim, no P=NP/P!=NP claim.
- Build: serialized via global build-slot wrapper
  (owner=collapse; slot priority to settlement
  census / P-critical rooms respected — two
  RELEASE-REFUSED waits and one wrong-workdir
  instant-fail rerun disclosed here, no tight
  retry loop). Kernel EXIT=0, 0 errors, 0 sorryAx,
  axioms standard trio printed for new theorems
  (precRight_eval_pair_zero, precRight_eval_succ_one,
  tmCost_precRight_snd0_le_one,
  tmCost_precRight_clock_lt, out0Val_query_of_le,
  out0Val_precRight_pair_zero, BudOk4_of_stopSumB4,
  Env5sharp4aux_precRight_ge_one,
  Env5sharp4_precRight_snd0_eq_one,
  tmCost_le_Env5sharp4_precRight_snd0,
  Env5sharp4_precRight_clock_lt;
  Env5sharp4aux_query_eq_one transitive via
  ge_one/snd0 prints); no native_decide added
  (no decide used). Build logs deleted after use.

REMAINING: general tmCost<=Env5sharp4 soundness
(D4 verbatim term); OEvalnQ snd-predecessor round
identification vs BudOk4 roundInp for arbitrary
cf/cg; sharp4 comparison forall clock codes
(GAP-PERSISTS minimum 6) or saturation attainments
on other families; altCode empty exact actuals;
small-T depth-3 actuals; linear-clock persistence.
Per correction note: NO collapse_40 starts until
main signals settlement-route relevance.

Closures searched: precRight actual eval equations
(kernel D1, corrected E1/tmCost<=3 drafts replaced);
clock actuals budget (kernel, cost 1 gap-side);
sharp4 round-aware defs + BudOk4 admissibility
(kernel D2); family snd0 soundness + clock
evaluation (kernel D3); general sharp4 soundness
and forall-codes comparison (NOT proved, D4 named
term); saturation on precRight (refuted at clock
input: attained cost 1).
