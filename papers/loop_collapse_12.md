# WATSON loop collapse_12 - Path A item 2 continued: EBexact2 per-constructor closed forms (kernel); tower-input bound-form growth vs actual guard failure distinguished (kernel instances); general Phi^exact2_prod still open at prec failed-trajectory inputs; persistence UNKNOWN

QUESTION: derive the uniform prec cf-copy closed form
((snd x+1) copies, snd x <= sqrt x on trajectories),
bound comp into prec-headed cf at tower outputs, and
decide Phi^exact2_prod(K) < altQ d at K=3d+4 (explicit
d0) or exhibit a saturation family attaining altQ-scale
empty queries.

DOMAIN CENSUS (per object, never averaged):
- D1 out0Val/stopIdx facts (KERNEL): `out0Val_eq_match`
  (out0Val c x F = OEvalnQ value on success, x on
  failure, via evalB_eq_OEvalnQ). `stopIdx_le_sqrt_rfind`:
  stopIdx cf x F <= sqrt F for all cf x F (success:
  rfind_out_le_sqrt res<=sqrt F; failure: 0). Note raw
  stopIdx is fuel-monotone (loop_10) but a single-fuel
  sqrt cap holds at every fuel.
- D2 straight closed forms (KERNEL): `rankR_straight_zero`
  / `rankP_straight_zero` (straight codes have both
  ranks 0), `Bnd_straight_eq`: Bnd cf F = codeSize cf for
  straight cf. `EBexactStep_straight_le`: EBexactStep
  prev F cf z <= codeSize cf at every input (comp case:
  min term <= Bnd cf (F+1) = codeSize cf). Plus loop_11
  EBexact2Step_straight_le and straight_query_count.
  `EBexact2Step_rfind_straight_le`: straight-headed
  rfind' costs <= (sqrt(F+1)+1)*codeSize cf at every
  input (sum of stopIdx+1 <= sqrt(F+1)+1 terms, each
  EBexactStep <= codeSize cf).
- D3 prec cf-copy closed form (KERNEL):
  `EBexact2Step_prec_le`: EBexact2Step prev F
  (prec cf cg) x <= (sqrt x + 1)*EBexact2Step prev F cf
  (fst x) + (exact sequence sum) + (exact recursive
  term), using snd x <= sqrt x
  (snd_unpair_le_sqrt_local) for the (snd x+1) copy
  factor. On successful trajectories snd x <= sqrt F
  as well (input guard x<=F), and spine_depth_guard
  (loop_06) sharpens nested prec spine inputs to
  F^(1/2^(sd+1)) scale; the uniform form above keeps
  the sqrt x factor, which is the remaining depth
  factor in any closed form (D6).
- D4 tower lower bound, bound-form (KERNEL):
  `EBexact2Step_prec_query_ge`: t+1 <= EBexact2Step
  prev F (prec query query) (pair t t) for all prev F t
  (cf copies (t+1) times EBexact2Step query = 1, plus
  nonnegative sequence/prev terms).
  `EBexact2_comp_prec_tower_lower`: for all k,
  sqVal k + 2 <= EBexact2 (sqVal (k+1)+1)
  (comp (prec query query) (sqCode (k+1))) 0
  (out0Val of sqCode at its success fuel is sqVal
  (k+1) = pair t t, t = sqVal k + 1, via sqCode_eval +
  out0Val_spec). So EBexact2 at tower inputs grows
  like t ~ sqrt(fuel) per prec level as a *value of the
  bound function*, at tower-scale fuel (not product
  fuel of the code size ~6k, where sqCode evaluation
  fails and out0Val defaults to 0).
- D5 actual evaluation at tower inputs (KERNEL instance):
  `tmCost_prec_tower_guard_fail`: tmCost empty 4
  (comp (prec query query) (pair (comp succ succ)
  (comp succ succ))) 0 = (4,0): inner pair outputs
  pair 2 2 = 8 (pair_eq_local computation), prec at 8
  fails its fuel guard (8 > 3, OEvalnQ_none_of_gt), so
  actual empty queries = 0. `EBexact2Step_prec_tower_ge`:
  EBexact2Step prev F (prec query query) 8 >= 3 at
  every prev F. Bound-form value 3 vs actual 0 at the
  same input/fuel shape: the EBexact2Step prec term
  charges (snd+1) cf copies regardless of guard
  failure. Bound weakness at failed trajectories,
  not saturation (loop_09 lesson, now kernel-paired).
- D6 general Phi^exact2_prod(K): NOT proved < altQ for
  all size-K codes at (K,0), and no saturation family
  constructed. Precise remaining blockers:
  (i) prec sequence sums at failed-trajectory inputs:
  seqVal_j = out0Val prec (pair fst j) F defaults to
  pair fst j on failure, so cg terms evaluate
  EBexact2Step cg at pair fst (pair j (pair fst j)),
  inputs ~x^2-scale; nested prec levels square the
  input scale in any input-uniform closed form, while
  on successful trajectories the same inputs are
  guard-bounded (pair fst (pair j i_j) <= F,
  i_j <= sqrt F by prec_rec_le_sqrt). A trajectory-
  restricted closed form (bounding EBexact2Step only
  at inputs arising from successful evals) is the
  missing induction.
  (ii) comp into prec-headed cf: EBexact2Step prec at
  tower yg charges (snd yg + 1) copies (~t at
  yg=pair t t) plus sequence terms, while actual prec
  evaluation at yg either fails the guard (queries 0,
  D5) or runs with snd yg <= sqrt F (D3 factor).
  (iii) No empty family attaining altQ-scale queries
  was found in any tested family (rfindNest actual 1,
  sqCode actual 0, tower-prec actual 0 at guard
  failure); altCode oracle reach (loop_03) remains
  oracle-only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-11. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_sqbound_10.md` lines 1-55 (depth-0
  zero-independence eval_zeroCond, fiber/succ geometry
  sqbound_09, gadget units; their D7 cross-check of
  collapse_10 EBexact/stopIdx). Sister file lemmas
  (eval_zeroCond etc.) not replayed here beyond the
  stopIdx<=sqrt F fact proved independently (D1);
  SquaredBoundShadow.lean not edited.
- Own file: EBexact2 (loop_11), EBexact/stopIdx
  (loop_10), spine_depth_guard (loop_06),
  prec_rec_le_sqrt/rfind_out_le_sqrt (loop_04/05),
  sqCode (loop_07).
- Infrastructure note: SlotIIAtom.olean went missing
  twice during this loop (concurrent sister-room lake
  builds); rebuilt with `lake build SlotIIAtom`
  (build artifacts only, no source edits).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Prec cf-copy closed form: PROVED in factor form
  (kernel D3): (snd x+1) <= sqrt x + 1 copies times
  EBexact2Step cf (fst x), plus exact sequence/recursive
  terms. Straight/rfind'-straight closed forms proved
  (kernel D2).
- Comp into prec-headed cf at tower outputs: bound-form
  growth proved (kernel D4: >= t+1 at pair t t, >=
  sqVal k + 2 for the sqCode-fed comp at tower fuel);
  actual queries at guard-failing tower inputs are 0
  (kernel D5 instance). This is bound weakness at
  failed trajectories, NOT a saturation family.
- Phi^exact2_prod(K) < altQ for all size-K codes:
  NOT proved. No explicit d0 for the general statement;
  witness-level comparisons remain loop_10/11
  (rfindNest witness <=2 < altQ d>=1; comp witness
  <=2k+2 < altQ k>=1, both kernel). Remaining single
  induction named: trajectory-restricted closed form
  (D6(i)): bound EBexact2Step only at inputs arising
  from successful evaluations, where prec sequence
  inputs satisfy pair fst (pair j i_j) <= F and
  i_j <= sqrt F, comp outputs yg satisfy the cg guard
  bounds, and prec cf copies see fst-descent
  (snd<=sqrt x per level, spine_depth_guard sharpening).
- OVERALL: persistence UNKNOWN both directions.
  Minimum stays 7 (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`out0Val_eq_match`, `stopIdx_le_sqrt_rfind`,
  `rankR_straight_zero`, `Bnd_straight_eq`,
  `EBexactStep_straight_le`,
  `EBexact2Step_rfind_straight_le`, `EBexact2Step_prec_le`,
  `EBexact2Step_prec_query_ge`,
  `EBexact2_comp_prec_tower_lower`,
  `tmCost_prec_tower_guard_fail`,
  `EBexact2Step_prec_tower_ge`); earlier native chunks
  unchanged (disclosed in file header). Design/shadow
  only: no filler existence claimed, no P=NP or P!=NP
  claim, no circuit lower bound. SlotIIAtom, docs,
  sister files untouched (only SlotIIAtom.olean
  rebuilt after concurrent-build loss).

REMAINING: trajectory-restricted EBexact2 closed form
(single named induction D6); saturation search at
prec/comp families via actual attainments (not bounds);
M1 comp-cf prec heads in step form; [n+1,n+8] excess
classification; general gated family kernel theorem;
even-K interval union; linear-clock persistence.

Closures searched: per-constructor EBexact2Step closed
forms (straight size, rfind'-straight sqrt*size, prec
sqrt x copy factor - all kernel); tower lower bounds
for EBexact2/EBexact2Step at prec (kernel); actual
guard-failure instance tmCost=0 vs bound>=3 (kernel).
Not searched: trajectory-restricted closed form
(named D6); saturation families beyond rfindNest/
sqCode/tower-prec instances; [n+1,n+8] at (K,0).
