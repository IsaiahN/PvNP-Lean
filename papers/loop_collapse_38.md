# WATSON loop collapse_38 - PHASE 2 fortify (post-verdict fill-in, classification A2 residual): functional route outcome (b) BOUND-FORM CROSSING proved kernel at clock reps (precRight right-nested prec family R_k, codeSize=2k+1; Env5sharp3aux_precRight_ge: (snd+1)^k <= aux prevE F d (R_k) z v for 2k+1<=d, z<=F-1, any prevE/v — visited-input charging at z itself, EBSum prevE dropped; Env5sharp3_precRight_clock_ge: forall t, altQ (2t+1) < Env5sharp3 (6t+7) (R_{3t+3}) 0 at clock rep codeSize*(0+1)=6t+7=3*(2t+1)+4, via one prec step to visited z0=pair 0 (sqrt(6t+6)) then (sqrt+1)^(3t+2) >= 3^(3t+2) >= 3^(2t+2) > altQ). Env5sharp3 functional bound therefore crosses altQ infinitely often at clock reps: it cannot prove GAP-PERSISTS product. NOT saturation: no tmCost attainment >= altQ proved (banked tmCost<=Psi-v5 soundness is upper-only; precRight actual tmCost recursion via round outputs not formalized — named disposition). Per-code maxUpTo instantiation (loop_37 named term) superseded for this family: crossing is prevE-free, no instantiation rescues comparison. Verdict UNKNOWN, minimum stays 7. No P=NP/P!=NP claim (classification scope only).

PHASE 2 LABEL: post-verdict fill-in per synthesis_verdict_02
residue item 2 continued (functional route, loop_37
envelope closure aftermath).

ZOOM DECISION: functional/trajectory stratum. Budgets
charged at visited inputs only (prec maxUpTo visited
z0, rfind stopIdx telescope banked forms), no numeric
envelopes (loop_37 closed that route; not resurrected).

DOMAIN CENSUS (per object, never averaged):
- D1 precRight family (kernel def):
  R_0=query, R_{k+1}=prec query R_k;
  `codeSize_precRight`: codeSize (R_k)=2k+1 (kernel).
- D2 functional lower bound (kernel):
  `Env5sharp3aux_precRight_ge`: forall k prevE F d z v,
  2k+1<=d -> z<=F-1 ->
  (z.unpair.2+1)^k <= Env5sharp3aux prevE F d (R_k) z v.
  Induction on k generalizing prevE F d z v: prec
  clause at depth d+1 >= (snd+1)*maxUpTo cg
  >= (snd+1)*aux(R_k) at same visited input z
  (le_maxUpTo, z<=F-1 guard) >= (snd+1)*(snd+1)^k
  by IH; EBSum prevE term dropped (Nat.le_add_right).
  Trajectory-sensitive: multiplier is snd of the
  actual visited input, cg charged at that input,
  prevE never used (lower bound prevE-free).
- D3 clock crossing (kernel):
  `Env5sharp3_precRight_clock_ge`: forall t,
  altQ (2t+1) < Env5sharp3 (6t+7) (R_{3t+3}) 0.
  Clock rep: codeSize(R_{3t+3})*(0+1)=6t+7
  =3*(2t+1)+4 (d=2t+1 odd branch). Proof: top prec
  step at input 0 (factor snd(0)+1=1) to visited
  z0=pair 0 (sqrt(6t+6)): snd z0=sqrt(6t+6)>=2
  (Nat.le_sqrt.mpr), z0<=6t+6<=F-1 (pair_eq_local:
  0<m branch value m*m+0<=6t+6 via
  Nat.le_sqrt.mp le_rfl; m=0 branch simp);
  D2 at z0 (depth 2*(3t+3)>=2*(3t+2)+1):
  (sqrt(6t+6)+1)^(3t+2) <= aux(R_{3t+2},z0,v)
  <= maxUpTo visited <= Env5sharp3 (6t+7) (R_{3t+3}) 0
  (one prec clause unfolding, codeSize depth
  rewritten 2*(3t+3)+1); numeric chain
  altQ(2t+1) < 3^(2t+2) (altQ_lt_pow3_succ banked)
  <= 3^(3t+2) <= (sqrt(6t+6)+1)^(3t+2).
- D4 actuals disposition: NO saturation claim.
  tmCost<=Psi-v5 (banked) and tmCost<=Env5sharp3
  (loop_35) are upper bounds only; neither proves
  tmCost (R_{3t+3}) 0 (6t+7) >= altQ (2t+1), and
  the crossing above is for the Env5sharp3 bound
  FUNCTION value, not attained cost. Actual
  precRight tmCost recursion (prec rounds via
  query round outputs, snd of round values) was
  not formalized this loop: exact named subterm
  for actuals = prec round-output snd growth
  (query output at visited z0 has snd ~sqrt(z0),
  rounds multiply similarly — actual cost may
  also be large; unproved either direction, and
  irrelevant to bound-form crossing outcome (b)).
  Banked actuals unchanged: precSatCode (K,0),
  nestedRfind (K,3) gap-side; sharp3 route d0=4,
  Psi-v5 route d0=2 unchanged.
- D5 per-code maxUpTo instantiation (loop_37 named
  term): superseded on this family — D2 lower
  bound is prevE-free and charges maxUpTo at the
  visited input z0 directly, so instantiating
  range-P per code cannot lower the functional
  bound below altQ at these reps (value itself
  crosses). Instantiation theorem not formalized;
  disposition named here per task outcome (b).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-37. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Env5sharp3aux prec clause + Env5sharp3 def
  (loop_35), altQ_lt_pow3_succ (banked), pair_eq_local /
  pair_mono_local (banked), Nat.le_sqrt.mp pattern
  (banked line 3903), Env5sharp3aux_le_numeric_tel
  (loop_37, range form — not used in crossing proof,
  which needs lower bounds only).
- papers/loop_collapse_35.md.._37.md; REMAINING_TASKS.md
  Phase 2 (as tasked).
- Sibling rooms' files untouched, not staged
  (pathspec commit used after loop_37 index.lock race).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Functional bound status (task 1): attempted via
  visited charging; result is outcome (b) for the
  Env5sharp3 bound function: at clock reps
  (codeSize*(x+1)=3d+4, F=3d+4) the functional
  bound CROSSES altQ d infinitely often
  (D3, all t, d=2t+1). Hence Env5sharp3 < altQ
  forall clock codes is FALSE as stated for the
  bound function (counterfamily R_{3t+3} at x=0);
  GAP-PERSISTS product via Env5sharp3 bound is
  impossible. GAP-PERSISTS for actual tmCost /
  Psi-v5 remains open (banked routes d0=2/4 on
  tested reps unchanged).
- Saturation disposition: NO saturation proved
  and none claimed (D4). Bound-form crossing
  != saturation.
- Comparison verdict: UNKNOWN, minimum stays 7.
  No filler claim, no P=NP/P!=NP claim.
  Exact remaining named term (verbatim): prec
  round-output snd growth in actual tmCost
  recursion for precRight at visited inputs
  (query round outputs of z0=pair 0 (sqrt(6t+6))
  have snd ~ sqrt(6t+6); whether attained
  tmCost crosses altQ (saturation) or stays
  gap-side is unformalized), and a functional
  bound strictly below Env5sharp3 on precRight
  family (round-output-aware BudOk3 budgets
  charging visited round values, not maxUpTo
  over all z<=F-1 visited maxima).
- Build: serialized via global build-slot wrapper
  (owner=collapse; PSNative stderr pref false
  inside command). Kernel EXIT=0, 0 errors,
  0 sorryAx, axioms standard trio printed for new
  theorems (codeSize_precRight,
  Env5sharp3aux_precRight_ge,
  Env5sharp3_precRight_clock_ge); no native_decide
  added. Build logs deleted after use. Iteration
  fixes (3 builds): pow_succ' direction in
  precRight_ge calc step.

REMAINING: actual tmCost recursion for precRight
(round-output snd growth; saturation vs gap-side
disposition by kernel attainments); round-aware
functional bound below Env5sharp3 on precRight
family; general GAP-PERSISTS via Psi-v5/actual
cost (minimum 6) or saturation family attainments;
altCode empty exact actuals; small-T depth-3
actuals; linear-clock persistence.

Closures searched: functional visited-charging
bound (kernel D2/D3 — crosses, outcome (b));
per-code maxUpTo instantiation (superseded D5,
named); saturation attainments (none proved,
named subterm D4); envelope routes (closed
loop_37, not resurrected).
