# WATSON loop collapse_26 - ZOOM visited-input budgets: nested-prec budget recursion eliminated (Env4/Env4aux envelope with sqrt-descent cf budgets, Psi-v4 <= Env4 kernel fuel+code induction) and EBT2 joint-snd visited envelope (EnvE2/EnvE2aux mirroring EBT2Step with exact PsiU2 terms, EBT2 <= EnvE2 kernel); but Psi-v4 bound-form CROSSES altQ at product clock via inherited EBT2 rfind term (kernel lower bound: rfind' (prec query (precChain (3t+2))) at pair 0 1, K=12t+16=3(4t+4)+4, Psi-v4 >= altQ(4t+4) forall t>=1 via EBT2 prec snd*PsiU2 cg term and PsiU2_precChain >= (K+2)^d) while actual tmCost=(K,3) (kernel eval); verdict UNKNOWN, exact term = EBT2 rfind sum inherited verbatim by Psi-v4; minimum stays 7

DIAL-OR-ZOOM DECISION: ZOOM (structural). Uniform
budgets (loop_25 EnvPrec) replaced by visited-input
budgets recursed along cf chains with sqrt-descent
(fst/snd of a visited input <= sqrt of its bound).

DOMAIN CENSUS (per object, never averaged):
- D1 EBprecG_le_sum_at (kernel): loop_25's
  EBprecG_le_sum with hf only at the single visited
  cf input a = fst x and hg only at guarded cg inputs
  y <= F-1. No uniform ∀y budget anywhere.
- D2 EBT2 visited envelope (kernel): `EnvE2aux prevE F d`
  mirrors EBT2Step clause-by-clause on codeSize budget
  d: pair sum; comp cg + exact `PsiU2 cf (F+1)`;
  prec `(m+1)*aux cf (sqrt B) (sqrt sqrt B)
  + m*PsiU2 cg (F+1) + (if m=0 then 0 else prevE prec B (m-1))`;
  rfind `(sqrt(F+1)+1) * aux cf Bv (m+sqrt(F+1))`,
  Bv=(sqrt B+m+sqrt(F+1)+1)^2 visited pair bound.
  `EBT2aux_le_EnvE2aux` + `EBT2_le_EnvE2` (kernel,
  fuel+code induction; prec prev by fuel IH at
  (B, m-1) with pair-monotonicity; rfind by
  EBSumOfC_le + stopIdx<=sqrt(F+1) + pair_le_sq_add).
  So the loop_25 term (ii') budget B(cf,F) now exists
  as a closed recursive form EnvE2 — but it contains
  the exact PsiU2 terms, which are above altQ scale
  (D4): the envelope is honest, not shrinking.
- D3 Psi-v4 nested envelope (kernel): `Env4aux prevE F d`
  on codeSize budget d: pair same (B,m); comp cg (B,m)
  + cf (F-1, sqrt(F-1)) (clamp input ≤ F-1);
  prec `(m+1)*(aux cf (sqrt B)(sqrt sqrt B)
  + aux cg (F-1)(sqrt(F-1))) + sum_{j<m} prevE prec B j`
  (EBprecG_le_sum_at budgets at visited a=fst x,
  a<=sqrt B, snd a<=sqrt sqrt B; guarded cg inputs
  <=F-1, snd<=sqrt(F-1); prev sum by bounded mono
  EBSumOfC_mono_f_le along pair a j <= B);
  rfind `(sqrt F+1)*EnvE2 F cf Bv (m+sqrt F)`.
  `Psi-v4aux_le_Env4aux` + `Psi-v4_le_Env4` (kernel):
  Psi-v4 F c x <= Env4 F c B m whenever x<=B,
  snd x<=m. Loop_25's uniform-budget assumption (i')
  is eliminated for every constructor.
- D4 bound-form crossing via rfind EBT2 term
  (kernel lower bound): `PsiU2_precChain_ge_pow`:
  (F+2)^d <= PsiU2 (precChain d) F forall d F
  (PsiU2 prec factor (F+sqrt F+2)(sqrt F+2) >= F+2
  per level, induction). `EBT2_prec_ge_snd_mul`:
  m*PsiU2 cg (F+1) <= EBT2 (F+1) (.prec cf cg)
  (pair a m) (EBT2Step_prec, other terms >=0).
  Family R_t = .rfind' (.prec .query (precChain (3t+2)))
  at x=pair 0 1: clockProd = 12t+16 = 3(4t+4)+4
  (kernel `clockProd_rfindPrecPair`).
  `Psi-v4_rfindPrecChain_ge` (kernel): altQ(4t+4)
  <= Psi-v4 (12t+16) R_t (pair 0 1) forall t>=1:
  chain altQ < 3^(4t+5) <= 9^(3t+2) <= (K+2)^(3t+2)
  <= PsiU2 (precChain (3t+2)) K <= EBT2 (.prec query
  (precChain (3t+2))) K (pair 0 1) [snd=1 term]
  <= Psi-v4 K R_t (pair 0 1) [k=0 EBSumOfC term,
  le_EBSumOfC]. `Psi-v4_not_lt_altQ_all_rfind`:
  forall-codes Psi-v4 < altQ at K=3d+4 is FALSE
  (instance t=1, d=8). Driver exactly: Psi-v4's
  rfind' clause inherits EBT2 verbatim (loop_22
  design), whose prec clause charges snd*PsiU2 cg
  uniformly — PsiU2 (precChain d) ~ (K+2)^d at
  visited snd=1 already exceeds altQ(4t+4).
- D5 actuals on the crossing family (kernel):
  `rfindPrecChain_tmCost`: tmCost empty (12t+16) R_t
  (pair 0 1) = (12t+16, 3) forall t. cf0=prec query
  (precChain d) at pair 0 1 evaluates (base query
  cost1 out0; prev snd0 cost1; cg precChain d at 0
  cost1, out0) output 0 cost 3, rfind stops at m=1.
  Actual 3 << altQ. Consistently with loops_19-24:
  bound-form crossing is guard/uniform-cap inflation
  (here: EBT2's uniform PsiU2 charge at a visited
  input whose actual cg cost is 1), never attainment.
  All previous families GAP-side actuals unchanged.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-25. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: EBT2Step/EBT2 defs + prec eq (loop_14),
  PsiU2 def + mono (loop_14), EnvPrec/EBprecG_le_sum_at-
  source EBprecG (loops_24/25), Psi-v4 aux/eqs/soundness
  (loop_24), stopIdx_le_sqrt_rfind (loop_12),
  pair_le_sq_add + component sqrt lemmas (loop_25),
  precChain_eval_pair0 (loop_13), altQ_lt_pow3_succ.
- papers/loop_collapse_23.md, _24.md, _25.md;
  REMAINING_TASKS.md A2.
- SquaredBoundShadow/ClockFreePhiShadow: read-only scope.
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- (1) Nested-prec budget recursion: DONE kernel (D1/D3).
  Psi-v4 <= Env4 with budgets recursed at visited
  inputs (sqrt-descent cf, guard cg, prev snd-sum);
  loop_25 uniform-budget assumption eliminated.
- (2) EBT2 visited budget: DONE kernel as closed
  recursive form EnvE2 (D2). It does not shrink below
  altQ scale because it keeps EBT2's exact PsiU2 terms.
- (3) Comparison: Phi^v4(K) < altQ forall d>=d0 is
  FALSE for Psi-v4 as a bound (kernel refutation D4,
  t>=1, d=4t+4>=8). Saturation (actual attainment
  >= altQ infinitely often): REFUTED on the crossing
  family by kernel actual (K,3) (D5) and on all
  banked families. Bound-form crossing alone =>
  UNKNOWN. Exact remaining term: Psi-v4 rfind' clause
  = EBT2 stopIdx sum verbatim; EBT2 prec charges
  snd*PsiU2 cg (F+1) uniformly at visited inputs.
  Named next lemma: Psi-v5 with Psi-v4-recursive
  rfind charges (EBSumOfC of Psi-v5aux cf at visited
  inputs, direct soundness by code IH in the rfind
  aux case replacing loop_15's EBT2 route), plus its
  Env5 clock comparison. Minimum stays 7. Claiming
  minimum 6 would need Psi-v5 (or another sharp bound)
  below altQ forall d>=d0; claiming saturation would
  need an attainment family — none exists (kernel
  actuals). No filler claim, no P=NP/P!=NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx, axioms standard trio printed for
  all new theorems (EBprecG_le_sum_at, EBSumOfC_mono_f_le,
  EBT2aux_le_EnvE2aux, EBT2_le_EnvE2, Psi-v4aux_le_Env4aux,
  Psi-v4_le_Env4, PsiU2_precChain_ge_pow,
  EBT2_prec_ge_snd_mul, Psi-v4_rfindPrecChain_ge,
  Psi-v4_not_lt_altQ_all_rfind, rfindPrecChain_tmCost);
  no new native_decide (loop_21 EBonce chunk unchanged,
  disclosed there). Sister files untouched.

REMAINING: Psi-v5 recursive-rfind variant + direct
soundness + Env5 clock-scale comparison (named above);
Env4 quantitative bound at clock for pair/comp/prec-only
codes (rfind-free fragment: does Env4 without rfind
clause stay < altQ at K=3d+4? prec (m+1) factors with
sqrt-descent, cg resets at F-1 — joint (size,x) clock
invariant needed); altCode empty exact actuals;
small-T depth-3 actuals; linear-clock persistence.

Closures searched: budget recursion via Env4 (kernel
D3); EBT2 joint-snd visited envelope (kernel D2);
Psi-v4 forall-codes < altQ (REFUTED kernel D4 rfind
PsiU2 driver); actual saturation on crossing family
(REFUTED kernel D5 actual (K,3)). Not searched:
Psi-v5 recursive rfind (named); rfind-free fragment
clock bound.
