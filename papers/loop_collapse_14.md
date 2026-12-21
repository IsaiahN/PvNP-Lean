# WATSON loop collapse_14 - Path A continued (zoom stratum): effective-rank (trajectory-gated) refinement EBT2/PsiUeff proved (`EBT2_le_PsiUeff`, tmCost soundness, kernel); eff closed form still crosses altQ in bound-form (kernel, prec levels at snd>=1); precChain/rfindNest/sqCode actual EBT2 values small (kernel); persistence UNKNOWN

QUESTION: refine EBT (loop_13) by gating prec
contributions at snd x = 0 (no actual prec rounds
there): define effective ranks effR/effP where prec
contributes rank only when snd x >= 1, the closed form
PsiUeff, and EBT2 with snd-gated prev term; test on
precChain, rfindNest, sqCode, and the loop_06 depth-3
family; decide Phi^eff vs altQ.

DOMAIN CENSUS (per object, never averaged):
- D1 PsiU2/effR/effP/PsiUeff (KERNEL, from loop_14
  sections already in file): `PsiU2 c F` is PsiU with
  prec coefficient (F+sqrt F+2)*(sqrt F+2) (the uniform
  cap EBT2 comp/prec terms need; PsiUeff <= PsiU fails
  by one in the prec coefficient at snd = sqrt F).
  `PsiU_le_PsiU2`, `PsiU2_mono`, `PsiU2_le_closed`
  (kernel). `effR c x`/`effP c x`: leaves 0; pair max;
  comp = eff(cg,x)+rank(cf) (uniform ranks of cf, its
  input is out0Val cg x); prec effR = max(effR cf
  (fst x), rankR cg), effP = (if snd x=0 then 0 else 1)
  + max(effP cf (fst x), rankP cg); rfind' effR =
  rankR cf+1, effP = rankP cf. `eff_le_size` (kernel).
  `PsiUeff c F x`: leaves qCount-style; pair sum;
  comp = PsiUeff cg F x + PsiU2 cf F; prec = if snd x=0
  then PsiUeff cf F (fst x) else (snd x+F+1)*(sqrt F+2)
  *(PsiUeff cf F (fst x)+PsiU2 cg F); rfind' =
  (sqrt F+1)*PsiU2 cf F. `PsiUeff_mono_step`,
  `PsiUeff_mono_le`, `PsiUeff_le_PsiU2` at inputs <=F
  (kernel). `PsiUeff_le_closed` (KERNEL): at x<=F,
  PsiUeff c F x <= codeSize c *(F+2)^(effR+effP+1)
  *(F+1)^(effP+1)*(sqrt F+2)^(effP+1); prec snd=0
  branch via PsiUeff cf at fst (gate 0), snd>=1 branch
  absorbs (snd+F+1)(sqrt F+2) into one (F+2), one
  (F+1), and the (sqrt F+2) exponent bump (effP >=
  effP cf fst + 1). `PsiUeff_K_bound` (kernel):
  PsiUeff <= F*(F+2)^(2F+1)*(F+1)^(F+1)*(sqrt F+2)^(F+1)
  at codeSize<=F, x<=F. `altQ_lt_PhiEffbound`
  (KERNEL): this closed form still exceeds altQ d at
  K=3d+4 for all d>=1 (bound-form crossing; eff ranks
  still reach size on codes whose trajectories keep
  snd>=1, and rfind' effR charges rankR cf+1 per
  level uniformly).
- D2 EBT2 definition: `EBT2Step prev F` leaves 0/1;
  pair sum; comp = EBT2Step cg x + PsiU2 cf (F+1);
  prec = (snd x+1)*EBT2Step cf (fst x) + snd x
  *PsiU2 cg (F+1) + (if snd x=0 then 0 else prev prec
  (pair (fst x) (snd x - 1))); rfind' = EBSumOfC over
  k <= stopIdx cf x (F+1) of EBT2Step prev F cf
  (pair (fst x) (snd x+k)) (loop_10 stopIdx form, so
  EBT2 imports actual stop distance here, unlike the
  guard-only EBT rfind' cap). `EBT2` fuel-recursive.
  `EBT2Step_mono` (joint prev+fuel, kernel): prec via
  PsiU2_mono_le + gated prev (same gate both sides);
  rfind' via EBSumOfC_mono_f (code IH) composed with
  EBSumOfC_mono_B and stopIdx_mono_le. Hence
  `EBT2_mono_step`, `EBT2_mono_le` (kernel).
- D3 EBT2_le_PsiUeff (KERNEL): at inputs <=F,
  EBT2 F c x <= PsiUeff c F x, no success hypothesis.
  Fuel+code induction: comp by code IH on cg + PsiU2
  cf cap = PsiUeff comp clause; prec snd=0: gated prev
  term is 0, goal is PsiUeff cf F (fst x) (loop_13
  inline fuel induction `key` no longer needed); prec
  snd=m+1>=1: cf term via code IH at fst<=F+1, seq
  term (m+1)*PsiU2 cg, prev term via outer fuel IH at
  pair a m <=F then PsiUeff prec at fuel F bounded by
  (m+F+1)*(sqrt(F+1)+2)*(A+B) (m=0 subcase: PsiUeff cf
  F a <= A via PsiUeff_mono_le); total absorbed by
  PsiUeff prec (F+1) coefficient (m+F+3)*(sqrt(F+1)+2)
  using m+1 <= sqrt(F+1) (snd bound at input <=F+1):
  cf+seq <= (2m+3)(A+B) <= 2*(sqrt(F+1)+2)(A+B).
  rfind': stopIdx sum bounded termwise by PsiU2 cf
  (F+1) via code IH + PsiUeff_le_PsiU2 at visited
  inputs pair a (m+j) <= F+1 (rfind_step_inputs_lt in
  the success case, j=0 in the failure case), count
  stopIdx+1 <= sqrt(F+1)+1 by stopIdx_le_sqrt_rfind.
- D4 soundness (KERNEL): `eval_empty_le_EBT2_aux` /
  `eval_empty_le_EBT2` copied from loop_13 with PsiU2
  caps (comp cf term and prec cg term via
  EBT2_le_PsiUeff + PsiUeff_le_PsiU2 at guard inputs;
  prec snd=0 case closes by omega on the gated step;
  rfind' via the shifted EBT2 sum auxiliary with
  stopIdx_of_eval). `tmCost_empty_le_EBT2` (kernel):
  (tmCost empty F c x).2 <= EBT2 F c x on all inputs.
  `tmCost_le_PsiUeff` (kernel): at x<=F,
  (tmCost empty F c x).2 <= PsiUeff c F x.
- D5 tests, precChain + sqCode (KERNEL): precChain
  (loop_13) at input 0: `codeSize_precChain` =
  2d+1; `eff_precChain_zero`: effR=effP=0 at 0 every
  depth (snd 0 gates every prec level);
  `PsiUeff_precChain_bound`: PsiUeff (precChain d)
  (2d+1) 0 <= (2d+1)(2d+3)(2d+2)(2d+3), quartic in d
  at product fuel K=2d+1 (bound-form polynomial, no
  exponential prec factor survives); `EBT2_precChain_
  zero_le` + `EBT2_precChain_pair0_le`: EBT2 F
  (precChain d) (pair 0 0) <= 1 for all F,d (gated
  prev kills the loop_13 EBT>=F bound-form growth);
  actual queries = 1 (`tmCost_precChain_pair0`,
  loop_13, kernel). sqCode: `EBT2_sqCode_zero`:
  EBT2 F (sqCode k) 0 = 0 for all k,F (comp cg term
  recurses on sqCode k, cf cap PsiU2 (pair succ
  succ) = 0); actual queries 0 (`sqCode_eval`,
  loop_03, kernel).
- D6 tests, rfindNest + depth-3 (KERNEL bounds,
  PL actuals noted): rfindNest: `rankR_rfindNest`
  = k, `rankP_rfindNest_zero` = 0; `effR_rfindNest`
  = k, `effP_rfindNest_zero` = 0 for all x (uniform:
  rfind' effR charges rankR cf+1 per level, no
  trajectory gate). `PsiUeff_rfindNest_bound`
  (kernel): PsiUeff (rfindNest k) F x <=
  (k+1)*(F+2)^(k+1)*(F+1)*(F+2) at x<=F: the PsiUeff
  closed form still grows exponentially in depth k
  (bound-form). But `EBT2Step_rfindNest_le` +
  `EBT2_rfindNest_le` (kernel): EBT2 F (rfindNest k)
  x <= 1 for all F,k,x, via stopIdx_rfindNest_zero
  (loop_10, kernel) at each rfind level; actual
  queries = 1 (`tmCost_rfindNest`, loop_09, kernel).
  So the nest weakness is in the PsiUeff uniform cap
  (which drops stopIdx), not in EBT2. depth3Code
  T := prec (rfind' (pair (subFrom T) (prec succ
  (queryTree 3)))) query (loop_06 depth-3 family
  head): `codeSize_depth3Code` = 2T^2+8T+16 (kernel);
  rank lemmas kernel (`rankP_subFrom_eq` = T+1,
  `rankR_subFrom_zero`, constCode/queryTree zero
  ranks); `eff_depth3Code_le` (kernel): effR <= 1,
  effP <= T+2 for all inputs (outer prec gate <=1,
  rfind' effP = rankP of the pair = T+1);
  `PsiUeff_depth3_bound` (kernel): at x<=F and
  codeSize<=F, PsiUeff <= F*(F+2)^(T+4)*(F+1)^(T+3)
  *(sqrt F+2)^(T+3). Arithmetic from the kernel size
  equation: codeSize<=F forces 2T^2+8T+16<=F, so
  T=O(sqrt F) and this bound is exp(O(sqrt F log F)),
  below altQ's exp(Theta(F)) scale at K=3d+4
  eventually; this comparison is recorded arithmetic,
  NOT a kernel crossing theorem (no such theorem is
  claimed). Loop_06 PL actual attainment for this
  family is ~s*F^(7/8) at guard-maximal parameters
  (PL computation, loop_06, not re-proved here): no
  saturation.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-13. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file sections: EBT/loop_13 (EBTStep, EBT_le_PsiU,
  eval_empty_le_EBT_aux, precChain), EBexact2/stopIdx
  (loop_10/11: stopIdx_rfindNest_zero,
  stopIdx_le_sqrt_rfind, EBexact2Step_rfindNest_le),
  subFrom/constCode/queryTree (loop_05/06),
  sqCode (loop_03), rfindNest (loop_04/09),
  query_bound_aux (m<=y clause used in D3).
- `papers/loop_collapse_13.md` (the named fix this loop
  applies: snd-gated prev term + trajectory-snd PsiU).
- Infrastructure note: SlotIIAtom.olean check before
  build (concurrent sister builds); rebuilt only if
  missing via `lake build SlotIIAtom` (artifacts only).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- PsiUeff/eff ranks (D1): DEFINED (kernel closed form
  `PsiUeff_le_closed`, K-bound, mono, cap by PsiU2).
  The eff closed form still EXCEEDS altQ d at K=3d+4
  for all d>=1 (kernel `altQ_lt_PhiEffbound`):
  bound-form crossing persists, now driven by (i) prec
  levels with snd>=1 throughout, charged
  (snd+F+1)(sqrt F+2) each in PsiUeff, with effP up to
  size on such trajectories, and (ii) rfind' levels
  charged rankR cf+1 uniformly in effR (D6 nest).
  No d0 for GAP-PERSISTS from the eff closed form.
- EBT2 (D2-D4): DEFINED, fuel-monotone (kernel), SOUND
  for tmCost.2 on all inputs (kernel), and
  EBT2 <= PsiUeff at inputs <=F (kernel), hence
  tmCost_le_PsiUeff (kernel).
- Tests (D5-D6): precChain EBT2 <=1 vs loop_13 EBT>=F
  (kernel pair); rfindNest EBT2 <=1 vs PsiUeff
  closed-form bound (F+2)^(k+1)-growth (kernel pair:
  weakness located in the uniform PsiUeff cap, not
  EBT2); sqCode EBT2 = 0 exactly (kernel). Depth-3:
  effP<=T+2, effR<=1 (kernel); PsiUeff bound is
  F^(O(T)) with T=O(sqrt F) under size<=F (kernel
  bound + recorded arithmetic), PL actual ~F^(7/8)
  (loop_06, not kernel). No saturation family in any
  tested family: actuals are 1, 1, 0, ~F^(7/8) PL.
- OVERALL: persistence UNKNOWN both directions.
  Minimum stays 7 (RichPad-level collapse only).
  Remaining single steps named: (a) a PsiUeff-grade
  cap that keeps stopIdx (or visited-input) information
  at rfind' levels, since EBT2<=1 on rfindNest shows
  the trajectory bound is sharp there while PsiUeff is
  not; (b) prec levels with snd>=1 throughout nested
  trajectories (e.g. prec-headed cf of comp at tower
  inputs): either a saturation construction attaining
  the PsiUeff prec factor, or a sharper snd-tracking
  cap (effP must charge prec rank only along visited
  snd>=1 inputs, which PsiUeff's snd(x) at the top
  input does not see below comp); (c) formal kernel
  crossing for the depth-3 bound vs altQ (needs
  T<=sqrt(F/2)-grade size arithmetic in kernel form).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`PsiUeff_le_closed`, `PsiUeff_K_bound`,
  `altQ_lt_PhiEffbound`, `PsiUeff_le_PsiU2`,
  `eff_le_size`, `EBT2Step_mono`, `EBT2_mono_le`,
  `EBT2_le_PsiUeff`, `eval_empty_le_EBT2`,
  `tmCost_empty_le_EBT2`, `tmCost_le_PsiUeff`,
  `codeSize_precChain`, `eff_precChain_zero`,
  `PsiUeff_precChain_bound`, `EBT2_precChain_pair0_le`,
  `rankR_rfindNest`, `effR_rfindNest`,
  `PsiUeff_rfindNest_bound`, `EBT2Step_rfindNest_le`,
  `EBT2_rfindNest_le`, `EBT2_sqCode_zero`,
  `codeSize_depth3Code`, `eff_depth3Code_le`,
  `PsiUeff_depth3_bound`); earlier native chunks
  unchanged (disclosed in file header). Design/shadow
  only: no filler existence claimed, no P=NP or P!=NP
  claim, no circuit lower bound. SlotIIAtom, docs,
  sister files untouched.

REMAINING: stopIdx-aware PsiUeff cap at rfind' (a);
snd>=1-throughout prec trajectories: saturation
construction or visited-snd effP (b); kernel depth-3
vs altQ crossing (c); comp-prec tower actual
attainments at (K,0) beyond
sqCode; M1 comp-cf prec heads in step form;
[n+1,n+8] excess classification; general gated family
kernel theorem; even-K interval union; linear-clock
persistence.

Closures searched: snd-gated prec in eff ranks/EBT2
(defined, precChain EBT2<=1 kernel, PsiUeff precChain
quartic kernel); EBT2<=PsiUeff at inputs<=F (kernel,
incl. rfind' stopIdx-sum termwise bound); EBT2 tmCost
soundness (kernel); rfindNest split: PsiUeff bound
exponential in depth vs EBT2<=1 (kernel pair);
sqCode EBT2=0 (kernel); depth-3 eff bounds + PsiUeff
bound (kernel). Not searched: stopIdx-aware closed
cap; visited-snd effP below comp; kernel depth-3
crossing; saturation families with snd>=1 prec
trajectories at (K,0).
