# WATSON loop collapse_15 - Path A continued (zoom stratum, stopIdx/visited-input): PsiU3 visited-input cap + eff3 Emax ranks proved (`PsiU3_le_closed3`, kernel); EBT3 snd-gated sound all constructors (kernel), `EBT3<=PsiU3` missing named (PsiU3 fuel-mono at prec prev); rfindNest PsiU3<=1 direct vs closed3 exponential (kernel pair); precChain-under-comp collapses PsiU3<=3/effP3<=1 vs uniform effP=d (kernel); depth-3 kernel crossing actual+PsiU3 < altQ d0 for T>=512 (kernel); general persistence UNKNOWN (PsiU3 closed form still crosses bound-form)

QUESTION: stopIdx/visited-input stratum (user zoom
decision, dial tweaks refuted by loop_14 actuals):
(1) PsiU3 with rfind' cap as the stopIdx sum over
visited cf inputs instead of the uniform rank
exponent; goal PsiU3(rfindNest k) small (actual 1).
(2) visited-snd effP below comp: prec levels under a
comp node charged at the snd of the actually visited
cf input (out0Val cg x, clamped to <=F); test
comp (precChain d) succ at snd=0 input collapsing.
(3) kernel depth-3 crossing: actual empty tmCost of
depth3Code T at product fuel K(T)=2T^2+8T+16 vs altQ
at the matching d0, by kernel lemmas (not PL).

DOMAIN CENSUS (per object, never averaged):
- D1 PsiU3 definition: recursion on c at (F,x):
  leaves qCount-style; pair sum; comp = PsiU3 cg F x
  + PsiU3 cf F (min (out0Val cg x F) F) (visited cf
  input, envelope-clamped: pair-headed cg outputs
  can exceed F, the clamp keeps closed-form inputs
  <=F and gates cf effort by the clamped input's
  snd; recorded honestly as envelope, not the raw
  visited input); prec = if snd x=0 then PsiU3 cf F
  (fst x) else (snd x+1)*PsiU3 cf F (fst x) + sum over
  actual rounds j<snd x of PsiU3 cg F at clamped
  guard inputs (loop_11 out0Val prec sequence);
  rfind' = EBSumOfC over k<=stopIdx cf x F of
  PsiU3 cf F (pair (fst x) (snd x+k)) (no uniform
  (sqrt F+1) factor). `rfind_visited_le` (KERNEL):
  visited rfind inputs pair a (m+k) <=F for
  k<=stopIdx (success: rfind_step_inputs_lt;
  failure: stopIdx=0). `PsiU3_le_PsiU2` (KERNEL):
  PsiU3 c F x <= PsiU2 c F at x<=F (prec snd>=1 coeff
  (2*snd+1) <= (F+sqrt F+2)(sqrt F+2) via snd<=sqrt F).
- D2 eff3 ranks (KERNEL): `EmaxR3F eff cf F a m B`
  = max of eff cf F (pair a (m+k)) over k<=B, by
  recursion on B (`EmaxR3F_ge`, `EmaxR3F_le_of_all`,
  `EmaxR3F_congr`, kernel). `effR3aux`/`effP3aux`:
  fuel auxiliaries (recursion on fuel d to avoid
  mutual recursion through EmaxR3F at rfind');
  comp = eff3 cg x + eff3 cf (min (out0Val cg x F) F);
  prec effR3 = max(effR3 cf (fst x), rankR cg), effP3
  = gate(snd x>=1) + max(effP3 cf (fst x), rankP cg);
  rfind' effR3 = EmaxR3F effR3 (visited) + 1 (count
  charge), effP3 = EmaxR3F effP3 (visited).
  `effR3aux_irrel`/`effP3aux_irrel` (KERNEL, fuel
  irrelevance by induction on fuel+code, EmaxR3F_congr
  at rfind'); `effR3`/`effP3` at fuel=codeSize with
  unfolding equations (kernel). `eff3_le_size`
  (KERNEL): effR3/effP3 <= codeSize.
- D3 PsiU3_le_closed3 (KERNEL): at x<=F,
  PsiU3 c F x <= codeSize c*(F+2)^(effR3+effP3+1)
  *(F+1)^(effP3+1)*(sqrt F+2)^(effP3+1). Comp via
  eff3 comp sum (cf term at clamped visited input,
  exponents = eff3 comp components); prec snd=0 via
  PsiUeff-style max exponents; prec snd>=1: cf term
  (snd+1)*closed3-cf + cg sum <= snd*PsiU2-cg-closed
  (PsiU3_le_PsiU2 at clamped guards), total
  (2*snd+1)*P1 <= (F+2)(F+1)(sqrt F+2)*P1 = target
  (snd<=sqrt F); rfind' termwise by closed3 at
  visited inputs (input<=F by rfind_visited_le) with
  eff3 cf visited <= Emax (EmaxR3F_ge), count
  stopIdx+1 <= sqrt F+1 <= F+2 absorbed by the effR3
  +1. `PsiU3_K_bound` (KERNEL): same RHS shape as
  loop_14 PsiUeff K-bound. `altQ_lt_Phi3bound`
  (KERNEL): altQ d < that closed form at K=3d+4 for
  all d>=1 (bound-form crossing, via loop_14
  altQ_lt_PhiEffbound + one sqrt-factor step). The
  PsiU3 closed form still crosses: drivers are prec
  levels whose visited snd stays >=1 (effP3 up to
  size) and the effR3 +1 per rfind' level.
- D4 EBT3 (KERNEL soundness): `EBT3Step prev F` is
  EBexact2 (loop_11) with prec prev gated at snd=0
  (clause at snd=0 is exactly the cf step) and rfind'
  terms from EBT2 (F+1) (loop_14). `EBT3Step_mono_prev`
  (kernel, fixed fuel; rfind' terms prev-independent).
  `eval_empty_le_EBT3_aux`/`eval_empty_le_EBT3`
  (KERNEL): EBexact2 proof transformed (comp at
  actual out0Val via ihf; prec cg last-round term via
  le_EBSumOfC at the actual round sequence with
  out0Val_spec; prec snd=0 case is the cf step
  exactly; rfind' via shifted EBT2 sum auxiliary
  with stopIdx_of_eval, stage conversion by
  EBT2_mono_le). `tmCost_empty_le_EBT3` (KERNEL):
  (tmCost empty F c x).2 <= EBT3 F c x on all inputs.
  NOT proved: EBT3 <= PsiU3. Exact missing lemma:
  PsiU3 fuel-monotonicity at prec prev terms
  (PsiU3 cf F a <= ΨU3 cf (F+1) a), which fails at
  comp-headed cf where the clamped out0Val input
  jumps between fuels (same obstruction as EBexact2
  fuel monotonicity, loop_11). Recorded, not hidden.
- D5 tests rfindNest + precChain-under-comp (KERNEL):
  `PsiU3_rfindNest_le`: PsiU3 (rfindNest k) F x <= 1
  for all k,F,x (stopIdx_rfindNest_zero at every
  level, induction on k; matches actual 1,
  tmCost_rfindNest loop_09). `eff3_rfindNest`:
  effR3 = k, effP3 = 0 for all inputs (the +1 count
  charge per level): so PsiU3_le_closed3 bound on
  the nest is (k+1)(F+2)^(k+1)(F+1)(sqrt F+2),
  exponential in depth (bound-form weakness of the
  closed form, located exactly in the effR3 +1;
  the direct PsiU3 recursion is sharp).
  precChain-under-comp: `out0Val_succ_zero`
  (out0Val succ 0 (F+1)=1, kernel);
  `PsiU3_precChain_zero`: PsiU3 (precChain d) F 0 = 1
  (snd=0 gates every level);
  `PsiU3_precChain_one_le`: PsiU3 (precChain d) F 1
  <= 3 (snd=1 gates one level, then fst=0);
  `PsiU3_comp_precChain_succ_le`: PsiU3
  (comp (precChain d) succ) (F+1) 0 <= 3 (visited cf
  input is min 1 (F+1)=1). effP side:
  `effP3_precChain_zero` = 0, `effP3_precChain_one_le`
  <= 1, `effP3_comp_precChain_succ_le` <= 1 (kernel),
  against loop_14 uniform `effP_comp_precChain_succ`
  = d (KERNEL here via rankP_precChain=d +
  effP_comp_eq): the visited-snd refinement collapses
  exactly where the uniform rank charge did not.
  EBT3 tests: `EBT3_precChain_pair0_le` <=1 (gated
  prev, kernel), `EBT3_sqCode_zero` = 0 (kernel),
  `EBT3_rfindNest_le` <=1 (via EBT2 terms + stopIdx=0,
  kernel). Actuals: precChain 1 (loop_13), sqCode 0
  (loop_03), rfindNest 1 (loop_09), all kernel there.
- D6 depth-3 kernel crossing (KERNEL):
  `eff3_depth3Code_le`: effR3 <=1, effP3 <=T+2 for
  depth3Code T at all inputs/fuels (Emax over visited
  range bounded componentwise by effP3_subFrom_le
  <=T+1 and effP3 prec-succ-tree <=1; constCode/
  subFrom eff3 lemmas kernel).
  `PsiU3_depth3_bound`: same bound form as loop_14
  PsiUeff_depth3_bound. `depth3_bound_lt_altQ`
  (KERNEL): for T>=512, F=2T^2+8T+16,
  F*(F+2)^(T+4)*(F+1)^(T+3)*(sqrt F+2)^(T+3)
  < altQ ((F-4)/3). Chain: bound <= (F+2)^(3T+11)
  <= (T+4)^(9T+33) <= 2^(T^2+4T) < 3^((F-4)/3)
  <= altQ, via `F2_le_cube` (F+2<=(T+4)^3, T>=6,
  kernel induction), `pow9_le_two_pow`
  ((T+4)^9<=2^T, T>=512, kernel induction with step
  (m+1)^9<=2m^9 for m>=516 via binomial sum
  <=511*m^8), and 2^19<3^12 with div/mod-19
  decomposition of T^2+4T (`depth3_bound_lt_altQ`
  omega step needs the 2*T*T=(2*T)*T vs T*T atom
  link, recorded in file). Honest parametrization:
  codeSize (depth3Code T)=2T^2+8T+16 (loop_14 kernel)
  is never 3d+4 (mod 3 it equals 2T^2+2T+1 in {1,2}
  by T mod 3; recorded arithmetic), so d0=(F-4)/3
  floor is used. Corollaries (KERNEL):
  `depth3_actual_lt_altQ`: actual (tmCost empty F
  (depth3Code T) 0).2 < altQ d0 for T>=512 (via
  loop_14 tmCost_le_PsiUeff + PsiUeff_depth3_bound +
  the crossing chain); `depth3_PsiU3_lt_altQ`:
  PsiU3 (depth3Code T) F 0 < altQ d0 for T>=512;
  `depth3_actual_bound_all`: actual <= the loop_14
  bound form at F=codeSize for all T (kernel, no
  crossing claimed for small T). Loop_06 PL actual
  ~s*F^(7/8) is consistent (below altQ scale) but is
  NOT re-proved here; the kernel crossing above is
  the loop_15 statement. No saturation from depth-3.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-14. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file sections: EBexact2 aux (loop_11, transformed
  for EBT3 soundness), EBT2/PsiUeff (loop_14),
  EBexact/stopIdx (loop_10: stopIdx_rfindNest_zero,
  stopIdx_le_sqrt_rfind, stopIdx_of_eval),
  rfind_step_inputs_lt/query_bound_aux (loop_13/04),
  subFrom/constCode/queryTree (loop_05/06),
  depth3Code + codeSize_depth3Code (loop_14).
- `papers/loop_collapse_14.md` (named next steps this
  loop applies: stopIdx-aware cap, visited-snd effP,
  kernel depth-3 crossing).
- Sister record sighted via git log only (sqbound_13
  commit `f1143431` message: native cleanup attempts,
  solvability depths 0/1/cf4 unchanged); sister file
  SquaredBoundShadow.lean not edited, no new replay
  from it this loop (straight_stop_determined reuse:
  not needed beyond stopIdx_rfindNest_zero loop_10).
- Infrastructure note: SlotIIAtom.olean checked
  before builds (concurrent sister builds); rebuilt
  only if missing (artifacts only).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- PsiU3/eff3 (D1-D3): DEFINED with visited-input
  clauses (comp envelope-clamped, honestly recorded);
  `PsiU3_le_closed3` (kernel). Closed form still
  EXCEEDS altQ bound-form at K=3d+4 for all d>=1
  (kernel altQ_lt_Phi3bound): drivers named in D3
  (prec levels at visited snd>=1 throughout, effR3
  +1 per rfind' level). No d0 for GAP-PERSISTS from
  the general closed form.
- EBT3 (D4): DEFINED, SOUND for tmCost.2 on all inputs
  (kernel), mono_prev at fixed fuel (kernel).
  `EBT3<=PsiU3` NOT proved; exact missing lemma named
  in D4 (PsiU3 fuel-mono at prec prev, comp-headed
  out0Val jump). Actual bounds route through
  EBT2/PsiUeff (loop_14) until that lemma is settled
  (e.g. by a visited-fuel PsiU3 variant).
- Tests (D5): rfindNest PsiU3<=1 direct (kernel,
  actual-sharp) vs closed3 exponential (kernel pair);
  precChain-under-comp PsiU3<=3 and effP3<=1 vs
  uniform effP=d (kernel contrast): visited-snd
  gating works exactly as designed on both families.
  EBT3 small on precChain/sqCode/rfindNest (kernel).
- Depth-3 (D6): actual AND PsiU3 bound both
  < altQ d0 for all T>=512 at F=K(T) (kernel
  depth3_actual_lt_altQ, depth3_PsiU3_lt_altQ):
  no saturation from the depth-3 family, decision
  threshold T0=512 (d0=(2T^2+8T+12)/3 floor).
  This is a family verdict, not general
  GAP-PERSISTS: the general PsiU3 closed form still
  crosses (D3) and EBT3<=PsiU3 is missing (D4).
- OVERALL: persistence UNKNOWN both directions.
  Minimum stays 7 (RichPad-level collapse only).
  Remaining single steps named: (a) EBT3<=PsiU3 via a
  fuel-indexed PsiU3 (PsiU3 at fuel F with visited
  inputs at fuel F, prec prev compared at same fuel
  by a snd-descent auxiliary instead of fuel mono);
  (b) prec trajectories with visited snd>=1 at every
  level nested below comp/rfind' (visited inputs
  pair a m with snd a>=1 and snd m>=1 iterated):
  either a saturation construction attaining the
  PsiU3 prec factor there, or an effP3 that charges
  snd-magnitude (not just the >=1 gate); (c) effR3
  without the +1 count charge (absorb stopIdx+1<=
  sqrt F+1 into the (F+1) exponent family uniformly)
  to make closed3 sharp on rfindNest.
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio (PsiU3
  section: `PsiU3_le_PsiU2`, `rfind_visited_le`,
  `EmaxR3F_ge`, `EmaxR3F_le_of_all`, `EmaxR3F_congr`,
  `effR3aux_irrel`, `effP3aux_irrel`, eq lemmas,
  `eff3_le_size`, `PsiU3_le_closed3`, `PsiU3_K_bound`,
  `altQ_lt_Phi3bound`; EBT3: `EBT3Step_mono_prev`,
  `eval_empty_le_EBT3_aux`, `eval_empty_le_EBT3`,
  `tmCost_empty_le_EBT3`; tests D5; depth-3 D6 incl.
  `pow9_le_two_pow`, `F2_le_cube`,
  `depth3_bound_lt_altQ`, `depth3_actual_lt_altQ`);
  earlier native chunks unchanged (disclosed in file
  header); no new native_decide this loop. Design/
  shadow only: no filler existence claimed, no P=NP
  or P!=NP claim, no circuit lower bound. SlotIIAtom,
  docs, sister files untouched.

REMAINING: fuel-indexed PsiU3 / EBT3<=PsiU3 (a);
visited-snd>=1 nested prec saturation search (b);
effR3 count-charge removal (c); kernel depth-3
actual exact value for small T (T=1,2 instances by
decide/induction, complementing D6 T>=512 crossing);
comp-prec tower actual attainments at (K,0) beyond
sqCode; M1 comp-cf prec heads in step form;
[n+1,n+8] excess classification; general gated family
kernel theorem; even-K interval union; linear-clock
persistence.

Closures searched: stopIdx-aware PsiU3 cap (defined,
closed3 kernel, nest direct <=1 kernel); visited-snd
effP below comp (eff3 defined, precChain-under-comp
collapse kernel pair vs uniform effP=d); EBT3 sound
all constructors (kernel); depth-3 kernel crossing
actual+PsiU3 < altQ d0 for T>=512 (kernel, chain
pow9/cube/2^19<3^12). Not searched: EBT3<=PsiU3
(named missing lemma D4); saturation with visited
snd>=1 prec trajectories; effR3 without count charge;
small-T depth-3 exact actuals.
