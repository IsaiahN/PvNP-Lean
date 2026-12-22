# WATSON loop collapse_19 - comp-envelope lemma finished: vBoundU/snd envelope + uniform envelope U (kernel); PsiU3m2-v2 unclamped cap with EBT3<=PsiU3m2-v2 (kernel, all fuels); loop_18 comp instance now charged (24 <= PsiU3m2-v2, kernel); Phi^exact-v2 verdict = CAP SATURATION (kernel attainments >= altQ at K=3d+4, d=2s+1>=5) via pair-tower family, while actual tmCost on that family is (K,0) (guard fail, kernel) - product persistence (actual gap) unchanged, minimum stays 7

CONTEXT: loop_18 (10117a2b) left exactly one term:
comp cf effort at unclamped actual outputs (EBT3 charges
cf at out0Val cg x F, clamped PsiU3m2 charges at
min(out, F) and loses prec effort at snd>gates, kernel
counterexample comp(precChain1)(pair succ succ) F=4 x=3:
EBT3=24 vs PsiU3m2=9, snd 24 = 4). Named next lemma:
vBoundU-snd envelope. This loop proves it, defines the
unclamped v2 cap, proves EBT3 <= v2, and decides the
Phi-vs-altQ question for the v2 cap by attainments.

DOMAIN CENSUS (per object, never averaged):
- D1 out0Val envelope (KERNEL): replaying SquaredBoundShadow
  sqbound_05 vBoundU (already replayed in this file,
  loop_06, with attribution): `out0Val_le_max_vBoundU`
  (out0Val c x F <= max x (vBoundU F c x): success case by
  eval_empty_output_le_vBoundU, failure case out0Val = x)
  and snd/fst coordinates: `snd_out0Val_le_sqrt_env`,
  `fst_out0Val_le_sqrt_env` (<= sqrt(max x (vBoundU F c x))
  via snd/fst_unpair_le_sqrt_local). At the loop_18 instance:
  envelope input max 3 (vBoundU 4 (pair succ succ) 3) = 24,
  snd bound sqrt 24 = 4 = actual snd - tight.
- D2 PsiU3m2-v2 (KERNEL): `PsiU3prec` analogue `Ψv2prec`
  (cf same-fuel, cg sum at UNCLAMPED inputs
  pair a (pair j (out0Val prec (pair a j) (F-1))) matching
  EBT3Step at step fuel, prev term
  max(prev-fuel prec (pair a m), same-fuel prec at m));
  `Ψv2aux` code recursion (comp at unclamped
  out0Val cg x F, rfind' clause literally EBT3Step's EBT2
  sum); `Ψv2` fuel recursion (PsiU3m2aux_irrel-shaped
  irrelevance by codeSize, kernel). Eq lemmas
  `Ψv2_pair_eq/comp_eq/rfind_eq/prec_eq` (kernel).
  `EBT3_le_Ψv2` (KERNEL, ALL F c x, no x<=F restriction):
  fuel induction + code induction: comp matches EBT3Step
  (out0Val at F+1 both sides), prec cf same-fuel code IH,
  prec cg sum at matching inputs, prec prev-fuel term
  dominated by the max term via fuel IH, rfind' equality.
  (The max prev term is exactly what same-fuel PsiU3m2 lacked
  for EBT3 domination at prec-prev; the unclamped comp/cg
  inputs are exactly what the clamp lost.)
  `Ψv2_precChain1_ge_sq` (kernel): F>=1 =>
  (snd+1)^2 <= PsiU3m2-v2 (precChain 1) F (pair a snd)
  (cf term (snd+1)*1 + cg sum snd*1 + prev chain; induction
  on snd at fixed fuel via the same-fuel max branch).
- D3 uniform envelope U (KERNEL): `U F c B` bounds effort at
  ANY input <= B: comp feeds cf envelope input
  max B (vBoundU F cg B); prec via `Uprec` recursion at
  sqrt-B coordinates (cg envelope inputs
  pair sqrtB (pair j (max (pair sqrtB j) (vBoundU F prec
  (pair sqrtB j)))), prev-fuel cap U (F-1) prec at
  pair sqrtB sqrtB); rfind' charges (sqrt F + 2) copies of
  max(PsiU2 uniform cap, U cf at envelope visited input).
  `U_mono_B` (kernel, Monotone in B, all F c; prec via
  Uprec_mono). `Ψv2_le_U` and `ΨU3m2_le_U` (KERNEL, all
  F c x): fuel+code induction (+snd chain in prec):
  comp via D1 envelope + U mono (clamped inputs <= envelope
  inputs for PsiU3m2); prec cg via pair/vBoundU mono
  (fuel mono vBoundU_mono_F for the F-1 out0Val);
  rfind' via EBT2 <= PsiU2(max F x) (kernel lemma
  EBT2_le_ΨU2_max, from EBT2_mono_le + EBT2_le_PsiUeff +
  PsiUeff_le_PsiU2) / PsiU3m2 code IH at visited inputs.
  Comp-envelope corollaries (KERNEL, task-1 form):
  `ΨU3m2_comp_envelope` and `Ψv2_comp_envelope`:
  Psi cf F (out0Val cg x F) <= U F cf (max x (vBoundU F cg x))
  - envelope in terms of (cg, x, F) only. Instance:
  `Ψv2_comp_pairss_instance` (kernel): at loop_18's
  counterexample, EBT3 = 24 <= PsiU3m2-v2 and 24 <= PsiU3m2-v2
  (direct: PsiU3m2-v2 >= (4+1)^2 = 25 at snd 24 = 4).
- D4 Phi^exact-v2 vs altQ: SATURATION (kernel attainments).
  `tpCode t = pair succ (tpCode (t-1))` (size 2t+1) evaluates
  at input 0 at any fuel >= t+1 (all guards are 0 <= fuel)
  to the iterated pairing tower `tpVal t` (kernel
  tpCode_eval); tpVal(t+1) >= 2^(2^t) kernel
  (tpVal_ge_pow, squaring a 1-pair). satCode s =
  comp (pair (precChain 1) zero) (tpCode (3s)): size/clock
  6s+7 at x=0 (kernel codeSize_satCode/clockProd_satCode).
  `Ψv2_satCode_ge` (KERNEL): altQ (2s+1) <=
  PsiU3m2-v2 (6s+7) (satCode s) 0 for all s >= 2: comp term
  PsiU3m2-v2 (pair precChain1 zero) at tpVal(3s) with
  snd = tpVal(3s-1) >= 2^(2^(3s-2)) (kernel), charged
  (snd+1)^2 >= snd+1 > 3^(2s+2) > altQ(2s+1)
  (kernel pow3_le_pow2_tower: 3^(2s+2) <= 4^(2s+2) <=
  2^(2^(3s-2)) since 4s+4 <= 2^(3s-2)). `Ψv2_saturation`
  (kernel): at K = 3*(2s+1)+4, PsiU3m2-v2 attains >= altQ
  for all s >= 2 (d0 = 5, odd subfamily). Hence
  `Ψv2_not_lt_altQ_all` (kernel): the all-codes bound
  PsiU3m2-v2 (3d+4) c x < altQ d is FALSE (instance s=2).
  Bound-crossing alone is not saturation; here the cap
  VALUES themselves attain (D2 lower bound chain), so the
  Phi^exact-v2 < altQ disjunct is refuted, not merely
  unproved.
- D5 actuals on the crossing family (KERNEL): the same
  family does NOT saturate tmCost: `satCode_tmCost_zero`:
  tmCost empty (6s+7) (satCode s) 0 = (6s+7, 0) for s >= 2.
  tpCode evaluation succeeds (guards at input 0), output
  tpVal(3s) >= 2^(3s-1) > 6s+7 (kernel), so the cf guard
  `tpVal <= K-1` fails, comp evaluation is none, tmCost is
  (K, 0). Consistently with loop_18: on SUCCESSFUL
  trajectories the guard forces every visited comp output
  <= F-1, so snd <= sqrt F there, and actual effort routes
  through the clamped PsiU3m2/PsiUeff caps (loop_14/15/18),
  whose closed forms still cross altQ bound-form; the
  precChain-nested actuals < altQ (loop_16/18 kernel,
  d >= 2) are unchanged. A general all-codes actual bound
  tmCost < altQ at K=3d+4 for d>=d0 is NOT proved here:
  the envelope U charges failed trajectories too (that is
  its job for EBT3 domination), and on successful
  trajectories no sharp (sub-Phi3form) closed form is
  available in this file. Claiming product persistence
  either way from D4 would repeat the loop_09 error.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-18. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- SquaredBoundShadow.lean (read only): vBoundU def +
  eval_empty_output_le_vBoundU + sq_snd_le_pair shapes,
  replayed with attribution (the replay already in
  BothCollapseShadow loop_06 was reused, not duplicated).
- ClockFreePhiShadow.lean: listed read-only; no lemma
  needed beyond in-file vBoundU/PsiU2 machinery.
- Own file: EBT3Step/EBT3 (loop_15), EBT2_le_PsiUeff +
  PsiUeff_le_PsiU2 (loop_14), PsiU3m2 defs/eqs (loop_17/18),
  precChain/codeSize_precChain (loop_13/14),
  out0Val_eq_match/stopIdx_le_sqrt_rfind (loop_12/15),
  vBoundU_mono_F (loop_08 section).
- papers/loop_collapse_16.md, loop_collapse_18.md.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- vBoundU-snd envelope lemma: PROVED (kernel D1 + D3
  comp-envelope corollaries); charges >= 24 at the loop_18
  instance (kernel, D3: >= 25 via (snd+1)^2 at snd=4, F=4,
  envelope input max 3 (vBoundU 4 pairss 3) = 24 tight).
- PsiU3m2-v2: DEFINED (kernel D2); EBT3 <= PsiU3m2-v2
  PROVED for all F c x (kernel D2), incl. loop_18 instance
  now satisfying <= (kernel D3).
- Phi^exact-v2 vs altQ at K=3d+4: NOT < altQ - REFUTED.
  Saturation of the v2 cap attainments >= altQ infinitely
  often (kernel D4, s>=2, d=2s+1>=5, d0=5).
- Actual tmCost saturation on the same family: REFUTED
  (kernel D5, tmCost = (K,0), guard fail). General
  all-codes actual < altQ: NOT proved (exact remaining
  term: sharp successful-trajectory bound beyond
  Phi3form/U, D5).
- OVERALL: product persistence (actual gap) unchanged;
  minimum stays 7. The comp-envelope term named in
  loop_18 is closed: envelope exists, charges the actual
  cf effort, dominates EBT3, and its x<->F closed form
  saturates altQ on failed trajectories only. No filler
  claim, no P=NP/P!=NP claim, no circuit lower bound.
- Build: `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx, new theorems standard trio
  (out0Val_le_max_vBoundU, snd/fst_out0Val_le_sqrt_env,
  Ψv2prec_congr, Ψv2aux_irrel, Ψv2_pair/comp/rfind/prec_eq,
  EBT3_le_Ψv2, Ψv2_precChain1_ge_sq, Uprec_congr,
  Uaux_irrel, U_pair/comp/rfind/prec_eq, U0_*_eq,
  Uprec_mono, Uaux_mono_B, U_mono_B, EBT2_le_ΨU2_max,
  Ψv2_le_U, ΨU3m2_le_U, ΨU3m2_comp_envelope,
  Ψv2_comp_envelope, Ψv2_comp_pairss_instance, tpCode_eval,
  tpVal_ge_pow, codeSize_satCode, Ψv2_satCode_ge,
  satCode_tmCost_zero, Ψv2_saturation,
  Ψv2_not_lt_altQ_all); no new native_decide.
  Sister files untouched.

REMAINING: sharp successful-trajectory actual bound
(guard-forced snd <= sqrt F at every visited prec/comp
node on success) below Phi3form/U scale, to decide
all-codes tmCost < altQ at K=3d+4; EBT3/PsiU3m2 wrapper
mono for v2 (max-prefix over the unclamped cap);
even-d saturation parity (odd family here, d=2s+1);
small-T depth-3 exact actuals; M1 comp-cf prec heads in
step form; [n+1,n+8] excess classification; general
gated family kernel theorem; even-K interval union;
linear-clock persistence.

Closures searched: out0Val vBoundU envelope + snd
coordinates (kernel D1); unclamped PsiU3m2-v2 with
max-prev term + EBT3 domination (kernel D2, all fuels);
uniform envelope U + PsiU3m2/PsiU3m2-v2 <= U + comp
corollaries (kernel D3); loop_18 instance charge
(kernel D3); Phi^exact-v2 < altQ all codes (REFUTED
kernel D4 saturation attainments); actual saturation on
tower family (REFUTED kernel D5 guard fail). Not
searched: sharp successful-trajectory actual bound
(D5 term); even-d cap saturation parity.
