# WATSON loop phicasecomp_01 - clock-free Phi COMP case: envelope sum-form PhiCompEnv sound for arbitrary cf cg (kernel); sqCode-tower-into-straight test (kernel); loop_18 clamp instance now charged 24 <= 36 (kernel both sides); banked min-form comp term not termwise-decomposable, sum-form envelope supplied here for integration; no claim beyond comp case

CONTEXT: banked lean/ClockFreePhiShadow.lean (slices 1-6,
loop_clockfreephi_01-06) has Phi = min(PhiRec, PhiPsi, Bnd) sound
(eval_empty_le_Phi) but no extracted comp-case decomposition: the
PhiRec comp term charges cf at the actual out0Val (right trajectory
shape), while a termwise comp theorem in envelope form was exactly
the term left open by loop_collapse_18 D5 and charged by
loop_collapse_19 (PsiU3m2-v2 comp envelope:
Psi cf F (out0Val cg x F) <= U F cf (max x (vBoundU F cg x))).
This loop extracts/proves ONLY the comp case, clock-free (F free,
no clock substitution), in the new standalone file
lean/PhiCaseComp.lean (import SlotIIAtom only; sister files
read-only, replayed with attribution, not imported).

CORRECTION FOR INTEGRATION (comp-term shape): the banked Phi comp
content is correct for soundness via its PhiRec component, but the
banked Phi term itself (a min of three closed/recursive forms) is
the wrong shape for a comp-case decomposition theorem: a min
cannot be split into cg-term + cf-term. This file redefines the
comp bound in sum-form with envelope (below) and proves it
directly; integration should add PhiCompEnv as the comp-case
component (or replace the comp unfolding), not try to decompose
the min.

DOMAIN CENSUS (per object, never averaged):
- D1 PhiCompEnv (NEW, kernel): PhiCompEnv F cf cg x :=
  PsiEnv F cg x + PsiEnv F cf (max x (vBoundU F cg x)), where
  PsiEnv F c B := codeSize c * (sqrt F + 3)^(erank c) *
  (sqrt (max F B) + 3) is the banked psi_bound closed form with
  the input factor fFac made uniform over inputs <= B.
  `fFac_le_sqrt_max_add_three` (kernel): fFac F c z <=
  sqrt (max F B) + 3 for z <= B (prec head: snd z + 1 <=
  sqrt B + 1; rfind' head: sqrt F + 3 - snd x; leaves/pair/comp: 1).
  `psi_bound_env` (kernel): OEvalnQ empty F c z = some (y,q),
  z <= B => q <= PsiEnv F c B (any code c, via replayed psi_bound).
- D2 comp-envelope pattern (kernel, loop_19 form at PsiEnv level):
  `psiEnv_cf_at_out0Val_le_env`: PsiEnv F cf (out0Val cg x F) <=
  PsiEnv F cf (max x (vBoundU F cg x)), by PsiEnv_mono_B +
  replayed out0Val_le_max_vBoundU (loop_collapse_19 D1:
  success by eval_empty_output_le_vBoundU, failure out0Val = x).
  `snd_out0Val_cg_le_sqrt_env` (kernel): snd (out0Val cg x F) <=
  sqrt (max x (vBoundU F cg x)) - the tower guard factor: cf
  prec effort at a huge actual cg output is charged through
  sqrt of the envelope, not through the output itself.
- D3 MAIN (kernel): `queries_comp_le_PhiCompEnv`: for ALL F cf cg
  x y q, OEvalnQ (fun _ => false) F (.comp cf cg) x = some (y,q)
  => q <= PhiCompEnv F cf cg x. Proof: succ-fuel comp inversion;
  qg <= PsiEnv (F+1) cg x (psi_bound_env at B = x);
  yg <= vBoundU (F+1) cg x (eval_empty_output_le_vBoundU) <=
  max x (vBoundU (F+1) cg x), so qf <= PsiEnv (F+1) cf envelope
  (psi_bound_env at B = envelope). Corollary
  `tmCost_comp_le_PhiCompEnv` (kernel, tmCost .2 form).
  F is a free variable throughout; no clock substitution anywhere.
- D4 straight tower test (kernel): `straight_queries_le_size`:
  straightB c = true => empty queries at any input/fuel <=
  codeSize c (loop_11 EBexact2Step_straight_le pattern, proved
  directly for OEvalnQ; no input factor at all).
  `straightB_sqCode` (kernel, all k: the sqCode tower itself is
  straight). `sq_tower_straight_comp_le` (kernel): for straight
  cf and any k F x, queries of comp cf (sqCode k) <=
  codeSize cf + codeSize (sqCode k) - tower output feeds cf at
  arbitrary height, charged only size. Numeric:
  `sqCode2_eval100_kernel`: sqCode 2 at fuel 100 = some (99, 0)
  (sqVal 2 = 99 kernel via decide on the closed guard).
- D5 loop_18 clamp instance (kernel, BOTH sides computed):
  comp (precChain 1) (pair succ succ), F=4, x=3.
  EBT3 side (replayed defs EBT3Step/EBT3/EBT2/PsiU2/stopIdx,
  loop_collapse_15/14): `EBT3_comp_chain1_pairss_four_three_kernel`
  EBT3 4 comp 3 = 24 (out0Val pairss 3 4 = 24 kernel, snd 24 = 4:
  (4+1)*1 + 4 + prev-fuel chain 15; the loop_18 proof verbatim).
  Envelope side: `env_pairss_three_four_kernel`
  max 3 (vBoundU 4 (pair succ succ) 3) = 24 (tight, kernel);
  `PhiCompEnv_chain1_pairss_four_three_kernel` PhiCompEnv 4
  (precChain 1) (pair succ succ) 3 = 36 (cg PsiEnv term 15 +
  cf PsiEnv term over envelope 24: 21; kernel norm_num on the
  closed terms - kernel decide alone gets stuck on Nat.sqrt, so
  sqrt (max 4 3) = 2 / sqrt (max 4 24) = 4 are norm_num pieces).
  `PhiCompEnv_ge_EBT3_chain1_pairss_kernel`: 24 <= 36.
  Honest scope of D5: this is a bound-form comparison, not actual
  queries - at F=4 the comp evaluation fails the cf guard
  (actual output 24 > 3), so actual tmCost queries there are 0
  (loop_collapse_19 D5 shape). Note the cf envelope term alone
  (21) is BELOW the EBT3 cf effort (24); the sum-form total
  (36 >= 24) is what charges the instance, via cg-term slack.
  The clamped PsiU3m2 value 9 at this instance (loop_18) is NOT
  replayed here.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-19. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- lean/ClockFreePhiShadow.lean (read-only): slices 110-120
  (sq_le_pair), 585-636 (pair/sqrt/guard locals), 637-850
  (vBoundU + eval_empty_output_le_vBoundU), 854-856 (EBSumOfC),
  1563-1575 (out0Val/out0Val_spec), 1578-1587 (straightB),
  1671-1817 (rank/erank/fFac/psi_factor_le), 1818-2112
  (psi_bound), 3924-3926 (precChain) - replayed verbatim with
  attribution headers in PhiCaseComp.lean.
- lean/BothCollapseShadow.lean (read-only): 2925-2942 +
  2967-3006 + 5692-5699 (sqCode/sqVal/sqCode_eval/size),
  4632-4635 (stopIdx), 6062-6067 (out0Val_eq_match),
  7338-7351 (PsiU2, ASCII-renamed), 8377-8395 (EBT2),
  10124-10177 (EBT3Step/EBT3), 12055-12058 (unpair_of_pair),
  13456-13507 (EBT3 comp-chain1-pairss kernel proof, adapted),
  13749-13767 (out0Val envelope + snd/fst sqrt envelope) -
  replayed with attribution.
- papers/loop_collapse_18.md, papers/loop_collapse_19.md,
  papers/loop_clockfreephi_06.md (read at head 999b5f77-line;
  working HEAD at build time 6a90999d, sister rooms live).
- SlotIIAtom.olean was absent at first build (concurrent-build
  artifact loss, as in loop_18); rebuilt artifacts-only via
  `lake build SlotIIAtom` (EXIT=0), no source touched.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- PhiCompEnv sum-form comp bound: DEFINED + SOUND for arbitrary
  cf cg at every free F (kernel D3, tmCost form too).
- cf at actual huge output bounded by envelope closed form:
  PROVED (kernel D1+D2: fFac <= sqrt(max F B)+3 over
  B = max x (vBoundU F cg x); snd envelope <= sqrt env).
- sqCode tower into straight cf: PROVED (kernel D4, queries <=
  sizes, tower height never charged; numeric instance kernel).
- loop_18 instance comp(precChain1)(pair succ succ) F=4 x=3:
  PhiCompEnv >= EBT3 amount, both sides kernel (36 >= 24, D5);
  cf term alone 21 < 24, sum-form carries it; bound-form only.
- Banked Phi comp term shape: CORRECT for PhiRec soundness but
  min-form not termwise decomposable; PhiCompEnv supplied as the
  comp-case sum-form for integration (correction note above).
- OVERALL: comp case closed in envelope sum-form. No claim
  beyond comp case: no other constructor, no full-Phi
  re-derivation, no persistence claim, no P=NP/P!=NP claim, no
  circuit lower bound.
- Build: `lake env lean PhiCaseComp.lean` EXIT=0 standalone
  (serialized after SlotIIAtom artifact rebuild; no lean/lake
  running at build start), 0 sorryAx; prints for
  queries_comp_le_PhiCompEnv, tmCost_comp_le_PhiCompEnv,
  psi_bound_env, straight_queries_le_size,
  sq_tower_straight_comp_le,
  PhiCompEnv_ge_EBT3_chain1_pairss_kernel each depend only on
  [propext, Classical.choice, Quot.sound]. No native_decide.
  Sister files untouched (sister dirty/untracked files in tree
  left alone; only lean/PhiCaseComp.lean + this record added).

REMAINING: integration of PhiCompEnv as the comp component of
the banked Phi (min-form replacement decision for the parent
room); cf-term-alone charging of EBT3-style prec effort at
envelope inputs (D5: 21 < 24, needs the (snd+1)^2-style PsiU2-v2
prec lower charge, loop_19 D2, if termwise EBT3 domination -
not soundness - is ever wanted); pair/prec/rfind' cases are
sister rooms, not searched here.
