# Clock-free Phi increment 17: close-out audit — inventory verified, Sharp substitutions summarized, A3 residuals named

Decision (dial-or-zoom): ZOOM (audit of visited/satCodeC
stratum discharges; no new comparison math — comparison
problem dissolved loops_15/16).

## 1. Inventory (grep-verified in lean/ClockFreePhiShadow.lean, 10686 lines; native_decide count = 0)

Assembly / Sharp closed form:
- `eval_empty_le_PhiAssembly` (6418, loop_08),
  `tmCost_empty_le_PhiAssembly` (6498, loop_08)
- `PhiP_le_PhiAssemblySharp` (8057, loop_09),
  `PhiAssembly_le_PhiAssemblySharp` (8068, loop_09)

Squared crossings:
- `sq1_cross` (3554), `sq0_cross` (3569): min-form Phi rep1
- `PhiRec_cross_rep2` (8936, loop_10b): PhiRec rep2 both forms
- `Phi_cross_rep2` (9240, loop_11): min-form Phi rep2 both forms
  (via `sq_lt_PhiPsi_precTower4` 9183, `sq_lt_Bnd_precTower4` 9205)
- `sharp_precTower4_crossing` (8360, loop_09): Sharp sq1-form ∀k
- `sharp_sq_cross_rep2` (9486, loop_12b): Sharp rep2 both forms
- `PhiP_cross_rep2` (9943, loop_15a) via
  `PhiStepP_precTower_ge` (9884): PhiP rep2 both forms

Product crossings:
- `prod_cross_d7_Phi` (3854): altQ 7 < Phi 25 crossCode 0 (min-Phi)
- `prod_cross_d7` (3867), `prod_cross_d7_PhiRec` (3808),
  `prod_cross_d7_tmCost` (3863)
- `sharp_prod_crossing_boundform` (8436, loop_09): altQ d <
  Sharp (3d+4) (rfindNest (3d+3)) 0 ∀d ≥ 1
- `sharp_prod_cross_d7_rfindNest` (9503, loop_12b),
  `sharp_prod_cross_odd_rfindNest` (9507, loop_12b)

satCode family:
- `sharp_satCode_ge_altQ` (9621, loop_13a),
  `sharp_satCode_odd_input` (9668, loop_13a),
  `env_satCode_ge` (9593)
- `Phi_satCode_lt_altQ` (9797, loop_14a),
  `not_odd_input_minPhi_satCode` (9810, loop_14a)

Comparisons / charging / counterexamples (all kernel):
- `PhiStepP_prec_le_PhiAuxStep_prec_of_succ` (9084, loop_11a),
  `prec_round_exists_guard_le` (9279, loop_12a),
  `PhiStepP_prec_cg_sum_le_double_sum_add_slack_of_succ` (9404, loop_12a)
- `Phi_comp_le_const_mul_PhiCompEnv` (9143, loop_11b),
  `not_PhiCompEnv_le_mul_Phi_straightNest` (9721, loop_13b)
- CE (loop_14b kernel replacements, statements unchanged):
  `prec_cmp_CE1_success` (8723), `prec_cmp_CE1_not_le` (8735),
  `prec_cmp_CE2_success` (8768), `prec_cmp_CE2_not_le` (8778),
  `comp_env_not_le_phi_instance` (8803)
- Incomparability: `not_PhiAssemblySharp_le_mul_Psi5_...` (10077,
  loop_15b), `Ψv5_lower_pow` (10355, loop_16a),
  `not_Psi5_le_const_mul_Sharp_precqq` (10574, loop_16b),
  `not_exists_const_Psi5_le_mul_Sharp_precqq` (10621, loop_16b)
- Summary (this loop): `PhiAssemblySharp_substitutions_discharged`

## 2. PhiSubst conditional inputs — dispositions

- `sq_cross_precTower4` (rep1 sq1): DISCHARGED for min-form
  Phi (`sq1_cross`) and Sharp (`sharp_precTower4_crossing` ∀k).
- `sq0_cross` (rep1 sq0): DISCHARGED for min-form Phi
  (`sq0_cross`). For Sharp at rep1: not separately named;
  follows from banked ∀k sq1 crossing + pointwise
  gadgetSq0 ≤ gadgetSq1-form (the domination proved inline
  in `sharp_sq_cross_rep2` at rep2) — bookkeeping residual R2.
- `prod_cross_d7_Phi`: DISCHARGED for min-form Phi
  (`prod_cross_d7_Phi`) and for Sharp at rfindNest 24
  (`sharp_prod_cross_d7_rfindNest`). Sharp at crossCode: R4.
- `altQ_PhiSharp_cross_odd`: DISCHARGED for Ψ = Sharp at
  rfindNest ∀d and at satCode ∀s ≥ 2 (replayed satCode,
  loops_12b/13a). For Ψ = min-form Phi at satCode: REFUTED
  (loop_14a, polynomial PhiPsi < exponential altQ); at
  rfindNest for min-Phi: not claimed (only finite d7).
- `hPhiRecCrossRep` (rep2 both forms): DISCHARGED for
  PhiRec (loop_10b), min-form Phi (loop_11), Sharp
  (loop_12b), PhiP (loop_15a). Not claimed for PhiAssembly
  (non-Sharp) — CE3/loop_11 obstruction stands.

## 3. Close-out theorem + A3 status

`PhiAssemblySharp_substitutions_discharged` (this loop,
kernel, trio): conjunction of the exact banked Sharp
statements — sq rep1 ∀k, sq rep2 both forms, product d7 at
rfindNest 24, product odd at rfindNest ∀s, satCode odd
∀s ≥ 2. No reproof; components cited by name.

A3 done-when (sharp closed form + substitutions recomputed
under sharp form): MET in this file for PhiAssemblySharp
(soundness loop_08 + closed form loop_09 + summary above).

Named residuals (not DONE items disguised as done):
- R1: PhiSubstShadow's abstract BoundFn conditionals remain
  conditional statements in that file; own-file discharges
  are instantiations at min-Phi/Sharp/PhiP/PhiRec, cross-file
  instantiation not performed (PhiSubstShadow read-only here).
- R2: Sharp sq0 at rep1 not separately named (corollary of
  banked ∀k + gadget domination; one-line packaging only).
- R3: PhiAssembly (non-Sharp) crossings at reps not claimed
  (loops_11/12; CE3 direction-A obstruction) — by design.
- R4: Sharp at crossCode d7 not claimed (rfindNest 24 form
  discharged instead).
Comparison problem: dissolved (both directions refuted,
loops_15/16) — no residual comparison mathematics.

Final full-file serialized build: EXIT=0, 90 axiom prints,
all standard trio, 0 sorryAx, `native_decide` grep = 0.

No claim beyond inventory/close-out as stated. Persistence
UNKNOWN full sense; minimum stays 7. No P=NP/P≠NP claim.
