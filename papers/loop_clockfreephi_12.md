# Clock-free Phi increment 12: visited charging with explicit slack, Sharp transfer dispositions

Decision (dial-or-zoom): ZOOM into the visited-trajectory
stratum (structural term-shape mismatches, not a dial).

Task 1 — visited charging with explicit slack (12a, kernel,
standard trio):

- `prec_round_exists_guard_le`: strengthens loop_11's round
  lemma — on a successful prec evaluation at fuel F+1, every
  round `j < m` succeeds at fuel F, `i_j ≤ sqrt F`, AND the
  actual cg input `pair a (pair j i_j) ≤ F` (cg guard).
- `PhiStepP_prec_cg_sum_le_snd_mul_sharp_of_succ` (snd ≥ 1):
  the PhiStepP prec cg sum over visited round inputs is
  `≤ snd * PhiAssemblySharp (F+1) cg F` — each visited term
  is a PhiP value at an input `≤ F` (guard), PhiP ≤ Sharp
  (banked), Sharp monotone in the input (`PhiAssemblySharp_mono_x`).
- `PhiStepP_prec_cg_sum_le_double_sum_add_slack_of_succ`:
  visited cg sum ≤ PhiAuxStep sqrt double sum + slack
  `snd * PhiAssemblySharp (F+1) cg F`. Disclosure: the slack
  alone bounds the visited sum (the double-sum term is the
  retained comparison-target shape, not needed for the bound);
  loop_11's factor-1 charging into the PhiStepP double sum
  remains the sharper termwise statement.
- CE1 kernel check `prec_cmp_CE1_slack_dominates_kernel`:
  at the prec subinstance (F = 148, cf = cg = .query,
  x = pair 4 4), both sides and the slack are computed
  kernel-side via definitional query terms (= 1 by rfl) and
  `EBSumOfC_const` — visited sum = 4, double sum =
  4·(√148+1), slack = 4·Sharp 149 .query 148 =
  4·152·(√149+3) ≥ 8, dominating the banked CE1 comp-node
  gap (25 vs 17). (`decide` hit kernel recursion depth on
  PhiAux 148; avoided by the rfl computation. The CE1/CE2/CE3
  value theorems themselves remain the loop_10a native proofs,
  carried disclosed — not reproved kernel-side.)

Task 2 — substitution transfer under Sharp (12b corollaries;
PhiSubstShadow's abstract `BoundFn` conditionals are not
imported into this file, so dispositions are shape-level):

- `not_sqGap_of_cross_rep` input (rep2, both sq forms):
  DISCHARGED for min-form Phi (`Phi_cross_rep2`, loop_11) and
  for PhiAssemblySharp (`sharp_sq_cross_rep2`, this increment:
  `sharp_precTower4_crossing` ∀k + gadgetSq0-form ≤
  gadgetSq1-form pointwise). NOT discharged for PhiAssembly
  or PhiP (loop_11 named PhiP-tower-vs-gadget open term).
- `sq_cross_banked_of_input` input (rep1): DISCHARGED for
  min-form Phi (`sq1_cross`/`sq0_cross`, banked) and for
  PhiAssemblySharp (`sharp_precTower4_crossing` ∀k ≥ 1).
- `not_prodGap_of_cross_d7` input (`altQP 7 < Φ 25 crossCodeC 0`):
  DISCHARGED for min-form Phi (`prod_cross_d7`: altQ 7 <
  Phi 25 crossCode 0, banked kernel; crossCodeC/crossCode
  shape-match stated, cross-file instantiation not performed).
  For Sharp: `sharp_prod_cross_d7_rfindNest` (altQ 7 <
  Sharp 25 (rfindNest 24) 0) at the rfindNest code —
  Sharp-at-crossCode specifically is NOT claimed.
- `not_prodGap_of_cross_odd` input (∀ s ≥ 2,
  `altQP (2s+1) ≤ Ψ (3(2s+1)+4) (satCodeC s) 0`):
  DISCHARGED for Ψ = PhiAssemblySharp at the rfindNest family
  (`sharp_prod_cross_odd_rfindNest`, ∀ s, strict < hence ≤,
  also ∀d ≥ 1 via `sharp_prod_crossing_boundform`). At
  PhiSubst's `satCodeC s = .comp (.pair (precChainC 1) .zero)
  (tpCodeC (3s))` codes specifically: NOT discharged in this
  file (satCode family absent here), NOT refuted. Task 1's
  visited charging does not supply it (that input is a Sharp
  lower bound at satCodeC codes, not a prec-node comparison);
  named open.
- Actual-side conditionals (`prod_cross_d7_actual_zero`,
  `kBoundForm_crosses_prod`): unchanged, abstract/actual as
  banked in PhiSubstShadow.

Native disclosure: exactly the five loop_10a CE theorems
carry `Lean.ofReduceBool`; all loop_12 theorems kernel/trio.
Final full-file serialized build EXIT=0, 69 axiom prints,
0 sorryAx.

No claim beyond comparisons/crossings as stated. Persistence
UNKNOWN full sense; minimum stays 7. No P=NP/P≠NP claim.
