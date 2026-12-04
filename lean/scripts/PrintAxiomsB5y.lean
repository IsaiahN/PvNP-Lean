import LeanReceipts.Block5y

/-! Prints the axioms the Block5y (G2) theorems depend on.
Run: lake +leanprover/lean4:v4.36.0 env lean scripts/PrintAxiomsB5y.lean
Expected: only the standard axioms (propext, Classical.choice, Quot.sound)
— no sorryAx, no compiler trust. -/

#print axioms g2_forced_iff_rowcheck
#print axioms g2_forced_leaf_supply
#print axioms g2_forced_leaf_supply_all_rungs
#print axioms selDagOneW_of_orFnDatumW
#print axioms certInvDag_extend_oneW
#print axioms g2_uniform_conditional
#print axioms support_free_OrFnDatum_fails_6_2
#print axioms support_free_OrFnDatum_fails_6_2_structured
#print axioms g2_rowcheck_6_2_gen
#print axioms g2_rowcheck_a5_gen
#print axioms supplied_6_2_forced
#print axioms supplied_a5_w1_forced
#print axioms supplied_6_2_supply
#print axioms supplied_a5_w1_supply
#print axioms window_6_2_uniform
#print axioms window_a5_w1_uniform
#print axioms g2_s1_wall_6_1
#print axioms g2_s1_wall_8_1
#print axioms scoped_and_support_free_diverge
