# Salvage — collapse loop 22 (PsiU3m2v2 / Psi-v3 soundness)

Salvage record: the collapse room was interrupted by the main session
in error (an interrupt intended for the stuck squared room hit this
session instead). Its in-flight append was verified and banked intact;
no comparison claim is made beyond what is below.

Banked (append to lean/BothCollapseShadow.lean): Psi-v3 definitions
(Psi-v3aux prev-parameterized, Psi-v3), irrelevance and equation lemmas
(Psi-v3aux_irrel, Psi-v3aux_eq, Psi-v3_pair_eq, Psi-v3_comp_eq,
Psi-v3_rfind_eq, Psi-v3_prec_aux), leaf computations
(Psi-v3_query_succ, Psi-v3_zero_leaf_succ, Psi-v3_succ_leaf_succ,
Psi-v3_left_right_zero), and soundness:
eval_empty_le_Psi-v3_aux, eval_empty_le_Psi-v3, tmCost_le_Psi-v3
(all constructors, kernel).

Not banked / not claimed: Psi-v3 vs altQ comparison (the loop's
remaining Φ comparison), saturation decision. Persistence UNKNOWN;
minimum stays 7. The room's pre-interruption diff is preserved at
AppData/Local/Temp/opencode/salvage_collapse22.patch.

Verification: lake env lean BothCollapseShadow.lean EXIT=0 (main
session, after interruption); 0 sorryAx in output.

No P=NP/P!=NP claim.
