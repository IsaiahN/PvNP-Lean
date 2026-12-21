# Salvage — bridge coding loop 03 (lazy iteC / progL)

Salvage record: the coding room hit its API key limit mid-loop (compile
running after splice03). Main session finished the proof repairs and
verified the file; no new claims beyond the room's spliced content.

Contents (append to lean/BridgeCodingShadow.lean): lazy evaluation
accounting (lazyQ), progL coding with progL_correct (value + lazy query
preservation for iteC shapes via prec-based conditional), iteElseFree
fragment predicate, lazyQ_eq_of_iteElseFree (else-oracle-free fragment
queries equal evalC queries), progL_tmCost_exact at sufficient fuel, and
progL_leak_at_leakCirc (named leak witness outside the fragment).

Repairs by main session (4 small edits): Nat.pair 0 1 / Nat.pair 0 0 rfl
hypotheses fed to omega at two OEvalnQ_comp_some applications, nested-pair
bound hd via cases on the Bool value, explicit fuel and explicit
(x,u) arguments at the remaining comp_some application, and the pos-branch
query-zero rewrite (hqy' in correct direction) in lazyQ_eq_of_iteElseFree.

Verification: lake env lean BridgeCodingShadow.lean EXIT=0 (main session);
progL_correct/progL_tmCost_exact/progL_leak_at_leakCirc standard trio,
lazyQ_eq_of_iteElseFree [propext]; 0 sorryAx in output.

No P=NP/P!=NP claim; no circuit lower bound claim.
