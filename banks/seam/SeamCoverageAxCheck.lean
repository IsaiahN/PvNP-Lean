import LeanReceipts.SeamCoverage

/-!
# SeamCoverageAxCheck — Run 935's axiom audit
All targets ≤ [propext, Classical.choice, Quot.sound], no sorryAx.
(the audit ran green: 42 targets, 0 violations — the log banked at
Temp\opencode\seamcov_axcheck.log; the machine-check at
scripts/seamcov_crosscheck.py -> seamcov_crosscheck_out.json)
-/

#print axioms SeamCov.parseLenF_mono
#print axioms SeamCov.parseLenF_take_append_stable
#print axioms SeamCov.parseLen_commit_neg
#print axioms SeamCov.parseLen_commit_conj_drop
#print axioms SeamCov.parseLen_commit_disj_drop
#print axioms SeamCov.satF_neg_of_tableEq
#print axioms SeamCov.tableEq_conj_self
#print axioms SeamCov.tableEq_neg_neg
#print axioms SeamCov.satF_swapV
#print axioms SeamCov.u1_trailing
#print axioms SeamCov.u2s_flip2
#print axioms SeamCov.u3_flip2
#print axioms SeamCov.u4_flip3
#print axioms SeamCov.u8_flip3
#print axioms SeamCov.u6_flip0
#print axioms SeamCov.u10_flip1
#print axioms SeamCov.u5chain_flip1
#print axioms SeamCov.por_flip
#print axioms SeamCov.pnot_flip
#print axioms SeamCov.shift_or_to_not
#print axioms SeamCov.shift_not_to_and
#print axioms SeamCov.count_le_of_two_nc
#print axioms SeamCov.coverage_full
#print axioms SeamCov.coverage_full_general
#print axioms SeamCov.accepted_head_cases
#print axioms SeamCov.carry_and_root
#print axioms SeamCov.carry_var_root
#print axioms SeamCov.carry_not_odd_chain
#print axioms SeamCov.full_coverage_window
#print axioms SeamCov.windowCheck_5
#print axioms SeamCov.windowCheck_9
#print axioms SeamCov.windowCheck_3
#print axioms SeamCov.windowCheck_4
#print axioms SeamCov.boundary_3
#print axioms SeamCov.boundary_4
#print axioms SeamCov.seamZ_parse
#print axioms SeamCov.seamZ_residual
#print axioms SeamCov.seamZ_count
#print axioms SeamCov.seamZ_witness0
#print axioms SeamCov.seamZ_witness1
#print axioms SeamCov.seamZ_carried
#print axioms SeamCov.residual9_count
#print axioms SeamCov.residual9_carried
