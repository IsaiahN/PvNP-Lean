import LeanReceipts.SeamDonTagM2

/-!
# SeamDonTagM2AxCheck - the M2 pass's axiom audit (Run 1082's row SEAM-M2)
All targets <= [propext, Classical.choice, Quot.sound], no sorryAx,
no native_decide. Run: lake env lean LeanReceipts/SeamDonTagM2AxCheck.lean
-/

#print axioms SeamCov.flipAt_10_split
#print axioms SeamCov.flipAt_10_split_exact
#print axioms SeamCov.hflip_cert
#print axioms SeamCov.parseLen_head1_10_absurd
#print axioms SeamCov.not_step_donation
#print axioms SeamCov.donSwap_odd_even
#print axioms SeamCov.donSwap_even_odd
#print axioms SeamCov.swapEvenOdd_counter
#print axioms SeamCov.not_step_witness
#print axioms SeamCov.carried_not_step
#print axioms SeamCov.m2_instance
#print axioms SeamCov.m2_instance_local
#print axioms SeamCov.seamZ_m2_b_engine
#print axioms SeamCov.seamZ_m2_parent_flip_parse
#print axioms SeamCov.seamZ_m2_parent_odd
#print axioms SeamCov.seamZ_m2_parent_tag
#print axioms SeamCov.seamZ_m2_not_parent_even
#print axioms SeamCov.seamZ_m2_notparent_rejected
#print axioms SeamCov.seamZ_m2_notstep_vacuous
#print axioms SeamCov.seamZ_m2_no_odd_1
#print axioms SeamCov.DonTag
#print axioms SeamCov.SeamSpec
