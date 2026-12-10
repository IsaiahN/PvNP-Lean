import LeanReceipts.SeamDonTagM1

/-!
# SeamDonTagM1AxCheck - the M1 pass's axiom audit (Run 1082's row SEAM-M1)
All targets <= [propext, Classical.choice, Quot.sound], no sorryAx,
no native_decide. Run: lake env lean LeanReceipts/SeamDonTagM1AxCheck.lean
-/

#print axioms SeamCov.flipAt_append_lt
#print axioms SeamCov.flipAt_append_ge
#print axioms SeamCov.flipAt_111_split
#print axioms SeamCov.carried_or_step
#print axioms SeamCov.seamZ_even_1
#print axioms SeamCov.seamZ_odd_0
#print axioms SeamCov.seamZ_not_even_0
#print axioms SeamCov.seamZ_not_odd_1
#print axioms SeamCov.seamZ_tag_even
#print axioms SeamCov.seamZ_tag_odd
#print axioms SeamCov.seamZ_spec_even
#print axioms SeamCov.seamZ_spec_odd
#print axioms SeamCov.seamZ_spec_point
#print axioms SeamCov.DonTag
#print axioms SeamCov.DonLocal
#print axioms SeamCov.DonEven
#print axioms SeamCov.DonOdd
#print axioms SeamCov.SeamSpec
