import LeanReceipts.Statement
/-!
# LeanReceipts / Challenge — what is CLAIMED (with sorry where the proof is open)

This file states the receipts with `sorry` in place of proofs - the artifact's honest
frontier. `sorry` warnings from this file are EXPECTED in the build (see README.md).
The gap between Challenge and Solution is the difference between claimed and proven.

PROVEN (see Solution.lean): receipt7, receipt8, receipt_s2wall, receipt10, receipt10w,
receipt_general.
PROVEN (see Rung2.lean): receipt_rung2 - rung two, kernel-certified, propext + Quot.sound
(the dual certificate: the uniform measure on the 3 ON points, M = 1, mass 3 > 2; the
8-case pigeonhole).
PROVEN (see Rung3.lean): receipt_rung3 - rung three, kernel-certified, propext + Quot.sound
(the dual certificate: the uniform measure on the 4 ON points of A6, M = 1, mass 4 > 3; the
4-points/3-cubes pigeonhole).
CLAIMED, OPEN: rung four (the s=4 extraction) - the next Python beat grounds its statement.
-/
theorem claimed_receipt7 : Receipt7 := by sorry
theorem claimed_receipt8 : Receipt8 := by sorry
theorem claimed_receipt_s2wall : ReceiptS2Wall := by sorry
theorem claimed_receipt10 : Receipt10 := by sorry
theorem claimed_receipt10w : Receipt10w := by sorry
theorem claimed_receipt_general : ReceiptGeneral := by sorry
