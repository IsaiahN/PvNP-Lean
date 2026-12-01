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
PROVEN (see Rung4.lean): receipt_rung4 - rung four, kernel-certified, propext + Quot.sound
(the dual certificate: five pairwise OFF-separated ON points of A7, integral weights,
nu* = 5 > 4; the generated 5-points/4-cubes pigeonhole).
PROVEN (see Rung5.lean): receipt_rung5 - rung five, kernel-certified, propext + Quot.sound
(the dual certificate: six pairwise OFF-separated ON points of Cert5, integral weights,
nu* = 6 > 5; the generated 6-points/5-cubes pigeonhole).
PROVEN (see Rung6.lean): receipt_collapse8 - the n=8 CEILING, kernel-certified, propext
only (the 6-term DNF correct on all 256 inputs; with receipt_rung5 the minimum DNF size
for SAT_8 is exactly 6 - the fixed-n ladder terminates, as the trichotomy predicts).
CLAIMED, OPEN: the n=10 window (the rungs at n=10 up to its 13-term ceiling) and the
general-s program at growing n.
CLAIMED, OPEN (the Move-3 formal target): UniformLadder - for every budget s, a certificate
subset of at most 2(s+1) points at some size n killing every s-term DNF. The apex claim of
the ladder program; the (s+1)-separated-packing data is its evidence base.
-/
theorem claimed_receipt7 : Receipt7 := by sorry
theorem claimed_receipt8 : Receipt8 := by sorry
theorem claimed_receipt_s2wall : ReceiptS2Wall := by sorry
theorem claimed_receipt10 : Receipt10 := by sorry
theorem claimed_receipt10w : Receipt10w := by sorry
theorem claimed_receipt_general : ReceiptGeneral := by sorry

/-- THE UNIFORM LADDER CLAIM (the Move-3 formal target): for every budget s, a
certificate subset of at most 2(s+1) points at some size n killing every s-term DNF. The
apex claim of the ladder program. -/
theorem claimed_uniform_ladder : UniformLadder := by sorry
