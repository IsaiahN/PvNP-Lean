import LeanReceipts.Statement

/-! ### The n=12 antichecker by CHUNKED certification (the memory fix) -/

/-- 32 independent chunk theorems of 2^15 = 32,768 balanced checks each (well under the
n=10 memory profile); the kernel reclaims memory between chunk checks; the final receipt is
the explicitly-nested conjunction of the 32 chunk propositions, proven by And.intro over the
32 chunk proofs - nothing re-evaluated. 32 x 32,768 = 2^20 covers all 3^12 = 531,441 patterns
(excess j >= 3^12 repeat patterns mod 3^12 - harmless). -/

def chunkCheck (c : Nat) : Bool := allPat12 15 (c * 32768)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_0 : allPat12 15 (0 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_1 : allPat12 15 (1 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_2 : allPat12 15 (2 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_3 : allPat12 15 (3 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_4 : allPat12 15 (4 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_5 : allPat12 15 (5 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_6 : allPat12 15 (6 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_7 : allPat12 15 (7 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_8 : allPat12 15 (8 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_9 : allPat12 15 (9 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_10 : allPat12 15 (10 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_11 : allPat12 15 (11 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_12 : allPat12 15 (12 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_13 : allPat12 15 (13 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_14 : allPat12 15 (14 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_15 : allPat12 15 (15 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_16 : allPat12 15 (16 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_17 : allPat12 15 (17 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_18 : allPat12 15 (18 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_19 : allPat12 15 (19 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_20 : allPat12 15 (20 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_21 : allPat12 15 (21 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_22 : allPat12 15 (22 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_23 : allPat12 15 (23 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_24 : allPat12 15 (24 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_25 : allPat12 15 (25 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_26 : allPat12 15 (26 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_27 : allPat12 15 (27 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_28 : allPat12 15 (28 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_29 : allPat12 15 (29 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_30 : allPat12 15 (30 * 32768) = true := by rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 200000 in
theorem chunk12_31 : allPat12 15 (31 * 32768) = true := by rfl

set_option maxHeartbeats 100000000 in
theorem antichecker12 : And (allPat12 15 (0 * 32768) = true) (And (allPat12 15 (1 * 32768) = true) (And (allPat12 15 (2 * 32768) = true) (And (allPat12 15 (3 * 32768) = true) (And (allPat12 15 (4 * 32768) = true) (And (allPat12 15 (5 * 32768) = true) (And (allPat12 15 (6 * 32768) = true) (And (allPat12 15 (7 * 32768) = true) (And (allPat12 15 (8 * 32768) = true) (And (allPat12 15 (9 * 32768) = true) (And (allPat12 15 (10 * 32768) = true) (And (allPat12 15 (11 * 32768) = true) (And (allPat12 15 (12 * 32768) = true) (And (allPat12 15 (13 * 32768) = true) (And (allPat12 15 (14 * 32768) = true) (And (allPat12 15 (15 * 32768) = true) (And (allPat12 15 (16 * 32768) = true) (And (allPat12 15 (17 * 32768) = true) (And (allPat12 15 (18 * 32768) = true) (And (allPat12 15 (19 * 32768) = true) (And (allPat12 15 (20 * 32768) = true) (And (allPat12 15 (21 * 32768) = true) (And (allPat12 15 (22 * 32768) = true) (And (allPat12 15 (23 * 32768) = true) (And (allPat12 15 (24 * 32768) = true) (And (allPat12 15 (25 * 32768) = true) (And (allPat12 15 (26 * 32768) = true) (And (allPat12 15 (27 * 32768) = true) (And (allPat12 15 (28 * 32768) = true) (And (allPat12 15 (29 * 32768) = true) (And (allPat12 15 (30 * 32768) = true) (allPat12 15 (31 * 32768) = true))))))))))))))))))))))))))))))) :=
  And.intro chunk12_0 (And.intro chunk12_1 (And.intro chunk12_2 (And.intro chunk12_3 (And.intro chunk12_4 (And.intro chunk12_5 (And.intro chunk12_6 (And.intro chunk12_7 (And.intro chunk12_8 (And.intro chunk12_9 (And.intro chunk12_10 (And.intro chunk12_11 (And.intro chunk12_12 (And.intro chunk12_13 (And.intro chunk12_14 (And.intro chunk12_15 (And.intro chunk12_16 (And.intro chunk12_17 (And.intro chunk12_18 (And.intro chunk12_19 (And.intro chunk12_20 (And.intro chunk12_21 (And.intro chunk12_22 (And.intro chunk12_23 (And.intro chunk12_24 (And.intro chunk12_25 (And.intro chunk12_26 (And.intro chunk12_27 (And.intro chunk12_28 (And.intro chunk12_29 (And.intro chunk12_30 (chunk12_31)))))))))))))))))))))))))))))))

