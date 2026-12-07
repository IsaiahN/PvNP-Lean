import LeanReceipts.Rung5wChunks

/-!
# Rung5wScan — the s=5 scan receipt's conjunction form (zero kernel-evals)

The 4 chunk-theorems AND-composed (the landed ReceiptRung2wFull's shape): the
proof is the right-nested And-intro chain — a tiny proof term, no evaluation, no
simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=5 SCAN RECEIPT (the conjunction form): the full scan over all 3^8
patterns stated as the 4 chunk-theorems AND-composed. -/
def ReceiptRung5wFull : Prop :=
  (allW5 11 0 = true)
    ∧ (allW5 11 2048 = true)
    ∧ (allW5 11 4096 = true)
    ∧ (allW5 11 6144 = true)

theorem receipt_scan_rung5w_full : ReceiptRung5wFull :=
  ⟨wchunk5_0, ⟨wchunk5_1, ⟨wchunk5_2, wchunk5_3⟩⟩⟩

/-- THE s=5 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung2w's shape). -/
def ReceiptRung5w : Prop := ReceiptRung5wFull

theorem receipt_scan_rung5w : ReceiptRung5w := receipt_scan_rung5w_full
