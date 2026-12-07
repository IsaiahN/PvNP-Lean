import LeanReceipts.Rung2wChunks

/-!
# Rung2wScan — the s=2 scan receipt's conjunction form (zero kernel-evals)

The 4 chunk-theorems AND-composed (the landed ReceiptRung12wFull's shape): the proof
is the right-nested And-intro chain — a tiny proof term, no evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=2 SCAN RECEIPT (the conjunction form): the full scan over all 3^8 patterns
stated as the 4 chunk-theorems AND-composed. -/
def ReceiptRung2wFull : Prop :=
  (allW2 11 0 = true)
    ∧ (allW2 11 2048 = true)
    ∧ (allW2 11 4096 = true)
    ∧ (allW2 11 6144 = true)

theorem receipt_scan_rung2w_full : ReceiptRung2wFull :=
  ⟨wchunk2_0, ⟨wchunk2_1, ⟨wchunk2_2, wchunk2_3⟩⟩⟩

/-- THE s=2 SCAN RECEIPT (the def-upgrade alias, the landed receipt_scan_rung12w's
shape). -/
def ReceiptRung2w : Prop := ReceiptRung2wFull

theorem receipt_scan_rung2w : ReceiptRung2w := receipt_scan_rung2w_full
