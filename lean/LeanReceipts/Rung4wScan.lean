import LeanReceipts.Rung4wChunks

/-!
# Rung4wScan — the s=4 scan receipt's conjunction form (zero kernel-evals)

The 4 chunk-theorems AND-composed (the landed ReceiptRung2wFull's shape): the
proof is the right-nested And-intro chain — a tiny proof term, no evaluation, no
simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=4 SCAN RECEIPT (the conjunction form): the full scan over all 3^8
patterns stated as the 4 chunk-theorems AND-composed. -/
def ReceiptRung4wFull : Prop :=
  (allW4 11 0 = true)
    ∧ (allW4 11 2048 = true)
    ∧ (allW4 11 4096 = true)
    ∧ (allW4 11 6144 = true)

theorem receipt_scan_rung4w_full : ReceiptRung4wFull :=
  ⟨wchunk4_0, ⟨wchunk4_1, ⟨wchunk4_2, wchunk4_3⟩⟩⟩

/-- THE s=4 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung2w's shape). -/
def ReceiptRung4w : Prop := ReceiptRung4wFull

theorem receipt_scan_rung4w : ReceiptRung4w := receipt_scan_rung4w_full
