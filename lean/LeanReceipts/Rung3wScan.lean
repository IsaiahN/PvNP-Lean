import LeanReceipts.Rung3wChunks

/-!
# Rung3wScan — the s=3 scan receipt's conjunction form (zero kernel-evals)

The 4 chunk-theorems AND-composed (the landed ReceiptRung2wFull's shape): the
proof is the right-nested And-intro chain — a tiny proof term, no evaluation, no
simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=3 SCAN RECEIPT (the conjunction form): the full scan over all 3^8
patterns stated as the 4 chunk-theorems AND-composed. -/
def ReceiptRung3wFull : Prop :=
  (allW3 11 0 = true)
    ∧ (allW3 11 2048 = true)
    ∧ (allW3 11 4096 = true)
    ∧ (allW3 11 6144 = true)

theorem receipt_scan_rung3w_full : ReceiptRung3wFull :=
  ⟨wchunk3_0, ⟨wchunk3_1, ⟨wchunk3_2, wchunk3_3⟩⟩⟩

/-- THE s=3 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung2w's shape). -/
def ReceiptRung3w : Prop := ReceiptRung3wFull

theorem receipt_scan_rung3w : ReceiptRung3w := receipt_scan_rung3w_full
