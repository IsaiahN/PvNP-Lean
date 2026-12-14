import LeanReceipts.Rung10wChunks0
import LeanReceipts.Rung10wChunks1
import LeanReceipts.Rung10wChunks2
import LeanReceipts.Rung10wChunks3
import LeanReceipts.Rung10wChunks4
import LeanReceipts.Rung10wChunks5
import LeanReceipts.Rung10wChunks6
import LeanReceipts.Rung10wChunks7

/-!
# Rung10wScan — the s=10 scan receipt's conjunction form (zero kernel-evals)

The 29 chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=10 SCAN RECEIPT (the conjunction form): the full scan over all 3^10
patterns stated as the 29 chunk-theorems AND-composed. -/
def ReceiptRung10wFull : Prop :=
  (allW10 11 0 = true)
    ∧ (allW10 11 2048 = true)
    ∧ (allW10 11 4096 = true)
    ∧ (allW10 11 6144 = true)
    ∧ (allW10 11 8192 = true)
    ∧ (allW10 11 10240 = true)
    ∧ (allW10 11 12288 = true)
    ∧ (allW10 11 14336 = true)
    ∧ (allW10 11 16384 = true)
    ∧ (allW10 11 18432 = true)
    ∧ (allW10 11 20480 = true)
    ∧ (allW10 11 22528 = true)
    ∧ (allW10 11 24576 = true)
    ∧ (allW10 11 26624 = true)
    ∧ (allW10 11 28672 = true)
    ∧ (allW10 11 30720 = true)
    ∧ (allW10 11 32768 = true)
    ∧ (allW10 11 34816 = true)
    ∧ (allW10 11 36864 = true)
    ∧ (allW10 11 38912 = true)
    ∧ (allW10 11 40960 = true)
    ∧ (allW10 11 43008 = true)
    ∧ (allW10 11 45056 = true)
    ∧ (allW10 11 47104 = true)
    ∧ (allW10 11 49152 = true)
    ∧ (allW10 11 51200 = true)
    ∧ (allW10 11 53248 = true)
    ∧ (allW10 11 55296 = true)
    ∧ (allW10 11 57344 = true)

theorem receipt_scan_rung10w_full : ReceiptRung10wFull :=
  ⟨wchunk10_0, ⟨wchunk10_1, ⟨wchunk10_2, ⟨wchunk10_3, ⟨wchunk10_4, ⟨wchunk10_5, ⟨wchunk10_6, ⟨wchunk10_7, ⟨wchunk10_8, ⟨wchunk10_9, ⟨wchunk10_10, ⟨wchunk10_11, ⟨wchunk10_12, ⟨wchunk10_13, ⟨wchunk10_14, ⟨wchunk10_15, ⟨wchunk10_16, ⟨wchunk10_17, ⟨wchunk10_18, ⟨wchunk10_19, ⟨wchunk10_20, ⟨wchunk10_21, ⟨wchunk10_22, ⟨wchunk10_23, ⟨wchunk10_24, ⟨wchunk10_25, ⟨wchunk10_26, ⟨wchunk10_27, wchunk10_28⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- THE s=10 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung10w : Prop := ReceiptRung10wFull

theorem receipt_scan_rung10w : ReceiptRung10w := receipt_scan_rung10w_full
