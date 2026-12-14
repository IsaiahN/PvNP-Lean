import LeanReceipts.Rung9wChunks0
import LeanReceipts.Rung9wChunks1
import LeanReceipts.Rung9wChunks2
import LeanReceipts.Rung9wChunks3
import LeanReceipts.Rung9wChunks4
import LeanReceipts.Rung9wChunks5
import LeanReceipts.Rung9wChunks6
import LeanReceipts.Rung9wChunks7

/-!
# Rung9wScan — the s=9 scan receipt's conjunction form (zero kernel-evals)

The 29 chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=9 SCAN RECEIPT (the conjunction form): the full scan over all 3^10
patterns stated as the 29 chunk-theorems AND-composed. -/
def ReceiptRung9wFull : Prop :=
  (allW9 11 0 = true)
    ∧ (allW9 11 2048 = true)
    ∧ (allW9 11 4096 = true)
    ∧ (allW9 11 6144 = true)
    ∧ (allW9 11 8192 = true)
    ∧ (allW9 11 10240 = true)
    ∧ (allW9 11 12288 = true)
    ∧ (allW9 11 14336 = true)
    ∧ (allW9 11 16384 = true)
    ∧ (allW9 11 18432 = true)
    ∧ (allW9 11 20480 = true)
    ∧ (allW9 11 22528 = true)
    ∧ (allW9 11 24576 = true)
    ∧ (allW9 11 26624 = true)
    ∧ (allW9 11 28672 = true)
    ∧ (allW9 11 30720 = true)
    ∧ (allW9 11 32768 = true)
    ∧ (allW9 11 34816 = true)
    ∧ (allW9 11 36864 = true)
    ∧ (allW9 11 38912 = true)
    ∧ (allW9 11 40960 = true)
    ∧ (allW9 11 43008 = true)
    ∧ (allW9 11 45056 = true)
    ∧ (allW9 11 47104 = true)
    ∧ (allW9 11 49152 = true)
    ∧ (allW9 11 51200 = true)
    ∧ (allW9 11 53248 = true)
    ∧ (allW9 11 55296 = true)
    ∧ (allW9 11 57344 = true)

theorem receipt_scan_rung9w_full : ReceiptRung9wFull :=
  ⟨wchunk9_0, ⟨wchunk9_1, ⟨wchunk9_2, ⟨wchunk9_3, ⟨wchunk9_4, ⟨wchunk9_5, ⟨wchunk9_6, ⟨wchunk9_7, ⟨wchunk9_8, ⟨wchunk9_9, ⟨wchunk9_10, ⟨wchunk9_11, ⟨wchunk9_12, ⟨wchunk9_13, ⟨wchunk9_14, ⟨wchunk9_15, ⟨wchunk9_16, ⟨wchunk9_17, ⟨wchunk9_18, ⟨wchunk9_19, ⟨wchunk9_20, ⟨wchunk9_21, ⟨wchunk9_22, ⟨wchunk9_23, ⟨wchunk9_24, ⟨wchunk9_25, ⟨wchunk9_26, ⟨wchunk9_27, wchunk9_28⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- THE s=9 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung9w : Prop := ReceiptRung9wFull

theorem receipt_scan_rung9w : ReceiptRung9w := receipt_scan_rung9w_full
