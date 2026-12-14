import LeanReceipts.Rung8wChunks0
import LeanReceipts.Rung8wChunks1
import LeanReceipts.Rung8wChunks2
import LeanReceipts.Rung8wChunks3
import LeanReceipts.Rung8wChunks4
import LeanReceipts.Rung8wChunks5
import LeanReceipts.Rung8wChunks6
import LeanReceipts.Rung8wChunks7

/-!
# Rung8wScan — the s=8 scan receipt's conjunction form (zero kernel-evals)

The 29 chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=8 SCAN RECEIPT (the conjunction form): the full scan over all 3^10
patterns stated as the 29 chunk-theorems AND-composed. -/
def ReceiptRung8wFull : Prop :=
  (allW8 11 0 = true)
    ∧ (allW8 11 2048 = true)
    ∧ (allW8 11 4096 = true)
    ∧ (allW8 11 6144 = true)
    ∧ (allW8 11 8192 = true)
    ∧ (allW8 11 10240 = true)
    ∧ (allW8 11 12288 = true)
    ∧ (allW8 11 14336 = true)
    ∧ (allW8 11 16384 = true)
    ∧ (allW8 11 18432 = true)
    ∧ (allW8 11 20480 = true)
    ∧ (allW8 11 22528 = true)
    ∧ (allW8 11 24576 = true)
    ∧ (allW8 11 26624 = true)
    ∧ (allW8 11 28672 = true)
    ∧ (allW8 11 30720 = true)
    ∧ (allW8 11 32768 = true)
    ∧ (allW8 11 34816 = true)
    ∧ (allW8 11 36864 = true)
    ∧ (allW8 11 38912 = true)
    ∧ (allW8 11 40960 = true)
    ∧ (allW8 11 43008 = true)
    ∧ (allW8 11 45056 = true)
    ∧ (allW8 11 47104 = true)
    ∧ (allW8 11 49152 = true)
    ∧ (allW8 11 51200 = true)
    ∧ (allW8 11 53248 = true)
    ∧ (allW8 11 55296 = true)
    ∧ (allW8 11 57344 = true)

theorem receipt_scan_rung8w_full : ReceiptRung8wFull :=
  ⟨wchunk8_0, ⟨wchunk8_1, ⟨wchunk8_2, ⟨wchunk8_3, ⟨wchunk8_4, ⟨wchunk8_5, ⟨wchunk8_6, ⟨wchunk8_7, ⟨wchunk8_8, ⟨wchunk8_9, ⟨wchunk8_10, ⟨wchunk8_11, ⟨wchunk8_12, ⟨wchunk8_13, ⟨wchunk8_14, ⟨wchunk8_15, ⟨wchunk8_16, ⟨wchunk8_17, ⟨wchunk8_18, ⟨wchunk8_19, ⟨wchunk8_20, ⟨wchunk8_21, ⟨wchunk8_22, ⟨wchunk8_23, ⟨wchunk8_24, ⟨wchunk8_25, ⟨wchunk8_26, ⟨wchunk8_27, wchunk8_28⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- THE s=8 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung8w : Prop := ReceiptRung8wFull

theorem receipt_scan_rung8w : ReceiptRung8w := receipt_scan_rung8w_full
