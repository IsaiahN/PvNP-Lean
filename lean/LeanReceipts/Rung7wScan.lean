import LeanReceipts.Rung7wChunks0
import LeanReceipts.Rung7wChunks1
import LeanReceipts.Rung7wChunks2
import LeanReceipts.Rung7wChunks3
import LeanReceipts.Rung7wChunks4
import LeanReceipts.Rung7wChunks5
import LeanReceipts.Rung7wChunks6
import LeanReceipts.Rung7wChunks7

/-!
# Rung7wScan — the s=7 scan receipt's conjunction form (zero kernel-evals)

The 29 chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=7 SCAN RECEIPT (the conjunction form): the full scan over all 3^10
patterns stated as the 29 chunk-theorems AND-composed. -/
def ReceiptRung7wFull : Prop :=
  (allW7 11 0 = true)
    ∧ (allW7 11 2048 = true)
    ∧ (allW7 11 4096 = true)
    ∧ (allW7 11 6144 = true)
    ∧ (allW7 11 8192 = true)
    ∧ (allW7 11 10240 = true)
    ∧ (allW7 11 12288 = true)
    ∧ (allW7 11 14336 = true)
    ∧ (allW7 11 16384 = true)
    ∧ (allW7 11 18432 = true)
    ∧ (allW7 11 20480 = true)
    ∧ (allW7 11 22528 = true)
    ∧ (allW7 11 24576 = true)
    ∧ (allW7 11 26624 = true)
    ∧ (allW7 11 28672 = true)
    ∧ (allW7 11 30720 = true)
    ∧ (allW7 11 32768 = true)
    ∧ (allW7 11 34816 = true)
    ∧ (allW7 11 36864 = true)
    ∧ (allW7 11 38912 = true)
    ∧ (allW7 11 40960 = true)
    ∧ (allW7 11 43008 = true)
    ∧ (allW7 11 45056 = true)
    ∧ (allW7 11 47104 = true)
    ∧ (allW7 11 49152 = true)
    ∧ (allW7 11 51200 = true)
    ∧ (allW7 11 53248 = true)
    ∧ (allW7 11 55296 = true)
    ∧ (allW7 11 57344 = true)

theorem receipt_scan_rung7w_full : ReceiptRung7wFull :=
  ⟨wchunk7_0, ⟨wchunk7_1, ⟨wchunk7_2, ⟨wchunk7_3, ⟨wchunk7_4, ⟨wchunk7_5, ⟨wchunk7_6, ⟨wchunk7_7, ⟨wchunk7_8, ⟨wchunk7_9, ⟨wchunk7_10, ⟨wchunk7_11, ⟨wchunk7_12, ⟨wchunk7_13, ⟨wchunk7_14, ⟨wchunk7_15, ⟨wchunk7_16, ⟨wchunk7_17, ⟨wchunk7_18, ⟨wchunk7_19, ⟨wchunk7_20, ⟨wchunk7_21, ⟨wchunk7_22, ⟨wchunk7_23, ⟨wchunk7_24, ⟨wchunk7_25, ⟨wchunk7_26, ⟨wchunk7_27, wchunk7_28⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- THE s=7 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung7w : Prop := ReceiptRung7wFull

theorem receipt_scan_rung7w : ReceiptRung7w := receipt_scan_rung7w_full
