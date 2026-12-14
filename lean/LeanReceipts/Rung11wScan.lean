import LeanReceipts.Rung11wChunks0
import LeanReceipts.Rung11wChunks1
import LeanReceipts.Rung11wChunks2
import LeanReceipts.Rung11wChunks3
import LeanReceipts.Rung11wChunks4
import LeanReceipts.Rung11wChunks5
import LeanReceipts.Rung11wChunks6
import LeanReceipts.Rung11wChunks7

/-!
# Rung11wScan — the s=11 scan receipt's conjunction form (zero kernel-evals)

The 29 chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=11 SCAN RECEIPT (the conjunction form): the full scan over all 3^10
patterns stated as the 29 chunk-theorems AND-composed. -/
def ReceiptRung11wFull : Prop :=
  (allW11 11 0 = true)
    ∧ (allW11 11 2048 = true)
    ∧ (allW11 11 4096 = true)
    ∧ (allW11 11 6144 = true)
    ∧ (allW11 11 8192 = true)
    ∧ (allW11 11 10240 = true)
    ∧ (allW11 11 12288 = true)
    ∧ (allW11 11 14336 = true)
    ∧ (allW11 11 16384 = true)
    ∧ (allW11 11 18432 = true)
    ∧ (allW11 11 20480 = true)
    ∧ (allW11 11 22528 = true)
    ∧ (allW11 11 24576 = true)
    ∧ (allW11 11 26624 = true)
    ∧ (allW11 11 28672 = true)
    ∧ (allW11 11 30720 = true)
    ∧ (allW11 11 32768 = true)
    ∧ (allW11 11 34816 = true)
    ∧ (allW11 11 36864 = true)
    ∧ (allW11 11 38912 = true)
    ∧ (allW11 11 40960 = true)
    ∧ (allW11 11 43008 = true)
    ∧ (allW11 11 45056 = true)
    ∧ (allW11 11 47104 = true)
    ∧ (allW11 11 49152 = true)
    ∧ (allW11 11 51200 = true)
    ∧ (allW11 11 53248 = true)
    ∧ (allW11 11 55296 = true)
    ∧ (allW11 11 57344 = true)

theorem receipt_scan_rung11w_full : ReceiptRung11wFull :=
  ⟨wchunk11_0, ⟨wchunk11_1, ⟨wchunk11_2, ⟨wchunk11_3, ⟨wchunk11_4, ⟨wchunk11_5, ⟨wchunk11_6, ⟨wchunk11_7, ⟨wchunk11_8, ⟨wchunk11_9, ⟨wchunk11_10, ⟨wchunk11_11, ⟨wchunk11_12, ⟨wchunk11_13, ⟨wchunk11_14, ⟨wchunk11_15, ⟨wchunk11_16, ⟨wchunk11_17, ⟨wchunk11_18, ⟨wchunk11_19, ⟨wchunk11_20, ⟨wchunk11_21, ⟨wchunk11_22, ⟨wchunk11_23, ⟨wchunk11_24, ⟨wchunk11_25, ⟨wchunk11_26, ⟨wchunk11_27, wchunk11_28⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- THE s=11 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung11w : Prop := ReceiptRung11wFull

theorem receipt_scan_rung11w : ReceiptRung11w := receipt_scan_rung11w_full
