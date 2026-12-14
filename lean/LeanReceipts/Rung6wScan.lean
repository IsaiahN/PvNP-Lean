import LeanReceipts.Rung6wChunks0
import LeanReceipts.Rung6wChunks1
import LeanReceipts.Rung6wChunks2
import LeanReceipts.Rung6wChunks3
import LeanReceipts.Rung6wChunks4
import LeanReceipts.Rung6wChunks5
import LeanReceipts.Rung6wChunks6
import LeanReceipts.Rung6wChunks7

/-!
# Rung6wScan — the s=6 scan receipt's conjunction form (zero kernel-evals)

The 29 chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=6 SCAN RECEIPT (the conjunction form): the full scan over all 3^10
patterns stated as the 29 chunk-theorems AND-composed. -/
def ReceiptRung6wFull : Prop :=
  (allW6 11 0 = true)
    ∧ (allW6 11 2048 = true)
    ∧ (allW6 11 4096 = true)
    ∧ (allW6 11 6144 = true)
    ∧ (allW6 11 8192 = true)
    ∧ (allW6 11 10240 = true)
    ∧ (allW6 11 12288 = true)
    ∧ (allW6 11 14336 = true)
    ∧ (allW6 11 16384 = true)
    ∧ (allW6 11 18432 = true)
    ∧ (allW6 11 20480 = true)
    ∧ (allW6 11 22528 = true)
    ∧ (allW6 11 24576 = true)
    ∧ (allW6 11 26624 = true)
    ∧ (allW6 11 28672 = true)
    ∧ (allW6 11 30720 = true)
    ∧ (allW6 11 32768 = true)
    ∧ (allW6 11 34816 = true)
    ∧ (allW6 11 36864 = true)
    ∧ (allW6 11 38912 = true)
    ∧ (allW6 11 40960 = true)
    ∧ (allW6 11 43008 = true)
    ∧ (allW6 11 45056 = true)
    ∧ (allW6 11 47104 = true)
    ∧ (allW6 11 49152 = true)
    ∧ (allW6 11 51200 = true)
    ∧ (allW6 11 53248 = true)
    ∧ (allW6 11 55296 = true)
    ∧ (allW6 11 57344 = true)

theorem receipt_scan_rung6w_full : ReceiptRung6wFull :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨wchunk6_0, wchunk6_1⟩, wchunk6_2⟩, wchunk6_3⟩, wchunk6_4⟩, wchunk6_5⟩, wchunk6_6⟩, wchunk6_7⟩, wchunk6_8⟩, wchunk6_9⟩, wchunk6_10⟩, wchunk6_11⟩, wchunk6_12⟩, wchunk6_13⟩, wchunk6_14⟩, wchunk6_15⟩, wchunk6_16⟩, wchunk6_17⟩, wchunk6_18⟩, wchunk6_19⟩, wchunk6_20⟩, wchunk6_21⟩, wchunk6_22⟩, wchunk6_23⟩, wchunk6_24⟩, wchunk6_25⟩, wchunk6_26⟩, wchunk6_27⟩, wchunk6_28⟩

/-- THE s=6 SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung6w : Prop := ReceiptRung6wFull

theorem receipt_scan_rung6w : ReceiptRung6w := receipt_scan_rung6w_full
