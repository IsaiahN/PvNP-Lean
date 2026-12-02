import LeanReceipts.Rung12wC0
import LeanReceipts.Rung12wC1
import LeanReceipts.Rung12wC2
import LeanReceipts.Rung12wC3
import LeanReceipts.Rung12wC4
import LeanReceipts.Rung12wC5
import LeanReceipts.Rung12wC6
import LeanReceipts.Rung12wC7

/-!
# RUNG 12 (n=10): the weighted-scan receipt - the fractional regime's first Lean proof

The s=12 WITNESS at n=10 via the scaled-integer dual certificate: the weights are dyadic
(0, 1/2, 1) scaled by 2 to integers; 18 weighted ON points carry total 25; every admissible
subcube carries at most 2 (the complete scan over all 3^10 = 59,049 patterns, chunked as 32
theorems of 2^11 = 2,048 patterns each, SPLIT ACROSS 8 MODULE FILES per run 291 - the
crash-recovery restructure: each file is its own process and its own banked .olean).
The mass argument: 12 cubes x 2 = 24 < 25. The per-pattern check: a pattern either errs on
an OFF point (vacuous - it cannot appear in a correct DNF) or carries the load bound.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE RUNG-12 WEIGHTED RECEIPT: the composed scan, kernel-certified by the chunk
composition (the file-split version: the chunks live in Rung12wC0..C7). -/
theorem receipt_scan_rung12w : ReceiptRung12w :=
  -- THE DEF-UPGRADE ALIAS (run 322): the def now IS the 32-AND this
  -- file's Full-form names; the banked And-intro chain proves it with
  -- zero kernel-evals.
  receipt_scan_rung12w_full

/-- THE UPGRADED RECEIPT (the conjunction form, run 267): the full scan stated as the 32
chunk-theorems AND-composed - the definition side-steps the tree-unfolding problem
entirely. The conjunction form's proof is trivial chunk-introduction. -/
def ReceiptRung12wFull : Prop :=
    (allW12 11 0 = true)
      ∧ (allW12 11 2048 = true)
      ∧ (allW12 11 4096 = true)
      ∧ (allW12 11 6144 = true)
      ∧ (allW12 11 8192 = true)
      ∧ (allW12 11 10240 = true)
      ∧ (allW12 11 12288 = true)
      ∧ (allW12 11 14336 = true)
      ∧ (allW12 11 16384 = true)
      ∧ (allW12 11 18432 = true)
      ∧ (allW12 11 20480 = true)
      ∧ (allW12 11 22528 = true)
      ∧ (allW12 11 24576 = true)
      ∧ (allW12 11 26624 = true)
      ∧ (allW12 11 28672 = true)
      ∧ (allW12 11 30720 = true)
      ∧ (allW12 11 32768 = true)
      ∧ (allW12 11 34816 = true)
      ∧ (allW12 11 36864 = true)
      ∧ (allW12 11 38912 = true)
      ∧ (allW12 11 40960 = true)
      ∧ (allW12 11 43008 = true)
      ∧ (allW12 11 45056 = true)
      ∧ (allW12 11 47104 = true)
      ∧ (allW12 11 49152 = true)
      ∧ (allW12 11 51200 = true)
      ∧ (allW12 11 53248 = true)
      ∧ (allW12 11 55296 = true)
      ∧ (allW12 11 57344 = true)
      ∧ (allW12 11 59392 = true)
      ∧ (allW12 11 61440 = true)
      ∧ (allW12 11 63488 = true)

theorem receipt_scan_rung12w_full : ReceiptRung12wFull :=
  -- THE SIMP REPLACEMENT (run 299-300, the bisection verdict): the simp over
  -- the 32-conjunct goal peaked at 37.5 GB (probe B2); the rfl is innocent
  -- (1.3 GB, probe B1). The proof is the right-nested And-intro chain - a
  -- tiny proof term, no evaluation, no simp. (v2: 31 opens, the innermost
  -- pair <h30, h31>, 31 closes - the v1 count was 32/31 with a 1-arg
  -- innermost, both wrong.)
  ⟨wchunk12_0, ⟨wchunk12_1, ⟨wchunk12_2, ⟨wchunk12_3, ⟨wchunk12_4, ⟨wchunk12_5, ⟨wchunk12_6, ⟨wchunk12_7, ⟨wchunk12_8, ⟨wchunk12_9, ⟨wchunk12_10, ⟨wchunk12_11, ⟨wchunk12_12, ⟨wchunk12_13, ⟨wchunk12_14, ⟨wchunk12_15, ⟨wchunk12_16, ⟨wchunk12_17, ⟨wchunk12_18, ⟨wchunk12_19, ⟨wchunk12_20, ⟨wchunk12_21, ⟨wchunk12_22, ⟨wchunk12_23, ⟨wchunk12_24, ⟨wchunk12_25, ⟨wchunk12_26, ⟨wchunk12_27, ⟨wchunk12_28, ⟨wchunk12_29, ⟨wchunk12_30, wchunk12_31⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
