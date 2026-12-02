import LeanReceipts.Rung12wC0
import LeanReceipts.Rung12wC1
import LeanReceipts.Rung12wC2
import LeanReceipts.Rung12wC3
import LeanReceipts.Rung12wC4
import LeanReceipts.Rung12wC5
import LeanReceipts.Rung12wC6
import LeanReceipts.Rung12wC7

-- THE BISECTION PROBE B2 (run 299): the composition's simp-conjunction proof
-- ALONE (the Full-form receipt's proof, no rfl). If B2 peaks big while B1 is
-- small, the simp is the hog; if both are small, the hog is the two-together
-- and the composition file splits into two bankable halves.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

def B2Full : Prop :=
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

theorem b2_probe : B2Full := by
  unfold B2Full
  simp [wchunk12_0, wchunk12_1, wchunk12_2, wchunk12_3, wchunk12_4, wchunk12_5,
        wchunk12_6, wchunk12_7, wchunk12_8, wchunk12_9, wchunk12_10, wchunk12_11,
        wchunk12_12, wchunk12_13, wchunk12_14, wchunk12_15, wchunk12_16, wchunk12_17,
        wchunk12_18, wchunk12_19, wchunk12_20, wchunk12_21, wchunk12_22, wchunk12_23,
        wchunk12_24, wchunk12_25, wchunk12_26, wchunk12_27, wchunk12_28, wchunk12_29,
        wchunk12_30, wchunk12_31]
