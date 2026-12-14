import LeanReceipts.Rung9wDefs

-- THE CHUNK FILE 4 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~340
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk9_16 : allW9 11 32768 = true := rfl
theorem wchunk9_17 : allW9 11 34816 = true := rfl
theorem wchunk9_18 : allW9 11 36864 = true := rfl
theorem wchunk9_19 : allW9 11 38912 = true := rfl
