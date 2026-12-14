import LeanReceipts.Rung6wDefs

-- THE CHUNK FILE 4 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~200
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk6_16 : allW6 11 32768 = true := rfl
theorem wchunk6_17 : allW6 11 34816 = true := rfl
theorem wchunk6_18 : allW6 11 36864 = true := rfl
theorem wchunk6_19 : allW6 11 38912 = true := rfl
