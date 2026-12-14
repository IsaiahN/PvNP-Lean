import LeanReceipts.Rung8wDefs

-- THE CHUNK FILE 4 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~300
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk8_16 : allW8 11 32768 = true := rfl
theorem wchunk8_17 : allW8 11 34816 = true := rfl
theorem wchunk8_18 : allW8 11 36864 = true := rfl
theorem wchunk8_19 : allW8 11 38912 = true := rfl
