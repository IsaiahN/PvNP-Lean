import LeanReceipts.Rung8wDefs

-- THE CHUNK FILE 0 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~300
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk8_0 : allW8 11 0 = true := rfl
theorem wchunk8_1 : allW8 11 2048 = true := rfl
theorem wchunk8_2 : allW8 11 4096 = true := rfl
theorem wchunk8_3 : allW8 11 6144 = true := rfl
