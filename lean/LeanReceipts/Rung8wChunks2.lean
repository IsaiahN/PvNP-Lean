import LeanReceipts.Rung8wDefs

-- THE CHUNK FILE 2 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~300
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk8_8 : allW8 11 16384 = true := rfl
theorem wchunk8_9 : allW8 11 18432 = true := rfl
theorem wchunk8_10 : allW8 11 20480 = true := rfl
theorem wchunk8_11 : allW8 11 22528 = true := rfl
