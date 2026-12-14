import LeanReceipts.Rung8wDefs

-- THE CHUNK FILE 6 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~300
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk8_24 : allW8 11 49152 = true := rfl
theorem wchunk8_25 : allW8 11 51200 = true := rfl
theorem wchunk8_26 : allW8 11 53248 = true := rfl
theorem wchunk8_27 : allW8 11 55296 = true := rfl
