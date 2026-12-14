import LeanReceipts.Rung9wDefs

-- THE CHUNK FILE 6 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~340
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk9_24 : allW9 11 49152 = true := rfl
theorem wchunk9_25 : allW9 11 51200 = true := rfl
theorem wchunk9_26 : allW9 11 53248 = true := rfl
theorem wchunk9_27 : allW9 11 55296 = true := rfl
