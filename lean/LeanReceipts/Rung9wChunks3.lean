import LeanReceipts.Rung9wDefs

-- THE CHUNK FILE 3 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~340
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk9_12 : allW9 11 24576 = true := rfl
theorem wchunk9_13 : allW9 11 26624 = true := rfl
theorem wchunk9_14 : allW9 11 28672 = true := rfl
theorem wchunk9_15 : allW9 11 30720 = true := rfl
