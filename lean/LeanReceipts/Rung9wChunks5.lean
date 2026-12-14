import LeanReceipts.Rung9wDefs

-- THE CHUNK FILE 5 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~340
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk9_20 : allW9 11 40960 = true := rfl
theorem wchunk9_21 : allW9 11 43008 = true := rfl
theorem wchunk9_22 : allW9 11 45056 = true := rfl
theorem wchunk9_23 : allW9 11 47104 = true := rfl
