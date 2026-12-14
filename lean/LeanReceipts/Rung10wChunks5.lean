import LeanReceipts.Rung10wDefs

-- THE CHUNK FILE 5 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~380
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk10_20 : allW10 11 40960 = true := rfl
theorem wchunk10_21 : allW10 11 43008 = true := rfl
theorem wchunk10_22 : allW10 11 45056 = true := rfl
theorem wchunk10_23 : allW10 11 47104 = true := rfl
