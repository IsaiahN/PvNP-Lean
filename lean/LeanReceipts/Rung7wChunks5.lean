import LeanReceipts.Rung7wDefs

-- THE CHUNK FILE 5 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~230
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk7_20 : allW7 11 40960 = true := rfl
theorem wchunk7_21 : allW7 11 43008 = true := rfl
theorem wchunk7_22 : allW7 11 45056 = true := rfl
theorem wchunk7_23 : allW7 11 47104 = true := rfl
