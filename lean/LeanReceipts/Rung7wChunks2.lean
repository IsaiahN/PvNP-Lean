import LeanReceipts.Rung7wDefs

-- THE CHUNK FILE 2 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~230
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk7_8 : allW7 11 16384 = true := rfl
theorem wchunk7_9 : allW7 11 18432 = true := rfl
theorem wchunk7_10 : allW7 11 20480 = true := rfl
theorem wchunk7_11 : allW7 11 22528 = true := rfl
