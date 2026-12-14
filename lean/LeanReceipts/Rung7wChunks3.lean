import LeanReceipts.Rung7wDefs

-- THE CHUNK FILE 3 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~230
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk7_12 : allW7 11 24576 = true := rfl
theorem wchunk7_13 : allW7 11 26624 = true := rfl
theorem wchunk7_14 : allW7 11 28672 = true := rfl
theorem wchunk7_15 : allW7 11 30720 = true := rfl
