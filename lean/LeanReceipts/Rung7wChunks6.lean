import LeanReceipts.Rung7wDefs

-- THE CHUNK FILE 6 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~230
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk7_24 : allW7 11 49152 = true := rfl
theorem wchunk7_25 : allW7 11 51200 = true := rfl
theorem wchunk7_26 : allW7 11 53248 = true := rfl
theorem wchunk7_27 : allW7 11 55296 = true := rfl
