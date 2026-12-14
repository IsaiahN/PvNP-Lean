import LeanReceipts.Rung10wDefs

-- THE CHUNK FILE 0 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~380
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk10_0 : allW10 11 0 = true := rfl
theorem wchunk10_1 : allW10 11 2048 = true := rfl
theorem wchunk10_2 : allW10 11 4096 = true := rfl
theorem wchunk10_3 : allW10 11 6144 = true := rfl
