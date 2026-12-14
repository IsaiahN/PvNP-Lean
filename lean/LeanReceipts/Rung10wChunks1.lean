import LeanReceipts.Rung10wDefs

-- THE CHUNK FILE 1 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~380
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk10_4 : allW10 11 8192 = true := rfl
theorem wchunk10_5 : allW10 11 10240 = true := rfl
theorem wchunk10_6 : allW10 11 12288 = true := rfl
theorem wchunk10_7 : allW10 11 14336 = true := rfl
