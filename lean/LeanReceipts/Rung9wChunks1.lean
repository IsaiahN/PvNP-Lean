import LeanReceipts.Rung9wDefs

-- THE CHUNK FILE 1 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~340
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk9_4 : allW9 11 8192 = true := rfl
theorem wchunk9_5 : allW9 11 10240 = true := rfl
theorem wchunk9_6 : allW9 11 12288 = true := rfl
theorem wchunk9_7 : allW9 11 14336 = true := rfl
