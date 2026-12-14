import LeanReceipts.Rung6wDefs

-- THE CHUNK FILE 1 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~200
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk6_4 : allW6 11 8192 = true := rfl
theorem wchunk6_5 : allW6 11 10240 = true := rfl
theorem wchunk6_6 : allW6 11 12288 = true := rfl
theorem wchunk6_7 : allW6 11 14336 = true := rfl
