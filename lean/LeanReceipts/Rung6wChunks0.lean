import LeanReceipts.Rung6wDefs

-- THE CHUNK FILE 0 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~200
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk6_0 : allW6 11 0 = true := rfl
theorem wchunk6_1 : allW6 11 2048 = true := rfl
theorem wchunk6_2 : allW6 11 4096 = true := rfl
theorem wchunk6_3 : allW6 11 6144 = true := rfl
