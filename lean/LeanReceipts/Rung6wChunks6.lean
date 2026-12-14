import LeanReceipts.Rung6wDefs

-- THE CHUNK FILE 6 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~200
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk6_24 : allW6 11 49152 = true := rfl
theorem wchunk6_25 : allW6 11 51200 = true := rfl
theorem wchunk6_26 : allW6 11 53248 = true := rfl
theorem wchunk6_27 : allW6 11 55296 = true := rfl
