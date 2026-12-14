import LeanReceipts.Rung6wDefs

-- THE CHUNK FILE 7 (1 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~200
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk6_28 : allW6 11 57344 = true := rfl
