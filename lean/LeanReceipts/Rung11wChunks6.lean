import LeanReceipts.Rung11wDefs

-- THE CHUNK FILE 6 (4 heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~430
-- litSat evals; 29 chunks cover [0, 59392) >= 3^10 = 59049.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem wchunk11_24 : allW11 11 49152 = true := rfl
theorem wchunk11_25 : allW11 11 51200 = true := rfl
theorem wchunk11_26 : allW11 11 53248 = true := rfl
theorem wchunk11_27 : allW11 11 55296 = true := rfl
