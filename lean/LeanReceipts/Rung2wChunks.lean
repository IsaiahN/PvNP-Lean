import LeanReceipts.Rung2wDefs

-- THE CHUNK FILE (the Rung12wC pattern, 4 heavy kernel-decides): each theorem is one
-- rfl that expands 2^11 = 2048 leaf checks; 4 chunks cover [0, 8192) >= 3^8 = 6561.
-- Each leaf is ~42 litSat evals (0.08x the landed s=12 chunk leaf).

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk2_0 : allW2 11 0 = true := rfl
theorem wchunk2_1 : allW2 11 2048 = true := rfl
theorem wchunk2_2 : allW2 11 4096 = true := rfl
theorem wchunk2_3 : allW2 11 6144 = true := rfl
