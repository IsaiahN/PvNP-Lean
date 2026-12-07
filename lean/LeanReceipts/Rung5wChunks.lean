import LeanReceipts.Rung5wDefs

-- THE CHUNK FILE (the landed Rung2wChunks pattern, 4 heavy kernel-decides): each
-- theorem is one rfl that expands 2^11 = 2048 leaf checks; 4 chunks cover
-- [0, 8192) >= 3^8 = 6561.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk5_0 : allW5 11 0 = true := rfl
theorem wchunk5_1 : allW5 11 2048 = true := rfl
theorem wchunk5_2 : allW5 11 4096 = true := rfl
theorem wchunk5_3 : allW5 11 6144 = true := rfl
