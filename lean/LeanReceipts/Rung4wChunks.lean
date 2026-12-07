import LeanReceipts.Rung4wDefs

-- THE CHUNK FILE (the landed Rung2wChunks pattern, 4 heavy kernel-decides): each
-- theorem is one rfl that expands 2^11 = 2048 leaf checks; 4 chunks cover
-- [0, 8192) >= 3^8 = 6561.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk4_0 : allW4 11 0 = true := rfl
theorem wchunk4_1 : allW4 11 2048 = true := rfl
theorem wchunk4_2 : allW4 11 4096 = true := rfl
theorem wchunk4_3 : allW4 11 6144 = true := rfl
