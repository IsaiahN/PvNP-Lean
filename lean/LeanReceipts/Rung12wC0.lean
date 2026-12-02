import LeanReceipts.Statement

-- THE CHUNK-FILE SPLIT (run 291): the crash-recovery restructure. Each file
-- elaborates 4 kernel-evals in its OWN lean process (the ~4-6 GB peak retires
-- the 47 GB single-process profile); lake banks each finished file's .olean
-- and SKIPS it on relaunch - a crash mid-build loses only the file in flight,
-- and the same command resumes from the banked modules.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk12_0 : allW12 11 0 = true := rfl
theorem wchunk12_1 : allW12 11 2048 = true := rfl
theorem wchunk12_2 : allW12 11 4096 = true := rfl
theorem wchunk12_3 : allW12 11 6144 = true := rfl
