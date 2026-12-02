import LeanReceipts.Statement

-- THE CHUNK-FILE SPLIT (run 291): the crash-recovery restructure. Each file
-- elaborates 4 kernel-evals in its OWN lean process (the ~4-6 GB peak retires
-- the 47 GB single-process profile); lake banks each finished file's .olean
-- and SKIPS it on relaunch - a crash mid-build loses only the file in flight,
-- and the same command resumes from the banked modules.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk12_16 : allW12 11 32768 = true := rfl
theorem wchunk12_17 : allW12 11 34816 = true := rfl
theorem wchunk12_18 : allW12 11 36864 = true := rfl
theorem wchunk12_19 : allW12 11 38912 = true := rfl
