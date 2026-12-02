import LeanReceipts.Statement

-- THE BISECTION PROBE B1 (run 299): the composition's rfl ALONE.
-- ReceiptRung12w = allW12 10 0 = true (Statement:486). The C-file scaling
-- (<=5 GB per 8192 slots) predicts this 1024-slot eval is cheap; if B1 peaks
-- big, the rfl's elaborator/kernel eval is the composition's hog and the
-- slot-scaling model was wrong.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem b1_probe : ReceiptRung12w := rfl
