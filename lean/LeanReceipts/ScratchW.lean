import LeanReceipts.Statement
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 1000000 in
theorem t1 : ReceiptRung12w := rfl
set_option maxHeartbeats 100000000 in
theorem t2 : allW12 16 0 = true := by rfl
#print axioms t1
