import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QTakeSplit

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5

-- B5QFixF6s3ErrT9: the SELF-CONTAINED take-form thread over [a in [18000, 20000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3t9_base : ((Fpairs6s3.drop 20000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3t9_19800 : ((Fpairs6s3.drop 19800).take (20000 - 19800)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19800 200 (20000 - 19800 - 200) v4e3_chunk_19800 v4e3t9_base

theorem v4e3t9_19600 : ((Fpairs6s3.drop 19600).take (20000 - 19600)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19600 200 (20000 - 19600 - 200) v4e3_chunk_19600 v4e3t9_19800

theorem v4e3t9_19400 : ((Fpairs6s3.drop 19400).take (20000 - 19400)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19400 200 (20000 - 19400 - 200) v4e3_chunk_19400 v4e3t9_19600

theorem v4e3t9_19200 : ((Fpairs6s3.drop 19200).take (20000 - 19200)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19200 200 (20000 - 19200 - 200) v4e3_chunk_19200 v4e3t9_19400

theorem v4e3t9_19000 : ((Fpairs6s3.drop 19000).take (20000 - 19000)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19000 200 (20000 - 19000 - 200) v4e3_chunk_19000 v4e3t9_19200

theorem v4e3t9_18800 : ((Fpairs6s3.drop 18800).take (20000 - 18800)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18800 200 (20000 - 18800 - 200) v4e3_chunk_18800 v4e3t9_19000

theorem v4e3t9_18600 : ((Fpairs6s3.drop 18600).take (20000 - 18600)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18600 200 (20000 - 18600 - 200) v4e3_chunk_18600 v4e3t9_18800

theorem v4e3t9_18400 : ((Fpairs6s3.drop 18400).take (20000 - 18400)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18400 200 (20000 - 18400 - 200) v4e3_chunk_18400 v4e3t9_18600

theorem v4e3t9_18200 : ((Fpairs6s3.drop 18200).take (20000 - 18200)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18200 200 (20000 - 18200 - 200) v4e3_chunk_18200 v4e3t9_18400

theorem v4e3t9_18000 : ((Fpairs6s3.drop 18000).take (20000 - 18000)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18000 200 (20000 - 18000 - 200) v4e3_chunk_18000 v4e3t9_18200

end B5Q
