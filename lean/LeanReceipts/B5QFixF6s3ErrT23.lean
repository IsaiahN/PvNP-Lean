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

-- B5QFixF6s3ErrT23: the SELF-CONTAINED take-form thread over [a in [46000, 46792)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3t23_base : ((Fpairs6s3.drop 46792).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3t23_46600 : ((Fpairs6s3.drop 46600).take (46792 - 46600)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46600 192 (46792 - 46600 - 192) v4e3_chunk_46600 v4e3t23_base

theorem v4e3t23_46400 : ((Fpairs6s3.drop 46400).take (46792 - 46400)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46400 200 (46792 - 46400 - 200) v4e3_chunk_46400 v4e3t23_46600

theorem v4e3t23_46200 : ((Fpairs6s3.drop 46200).take (46792 - 46200)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46200 200 (46792 - 46200 - 200) v4e3_chunk_46200 v4e3t23_46400

theorem v4e3t23_46000 : ((Fpairs6s3.drop 46000).take (46792 - 46000)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46000 200 (46792 - 46000 - 200) v4e3_chunk_46000 v4e3t23_46200

end B5Q
