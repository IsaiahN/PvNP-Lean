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

-- B5QFixF6s3ErrBL9: the take-form thread with LITERAL counts (no subtractions).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3bl9_base : ((Fpairs6s3.drop 20000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3bl9_19800 : ((Fpairs6s3.drop 19800).take 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19800 200 0 v4e3_chunk_19800 v4e3bl9_base

theorem v4e3bl9_19600 : ((Fpairs6s3.drop 19600).take 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19600 200 200 v4e3_chunk_19600 v4e3bl9_19800

theorem v4e3bl9_19400 : ((Fpairs6s3.drop 19400).take 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19400 200 400 v4e3_chunk_19400 v4e3bl9_19600

theorem v4e3bl9_19200 : ((Fpairs6s3.drop 19200).take 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19200 200 600 v4e3_chunk_19200 v4e3bl9_19400

theorem v4e3bl9_19000 : ((Fpairs6s3.drop 19000).take 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19000 200 800 v4e3_chunk_19000 v4e3bl9_19200

theorem v4e3bl9_18800 : ((Fpairs6s3.drop 18800).take 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18800 200 1000 v4e3_chunk_18800 v4e3bl9_19000

theorem v4e3bl9_18600 : ((Fpairs6s3.drop 18600).take 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18600 200 1200 v4e3_chunk_18600 v4e3bl9_18800

theorem v4e3bl9_18400 : ((Fpairs6s3.drop 18400).take 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18400 200 1400 v4e3_chunk_18400 v4e3bl9_18600

theorem v4e3bl9_18200 : ((Fpairs6s3.drop 18200).take 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18200 200 1600 v4e3_chunk_18200 v4e3bl9_18400

theorem v4e3bl9_18000 : ((Fpairs6s3.drop 18000).take 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 18000 200 1800 v4e3_chunk_18000 v4e3bl9_18200

end B5Q
