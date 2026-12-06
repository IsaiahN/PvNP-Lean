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

-- B5QFixF6s3ErrBL11: the take-form thread with LITERAL counts (no subtractions).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3bl11_base : ((Fpairs6s3.drop 24000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3bl11_23800 : ((Fpairs6s3.drop 23800).take 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23800 200 0 v4e3_chunk_23800 v4e3bl11_base

theorem v4e3bl11_23600 : ((Fpairs6s3.drop 23600).take 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23600 200 200 v4e3_chunk_23600 v4e3bl11_23800

theorem v4e3bl11_23400 : ((Fpairs6s3.drop 23400).take 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23400 200 400 v4e3_chunk_23400 v4e3bl11_23600

theorem v4e3bl11_23200 : ((Fpairs6s3.drop 23200).take 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23200 200 600 v4e3_chunk_23200 v4e3bl11_23400

theorem v4e3bl11_23000 : ((Fpairs6s3.drop 23000).take 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23000 200 800 v4e3_chunk_23000 v4e3bl11_23200

theorem v4e3bl11_22800 : ((Fpairs6s3.drop 22800).take 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22800 200 1000 v4e3_chunk_22800 v4e3bl11_23000

theorem v4e3bl11_22600 : ((Fpairs6s3.drop 22600).take 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22600 200 1200 v4e3_chunk_22600 v4e3bl11_22800

theorem v4e3bl11_22400 : ((Fpairs6s3.drop 22400).take 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22400 200 1400 v4e3_chunk_22400 v4e3bl11_22600

theorem v4e3bl11_22200 : ((Fpairs6s3.drop 22200).take 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22200 200 1600 v4e3_chunk_22200 v4e3bl11_22400

theorem v4e3bl11_22000 : ((Fpairs6s3.drop 22000).take 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22000 200 1800 v4e3_chunk_22000 v4e3bl11_22200

end B5Q
