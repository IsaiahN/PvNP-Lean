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

-- B5QFixF6s3ErrBL22: the take-form thread with LITERAL counts (no subtractions).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3bl22_base : ((Fpairs6s3.drop 46000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3bl22_45800 : ((Fpairs6s3.drop 45800).take 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 45800 200 0 v4e3_chunk_45800 v4e3bl22_base

theorem v4e3bl22_45600 : ((Fpairs6s3.drop 45600).take 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 45600 200 200 v4e3_chunk_45600 v4e3bl22_45800

theorem v4e3bl22_45400 : ((Fpairs6s3.drop 45400).take 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 45400 200 400 v4e3_chunk_45400 v4e3bl22_45600

theorem v4e3bl22_45200 : ((Fpairs6s3.drop 45200).take 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 45200 200 600 v4e3_chunk_45200 v4e3bl22_45400

theorem v4e3bl22_45000 : ((Fpairs6s3.drop 45000).take 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 45000 200 800 v4e3_chunk_45000 v4e3bl22_45200

theorem v4e3bl22_44800 : ((Fpairs6s3.drop 44800).take 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44800 200 1000 v4e3_chunk_44800 v4e3bl22_45000

theorem v4e3bl22_44600 : ((Fpairs6s3.drop 44600).take 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44600 200 1200 v4e3_chunk_44600 v4e3bl22_44800

theorem v4e3bl22_44400 : ((Fpairs6s3.drop 44400).take 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44400 200 1400 v4e3_chunk_44400 v4e3bl22_44600

theorem v4e3bl22_44200 : ((Fpairs6s3.drop 44200).take 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44200 200 1600 v4e3_chunk_44200 v4e3bl22_44400

theorem v4e3bl22_44000 : ((Fpairs6s3.drop 44000).take 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 44000 200 1800 v4e3_chunk_44000 v4e3bl22_44200

end B5Q
