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

-- B5QFixF6s3ErrBL8: the take-form thread with LITERAL counts (no subtractions).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3bl8_base : ((Fpairs6s3.drop 18000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3bl8_17800 : ((Fpairs6s3.drop 17800).take 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17800 200 0 v4e3_chunk_17800 v4e3bl8_base

theorem v4e3bl8_17600 : ((Fpairs6s3.drop 17600).take 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17600 200 200 v4e3_chunk_17600 v4e3bl8_17800

theorem v4e3bl8_17400 : ((Fpairs6s3.drop 17400).take 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17400 200 400 v4e3_chunk_17400 v4e3bl8_17600

theorem v4e3bl8_17200 : ((Fpairs6s3.drop 17200).take 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17200 200 600 v4e3_chunk_17200 v4e3bl8_17400

theorem v4e3bl8_17000 : ((Fpairs6s3.drop 17000).take 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17000 200 800 v4e3_chunk_17000 v4e3bl8_17200

theorem v4e3bl8_16800 : ((Fpairs6s3.drop 16800).take 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16800 200 1000 v4e3_chunk_16800 v4e3bl8_17000

theorem v4e3bl8_16600 : ((Fpairs6s3.drop 16600).take 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16600 200 1200 v4e3_chunk_16600 v4e3bl8_16800

theorem v4e3bl8_16400 : ((Fpairs6s3.drop 16400).take 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16400 200 1400 v4e3_chunk_16400 v4e3bl8_16600

theorem v4e3bl8_16200 : ((Fpairs6s3.drop 16200).take 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16200 200 1600 v4e3_chunk_16200 v4e3bl8_16400

theorem v4e3bl8_16000 : ((Fpairs6s3.drop 16000).take 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16000 200 1800 v4e3_chunk_16000 v4e3bl8_16200

end B5Q
