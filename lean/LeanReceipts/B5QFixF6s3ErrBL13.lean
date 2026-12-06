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

-- B5QFixF6s3ErrBL13: the take-form thread with LITERAL counts (no subtractions).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3bl13_base : ((Fpairs6s3.drop 28000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3bl13_27800 : ((Fpairs6s3.drop 27800).take 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27800 200 0 v4e3_chunk_27800 v4e3bl13_base

theorem v4e3bl13_27600 : ((Fpairs6s3.drop 27600).take 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27600 200 200 v4e3_chunk_27600 v4e3bl13_27800

theorem v4e3bl13_27400 : ((Fpairs6s3.drop 27400).take 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27400 200 400 v4e3_chunk_27400 v4e3bl13_27600

theorem v4e3bl13_27200 : ((Fpairs6s3.drop 27200).take 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27200 200 600 v4e3_chunk_27200 v4e3bl13_27400

theorem v4e3bl13_27000 : ((Fpairs6s3.drop 27000).take 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27000 200 800 v4e3_chunk_27000 v4e3bl13_27200

theorem v4e3bl13_26800 : ((Fpairs6s3.drop 26800).take 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26800 200 1000 v4e3_chunk_26800 v4e3bl13_27000

theorem v4e3bl13_26600 : ((Fpairs6s3.drop 26600).take 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26600 200 1200 v4e3_chunk_26600 v4e3bl13_26800

theorem v4e3bl13_26400 : ((Fpairs6s3.drop 26400).take 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26400 200 1400 v4e3_chunk_26400 v4e3bl13_26600

theorem v4e3bl13_26200 : ((Fpairs6s3.drop 26200).take 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26200 200 1600 v4e3_chunk_26200 v4e3bl13_26400

theorem v4e3bl13_26000 : ((Fpairs6s3.drop 26000).take 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26000 200 1800 v4e3_chunk_26000 v4e3bl13_26200

end B5Q
