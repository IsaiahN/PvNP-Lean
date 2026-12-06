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

-- B5QFixF6s3ErrBL19: the take-form thread with LITERAL counts (no subtractions).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3bl19_base : ((Fpairs6s3.drop 40000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3bl19_39800 : ((Fpairs6s3.drop 39800).take 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39800 200 0 v4e3_chunk_39800 v4e3bl19_base

theorem v4e3bl19_39600 : ((Fpairs6s3.drop 39600).take 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39600 200 200 v4e3_chunk_39600 v4e3bl19_39800

theorem v4e3bl19_39400 : ((Fpairs6s3.drop 39400).take 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39400 200 400 v4e3_chunk_39400 v4e3bl19_39600

theorem v4e3bl19_39200 : ((Fpairs6s3.drop 39200).take 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39200 200 600 v4e3_chunk_39200 v4e3bl19_39400

theorem v4e3bl19_39000 : ((Fpairs6s3.drop 39000).take 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39000 200 800 v4e3_chunk_39000 v4e3bl19_39200

theorem v4e3bl19_38800 : ((Fpairs6s3.drop 38800).take 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38800 200 1000 v4e3_chunk_38800 v4e3bl19_39000

theorem v4e3bl19_38600 : ((Fpairs6s3.drop 38600).take 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38600 200 1200 v4e3_chunk_38600 v4e3bl19_38800

theorem v4e3bl19_38400 : ((Fpairs6s3.drop 38400).take 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38400 200 1400 v4e3_chunk_38400 v4e3bl19_38600

theorem v4e3bl19_38200 : ((Fpairs6s3.drop 38200).take 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38200 200 1600 v4e3_chunk_38200 v4e3bl19_38400

theorem v4e3bl19_38000 : ((Fpairs6s3.drop 38000).take 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38000 200 1800 v4e3_chunk_38000 v4e3bl19_38200

end B5Q
