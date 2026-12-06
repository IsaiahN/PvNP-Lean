import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QTakeSplit

import LeanReceipts.B5QFixF6s3SndC0
import LeanReceipts.B5QFixF6s3SndC1
import LeanReceipts.B5QFixF6s3SndC2
import LeanReceipts.B5QFixF6s3SndC3
import LeanReceipts.B5QFixF6s3SndC4
import LeanReceipts.B5QFixF6s3SndC5

-- B5QFixF6s3SndT7: the SELF-CONTAINED take-form thread over [a in [14000, 16000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t7_base : ((Fpairs6s3.drop 16000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t7_15800 : ((Fpairs6s3.drop 15800).take (16000 - 15800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 15800 200 (16000 - 15800 - 200) v4s3_chunk_15800 v4s3t7_base

theorem v4s3t7_15600 : ((Fpairs6s3.drop 15600).take (16000 - 15600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 15600 200 (16000 - 15600 - 200) v4s3_chunk_15600 v4s3t7_15800

theorem v4s3t7_15400 : ((Fpairs6s3.drop 15400).take (16000 - 15400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 15400 200 (16000 - 15400 - 200) v4s3_chunk_15400 v4s3t7_15600

theorem v4s3t7_15200 : ((Fpairs6s3.drop 15200).take (16000 - 15200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 15200 200 (16000 - 15200 - 200) v4s3_chunk_15200 v4s3t7_15400

theorem v4s3t7_15000 : ((Fpairs6s3.drop 15000).take (16000 - 15000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 15000 200 (16000 - 15000 - 200) v4s3_chunk_15000 v4s3t7_15200

theorem v4s3t7_14800 : ((Fpairs6s3.drop 14800).take (16000 - 14800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 14800 200 (16000 - 14800 - 200) v4s3_chunk_14800 v4s3t7_15000

theorem v4s3t7_14600 : ((Fpairs6s3.drop 14600).take (16000 - 14600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 14600 200 (16000 - 14600 - 200) v4s3_chunk_14600 v4s3t7_14800

theorem v4s3t7_14400 : ((Fpairs6s3.drop 14400).take (16000 - 14400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 14400 200 (16000 - 14400 - 200) v4s3_chunk_14400 v4s3t7_14600

theorem v4s3t7_14200 : ((Fpairs6s3.drop 14200).take (16000 - 14200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 14200 200 (16000 - 14200 - 200) v4s3_chunk_14200 v4s3t7_14400

theorem v4s3t7_14000 : ((Fpairs6s3.drop 14000).take (16000 - 14000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 14000 200 (16000 - 14000 - 200) v4s3_chunk_14000 v4s3t7_14200

end B5Q
