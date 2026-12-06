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

-- B5QFixF6s3SndT4: the SELF-CONTAINED take-form thread over [a in [8000, 10000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t4_base : ((Fpairs6s3.drop 10000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t4_9800 : ((Fpairs6s3.drop 9800).take (10000 - 9800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 9800 200 (10000 - 9800 - 200) v4s3_chunk_9800 v4s3t4_base

theorem v4s3t4_9600 : ((Fpairs6s3.drop 9600).take (10000 - 9600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 9600 200 (10000 - 9600 - 200) v4s3_chunk_9600 v4s3t4_9800

theorem v4s3t4_9400 : ((Fpairs6s3.drop 9400).take (10000 - 9400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 9400 200 (10000 - 9400 - 200) v4s3_chunk_9400 v4s3t4_9600

theorem v4s3t4_9200 : ((Fpairs6s3.drop 9200).take (10000 - 9200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 9200 200 (10000 - 9200 - 200) v4s3_chunk_9200 v4s3t4_9400

theorem v4s3t4_9000 : ((Fpairs6s3.drop 9000).take (10000 - 9000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 9000 200 (10000 - 9000 - 200) v4s3_chunk_9000 v4s3t4_9200

theorem v4s3t4_8800 : ((Fpairs6s3.drop 8800).take (10000 - 8800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 8800 200 (10000 - 8800 - 200) v4s3_chunk_8800 v4s3t4_9000

theorem v4s3t4_8600 : ((Fpairs6s3.drop 8600).take (10000 - 8600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 8600 200 (10000 - 8600 - 200) v4s3_chunk_8600 v4s3t4_8800

theorem v4s3t4_8400 : ((Fpairs6s3.drop 8400).take (10000 - 8400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 8400 200 (10000 - 8400 - 200) v4s3_chunk_8400 v4s3t4_8600

theorem v4s3t4_8200 : ((Fpairs6s3.drop 8200).take (10000 - 8200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 8200 200 (10000 - 8200 - 200) v4s3_chunk_8200 v4s3t4_8400

theorem v4s3t4_8000 : ((Fpairs6s3.drop 8000).take (10000 - 8000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 8000 200 (10000 - 8000 - 200) v4s3_chunk_8000 v4s3t4_8200

end B5Q
