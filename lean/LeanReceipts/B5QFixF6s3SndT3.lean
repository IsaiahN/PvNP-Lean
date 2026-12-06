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

-- B5QFixF6s3SndT3: the SELF-CONTAINED take-form thread over [a in [6000, 8000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t3_base : ((Fpairs6s3.drop 8000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t3_7800 : ((Fpairs6s3.drop 7800).take (8000 - 7800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 7800 200 (8000 - 7800 - 200) v4s3_chunk_7800 v4s3t3_base

theorem v4s3t3_7600 : ((Fpairs6s3.drop 7600).take (8000 - 7600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 7600 200 (8000 - 7600 - 200) v4s3_chunk_7600 v4s3t3_7800

theorem v4s3t3_7400 : ((Fpairs6s3.drop 7400).take (8000 - 7400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 7400 200 (8000 - 7400 - 200) v4s3_chunk_7400 v4s3t3_7600

theorem v4s3t3_7200 : ((Fpairs6s3.drop 7200).take (8000 - 7200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 7200 200 (8000 - 7200 - 200) v4s3_chunk_7200 v4s3t3_7400

theorem v4s3t3_7000 : ((Fpairs6s3.drop 7000).take (8000 - 7000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 7000 200 (8000 - 7000 - 200) v4s3_chunk_7000 v4s3t3_7200

theorem v4s3t3_6800 : ((Fpairs6s3.drop 6800).take (8000 - 6800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6800 200 (8000 - 6800 - 200) v4s3_chunk_6800 v4s3t3_7000

theorem v4s3t3_6600 : ((Fpairs6s3.drop 6600).take (8000 - 6600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6600 200 (8000 - 6600 - 200) v4s3_chunk_6600 v4s3t3_6800

theorem v4s3t3_6400 : ((Fpairs6s3.drop 6400).take (8000 - 6400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6400 200 (8000 - 6400 - 200) v4s3_chunk_6400 v4s3t3_6600

theorem v4s3t3_6200 : ((Fpairs6s3.drop 6200).take (8000 - 6200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6200 200 (8000 - 6200 - 200) v4s3_chunk_6200 v4s3t3_6400

theorem v4s3t3_6000 : ((Fpairs6s3.drop 6000).take (8000 - 6000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 6000 200 (8000 - 6000 - 200) v4s3_chunk_6000 v4s3t3_6200

end B5Q
