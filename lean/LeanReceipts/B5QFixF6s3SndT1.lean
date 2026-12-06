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

-- B5QFixF6s3SndT1: the SELF-CONTAINED take-form thread over [a in [2000, 4000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t1_base : ((Fpairs6s3.drop 4000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t1_3800 : ((Fpairs6s3.drop 3800).take (4000 - 3800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 3800 200 (4000 - 3800 - 200) v4s3_chunk_3800 v4s3t1_base

theorem v4s3t1_3600 : ((Fpairs6s3.drop 3600).take (4000 - 3600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 3600 200 (4000 - 3600 - 200) v4s3_chunk_3600 v4s3t1_3800

theorem v4s3t1_3400 : ((Fpairs6s3.drop 3400).take (4000 - 3400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 3400 200 (4000 - 3400 - 200) v4s3_chunk_3400 v4s3t1_3600

theorem v4s3t1_3200 : ((Fpairs6s3.drop 3200).take (4000 - 3200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 3200 200 (4000 - 3200 - 200) v4s3_chunk_3200 v4s3t1_3400

theorem v4s3t1_3000 : ((Fpairs6s3.drop 3000).take (4000 - 3000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 3000 200 (4000 - 3000 - 200) v4s3_chunk_3000 v4s3t1_3200

theorem v4s3t1_2800 : ((Fpairs6s3.drop 2800).take (4000 - 2800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 2800 200 (4000 - 2800 - 200) v4s3_chunk_2800 v4s3t1_3000

theorem v4s3t1_2600 : ((Fpairs6s3.drop 2600).take (4000 - 2600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 2600 200 (4000 - 2600 - 200) v4s3_chunk_2600 v4s3t1_2800

theorem v4s3t1_2400 : ((Fpairs6s3.drop 2400).take (4000 - 2400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 2400 200 (4000 - 2400 - 200) v4s3_chunk_2400 v4s3t1_2600

theorem v4s3t1_2200 : ((Fpairs6s3.drop 2200).take (4000 - 2200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 2200 200 (4000 - 2200 - 200) v4s3_chunk_2200 v4s3t1_2400

theorem v4s3t1_2000 : ((Fpairs6s3.drop 2000).take (4000 - 2000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 2000 200 (4000 - 2000 - 200) v4s3_chunk_2000 v4s3t1_2200

end B5Q
