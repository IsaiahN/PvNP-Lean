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

-- B5QFixF6s3SndT2: the SELF-CONTAINED take-form thread over [a in [4000, 6000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t2_base : ((Fpairs6s3.drop 6000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t2_5800 : ((Fpairs6s3.drop 5800).take (6000 - 5800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5800 200 (6000 - 5800 - 200) v4s3_chunk_5800 v4s3t2_base

theorem v4s3t2_5600 : ((Fpairs6s3.drop 5600).take (6000 - 5600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5600 200 (6000 - 5600 - 200) v4s3_chunk_5600 v4s3t2_5800

theorem v4s3t2_5400 : ((Fpairs6s3.drop 5400).take (6000 - 5400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5400 200 (6000 - 5400 - 200) v4s3_chunk_5400 v4s3t2_5600

theorem v4s3t2_5200 : ((Fpairs6s3.drop 5200).take (6000 - 5200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5200 200 (6000 - 5200 - 200) v4s3_chunk_5200 v4s3t2_5400

theorem v4s3t2_5000 : ((Fpairs6s3.drop 5000).take (6000 - 5000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 5000 200 (6000 - 5000 - 200) v4s3_chunk_5000 v4s3t2_5200

theorem v4s3t2_4800 : ((Fpairs6s3.drop 4800).take (6000 - 4800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 4800 200 (6000 - 4800 - 200) v4s3_chunk_4800 v4s3t2_5000

theorem v4s3t2_4600 : ((Fpairs6s3.drop 4600).take (6000 - 4600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 4600 200 (6000 - 4600 - 200) v4s3_chunk_4600 v4s3t2_4800

theorem v4s3t2_4400 : ((Fpairs6s3.drop 4400).take (6000 - 4400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 4400 200 (6000 - 4400 - 200) v4s3_chunk_4400 v4s3t2_4600

theorem v4s3t2_4200 : ((Fpairs6s3.drop 4200).take (6000 - 4200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 4200 200 (6000 - 4200 - 200) v4s3_chunk_4200 v4s3t2_4400

theorem v4s3t2_4000 : ((Fpairs6s3.drop 4000).take (6000 - 4000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 4000 200 (6000 - 4000 - 200) v4s3_chunk_4000 v4s3t2_4200

end B5Q
