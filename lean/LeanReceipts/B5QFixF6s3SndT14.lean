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

-- B5QFixF6s3SndT14: the SELF-CONTAINED take-form thread over [a in [28000, 30000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t14_base : ((Fpairs6s3.drop 30000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t14_29800 : ((Fpairs6s3.drop 29800).take (30000 - 29800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29800 200 (30000 - 29800 - 200) v4s3_chunk_29800 v4s3t14_base

theorem v4s3t14_29600 : ((Fpairs6s3.drop 29600).take (30000 - 29600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29600 200 (30000 - 29600 - 200) v4s3_chunk_29600 v4s3t14_29800

theorem v4s3t14_29400 : ((Fpairs6s3.drop 29400).take (30000 - 29400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29400 200 (30000 - 29400 - 200) v4s3_chunk_29400 v4s3t14_29600

theorem v4s3t14_29200 : ((Fpairs6s3.drop 29200).take (30000 - 29200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29200 200 (30000 - 29200 - 200) v4s3_chunk_29200 v4s3t14_29400

theorem v4s3t14_29000 : ((Fpairs6s3.drop 29000).take (30000 - 29000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 29000 200 (30000 - 29000 - 200) v4s3_chunk_29000 v4s3t14_29200

theorem v4s3t14_28800 : ((Fpairs6s3.drop 28800).take (30000 - 28800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28800 200 (30000 - 28800 - 200) v4s3_chunk_28800 v4s3t14_29000

theorem v4s3t14_28600 : ((Fpairs6s3.drop 28600).take (30000 - 28600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28600 200 (30000 - 28600 - 200) v4s3_chunk_28600 v4s3t14_28800

theorem v4s3t14_28400 : ((Fpairs6s3.drop 28400).take (30000 - 28400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28400 200 (30000 - 28400 - 200) v4s3_chunk_28400 v4s3t14_28600

theorem v4s3t14_28200 : ((Fpairs6s3.drop 28200).take (30000 - 28200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28200 200 (30000 - 28200 - 200) v4s3_chunk_28200 v4s3t14_28400

theorem v4s3t14_28000 : ((Fpairs6s3.drop 28000).take (30000 - 28000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 28000 200 (30000 - 28000 - 200) v4s3_chunk_28000 v4s3t14_28200

end B5Q
