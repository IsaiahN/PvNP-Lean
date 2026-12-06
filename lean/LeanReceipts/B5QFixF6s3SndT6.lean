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

-- B5QFixF6s3SndT6: the SELF-CONTAINED take-form thread over [a in [12000, 14000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t6_base : ((Fpairs6s3.drop 14000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t6_13800 : ((Fpairs6s3.drop 13800).take (14000 - 13800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 13800 200 (14000 - 13800 - 200) v4s3_chunk_13800 v4s3t6_base

theorem v4s3t6_13600 : ((Fpairs6s3.drop 13600).take (14000 - 13600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 13600 200 (14000 - 13600 - 200) v4s3_chunk_13600 v4s3t6_13800

theorem v4s3t6_13400 : ((Fpairs6s3.drop 13400).take (14000 - 13400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 13400 200 (14000 - 13400 - 200) v4s3_chunk_13400 v4s3t6_13600

theorem v4s3t6_13200 : ((Fpairs6s3.drop 13200).take (14000 - 13200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 13200 200 (14000 - 13200 - 200) v4s3_chunk_13200 v4s3t6_13400

theorem v4s3t6_13000 : ((Fpairs6s3.drop 13000).take (14000 - 13000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 13000 200 (14000 - 13000 - 200) v4s3_chunk_13000 v4s3t6_13200

theorem v4s3t6_12800 : ((Fpairs6s3.drop 12800).take (14000 - 12800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 12800 200 (14000 - 12800 - 200) v4s3_chunk_12800 v4s3t6_13000

theorem v4s3t6_12600 : ((Fpairs6s3.drop 12600).take (14000 - 12600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 12600 200 (14000 - 12600 - 200) v4s3_chunk_12600 v4s3t6_12800

theorem v4s3t6_12400 : ((Fpairs6s3.drop 12400).take (14000 - 12400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 12400 200 (14000 - 12400 - 200) v4s3_chunk_12400 v4s3t6_12600

theorem v4s3t6_12200 : ((Fpairs6s3.drop 12200).take (14000 - 12200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 12200 200 (14000 - 12200 - 200) v4s3_chunk_12200 v4s3t6_12400

theorem v4s3t6_12000 : ((Fpairs6s3.drop 12000).take (14000 - 12000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 12000 200 (14000 - 12000 - 200) v4s3_chunk_12000 v4s3t6_12200

end B5Q
