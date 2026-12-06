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

-- B5QFixF6s3SndT21: the SELF-CONTAINED take-form thread over [a in [42000, 44000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t21_base : ((Fpairs6s3.drop 44000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t21_43800 : ((Fpairs6s3.drop 43800).take (44000 - 43800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43800 200 (44000 - 43800 - 200) v4s3_chunk_43800 v4s3t21_base

theorem v4s3t21_43600 : ((Fpairs6s3.drop 43600).take (44000 - 43600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43600 200 (44000 - 43600 - 200) v4s3_chunk_43600 v4s3t21_43800

theorem v4s3t21_43400 : ((Fpairs6s3.drop 43400).take (44000 - 43400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43400 200 (44000 - 43400 - 200) v4s3_chunk_43400 v4s3t21_43600

theorem v4s3t21_43200 : ((Fpairs6s3.drop 43200).take (44000 - 43200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43200 200 (44000 - 43200 - 200) v4s3_chunk_43200 v4s3t21_43400

theorem v4s3t21_43000 : ((Fpairs6s3.drop 43000).take (44000 - 43000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 43000 200 (44000 - 43000 - 200) v4s3_chunk_43000 v4s3t21_43200

theorem v4s3t21_42800 : ((Fpairs6s3.drop 42800).take (44000 - 42800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42800 200 (44000 - 42800 - 200) v4s3_chunk_42800 v4s3t21_43000

theorem v4s3t21_42600 : ((Fpairs6s3.drop 42600).take (44000 - 42600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42600 200 (44000 - 42600 - 200) v4s3_chunk_42600 v4s3t21_42800

theorem v4s3t21_42400 : ((Fpairs6s3.drop 42400).take (44000 - 42400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42400 200 (44000 - 42400 - 200) v4s3_chunk_42400 v4s3t21_42600

theorem v4s3t21_42200 : ((Fpairs6s3.drop 42200).take (44000 - 42200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42200 200 (44000 - 42200 - 200) v4s3_chunk_42200 v4s3t21_42400

theorem v4s3t21_42000 : ((Fpairs6s3.drop 42000).take (44000 - 42000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 42000 200 (44000 - 42000 - 200) v4s3_chunk_42000 v4s3t21_42200

end B5Q
