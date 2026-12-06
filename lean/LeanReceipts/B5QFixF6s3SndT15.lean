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

-- B5QFixF6s3SndT15: the SELF-CONTAINED take-form thread over [a in [30000, 32000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t15_base : ((Fpairs6s3.drop 32000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t15_31800 : ((Fpairs6s3.drop 31800).take (32000 - 31800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31800 200 (32000 - 31800 - 200) v4s3_chunk_31800 v4s3t15_base

theorem v4s3t15_31600 : ((Fpairs6s3.drop 31600).take (32000 - 31600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31600 200 (32000 - 31600 - 200) v4s3_chunk_31600 v4s3t15_31800

theorem v4s3t15_31400 : ((Fpairs6s3.drop 31400).take (32000 - 31400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31400 200 (32000 - 31400 - 200) v4s3_chunk_31400 v4s3t15_31600

theorem v4s3t15_31200 : ((Fpairs6s3.drop 31200).take (32000 - 31200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31200 200 (32000 - 31200 - 200) v4s3_chunk_31200 v4s3t15_31400

theorem v4s3t15_31000 : ((Fpairs6s3.drop 31000).take (32000 - 31000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 31000 200 (32000 - 31000 - 200) v4s3_chunk_31000 v4s3t15_31200

theorem v4s3t15_30800 : ((Fpairs6s3.drop 30800).take (32000 - 30800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30800 200 (32000 - 30800 - 200) v4s3_chunk_30800 v4s3t15_31000

theorem v4s3t15_30600 : ((Fpairs6s3.drop 30600).take (32000 - 30600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30600 200 (32000 - 30600 - 200) v4s3_chunk_30600 v4s3t15_30800

theorem v4s3t15_30400 : ((Fpairs6s3.drop 30400).take (32000 - 30400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30400 200 (32000 - 30400 - 200) v4s3_chunk_30400 v4s3t15_30600

theorem v4s3t15_30200 : ((Fpairs6s3.drop 30200).take (32000 - 30200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30200 200 (32000 - 30200 - 200) v4s3_chunk_30200 v4s3t15_30400

theorem v4s3t15_30000 : ((Fpairs6s3.drop 30000).take (32000 - 30000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 30000 200 (32000 - 30000 - 200) v4s3_chunk_30000 v4s3t15_30200

end B5Q
