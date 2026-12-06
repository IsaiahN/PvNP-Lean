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

-- B5QFixF6s3SndT8: the SELF-CONTAINED take-form thread over [a in [16000, 18000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t8_base : ((Fpairs6s3.drop 18000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t8_17800 : ((Fpairs6s3.drop 17800).take (18000 - 17800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 17800 200 (18000 - 17800 - 200) v4s3_chunk_17800 v4s3t8_base

theorem v4s3t8_17600 : ((Fpairs6s3.drop 17600).take (18000 - 17600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 17600 200 (18000 - 17600 - 200) v4s3_chunk_17600 v4s3t8_17800

theorem v4s3t8_17400 : ((Fpairs6s3.drop 17400).take (18000 - 17400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 17400 200 (18000 - 17400 - 200) v4s3_chunk_17400 v4s3t8_17600

theorem v4s3t8_17200 : ((Fpairs6s3.drop 17200).take (18000 - 17200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 17200 200 (18000 - 17200 - 200) v4s3_chunk_17200 v4s3t8_17400

theorem v4s3t8_17000 : ((Fpairs6s3.drop 17000).take (18000 - 17000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 17000 200 (18000 - 17000 - 200) v4s3_chunk_17000 v4s3t8_17200

theorem v4s3t8_16800 : ((Fpairs6s3.drop 16800).take (18000 - 16800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 16800 200 (18000 - 16800 - 200) v4s3_chunk_16800 v4s3t8_17000

theorem v4s3t8_16600 : ((Fpairs6s3.drop 16600).take (18000 - 16600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 16600 200 (18000 - 16600 - 200) v4s3_chunk_16600 v4s3t8_16800

theorem v4s3t8_16400 : ((Fpairs6s3.drop 16400).take (18000 - 16400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 16400 200 (18000 - 16400 - 200) v4s3_chunk_16400 v4s3t8_16600

theorem v4s3t8_16200 : ((Fpairs6s3.drop 16200).take (18000 - 16200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 16200 200 (18000 - 16200 - 200) v4s3_chunk_16200 v4s3t8_16400

theorem v4s3t8_16000 : ((Fpairs6s3.drop 16000).take (18000 - 16000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 16000 200 (18000 - 16000 - 200) v4s3_chunk_16000 v4s3t8_16200

end B5Q
