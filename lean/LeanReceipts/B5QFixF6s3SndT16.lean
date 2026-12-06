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

-- B5QFixF6s3SndT16: the SELF-CONTAINED take-form thread over [a in [32000, 34000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t16_base : ((Fpairs6s3.drop 34000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t16_33800 : ((Fpairs6s3.drop 33800).take (34000 - 33800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33800 200 (34000 - 33800 - 200) v4s3_chunk_33800 v4s3t16_base

theorem v4s3t16_33600 : ((Fpairs6s3.drop 33600).take (34000 - 33600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33600 200 (34000 - 33600 - 200) v4s3_chunk_33600 v4s3t16_33800

theorem v4s3t16_33400 : ((Fpairs6s3.drop 33400).take (34000 - 33400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33400 200 (34000 - 33400 - 200) v4s3_chunk_33400 v4s3t16_33600

theorem v4s3t16_33200 : ((Fpairs6s3.drop 33200).take (34000 - 33200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33200 200 (34000 - 33200 - 200) v4s3_chunk_33200 v4s3t16_33400

theorem v4s3t16_33000 : ((Fpairs6s3.drop 33000).take (34000 - 33000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 33000 200 (34000 - 33000 - 200) v4s3_chunk_33000 v4s3t16_33200

theorem v4s3t16_32800 : ((Fpairs6s3.drop 32800).take (34000 - 32800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32800 200 (34000 - 32800 - 200) v4s3_chunk_32800 v4s3t16_33000

theorem v4s3t16_32600 : ((Fpairs6s3.drop 32600).take (34000 - 32600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32600 200 (34000 - 32600 - 200) v4s3_chunk_32600 v4s3t16_32800

theorem v4s3t16_32400 : ((Fpairs6s3.drop 32400).take (34000 - 32400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32400 200 (34000 - 32400 - 200) v4s3_chunk_32400 v4s3t16_32600

theorem v4s3t16_32200 : ((Fpairs6s3.drop 32200).take (34000 - 32200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32200 200 (34000 - 32200 - 200) v4s3_chunk_32200 v4s3t16_32400

theorem v4s3t16_32000 : ((Fpairs6s3.drop 32000).take (34000 - 32000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 32000 200 (34000 - 32000 - 200) v4s3_chunk_32000 v4s3t16_32200

end B5Q
