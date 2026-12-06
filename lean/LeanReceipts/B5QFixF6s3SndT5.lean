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

-- B5QFixF6s3SndT5: the SELF-CONTAINED take-form thread over [a in [10000, 12000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t5_base : ((Fpairs6s3.drop 12000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t5_11800 : ((Fpairs6s3.drop 11800).take (12000 - 11800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 11800 200 (12000 - 11800 - 200) v4s3_chunk_11800 v4s3t5_base

theorem v4s3t5_11600 : ((Fpairs6s3.drop 11600).take (12000 - 11600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 11600 200 (12000 - 11600 - 200) v4s3_chunk_11600 v4s3t5_11800

theorem v4s3t5_11400 : ((Fpairs6s3.drop 11400).take (12000 - 11400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 11400 200 (12000 - 11400 - 200) v4s3_chunk_11400 v4s3t5_11600

theorem v4s3t5_11200 : ((Fpairs6s3.drop 11200).take (12000 - 11200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 11200 200 (12000 - 11200 - 200) v4s3_chunk_11200 v4s3t5_11400

theorem v4s3t5_11000 : ((Fpairs6s3.drop 11000).take (12000 - 11000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 11000 200 (12000 - 11000 - 200) v4s3_chunk_11000 v4s3t5_11200

theorem v4s3t5_10800 : ((Fpairs6s3.drop 10800).take (12000 - 10800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 10800 200 (12000 - 10800 - 200) v4s3_chunk_10800 v4s3t5_11000

theorem v4s3t5_10600 : ((Fpairs6s3.drop 10600).take (12000 - 10600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 10600 200 (12000 - 10600 - 200) v4s3_chunk_10600 v4s3t5_10800

theorem v4s3t5_10400 : ((Fpairs6s3.drop 10400).take (12000 - 10400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 10400 200 (12000 - 10400 - 200) v4s3_chunk_10400 v4s3t5_10600

theorem v4s3t5_10200 : ((Fpairs6s3.drop 10200).take (12000 - 10200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 10200 200 (12000 - 10200 - 200) v4s3_chunk_10200 v4s3t5_10400

theorem v4s3t5_10000 : ((Fpairs6s3.drop 10000).take (12000 - 10000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 10000 200 (12000 - 10000 - 200) v4s3_chunk_10000 v4s3t5_10200

end B5Q
