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

-- B5QFixF6s3SndT11: the SELF-CONTAINED take-form thread over [a in [22000, 24000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t11_base : ((Fpairs6s3.drop 24000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t11_23800 : ((Fpairs6s3.drop 23800).take (24000 - 23800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23800 200 (24000 - 23800 - 200) v4s3_chunk_23800 v4s3t11_base

theorem v4s3t11_23600 : ((Fpairs6s3.drop 23600).take (24000 - 23600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23600 200 (24000 - 23600 - 200) v4s3_chunk_23600 v4s3t11_23800

theorem v4s3t11_23400 : ((Fpairs6s3.drop 23400).take (24000 - 23400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23400 200 (24000 - 23400 - 200) v4s3_chunk_23400 v4s3t11_23600

theorem v4s3t11_23200 : ((Fpairs6s3.drop 23200).take (24000 - 23200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23200 200 (24000 - 23200 - 200) v4s3_chunk_23200 v4s3t11_23400

theorem v4s3t11_23000 : ((Fpairs6s3.drop 23000).take (24000 - 23000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 23000 200 (24000 - 23000 - 200) v4s3_chunk_23000 v4s3t11_23200

theorem v4s3t11_22800 : ((Fpairs6s3.drop 22800).take (24000 - 22800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 22800 200 (24000 - 22800 - 200) v4s3_chunk_22800 v4s3t11_23000

theorem v4s3t11_22600 : ((Fpairs6s3.drop 22600).take (24000 - 22600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 22600 200 (24000 - 22600 - 200) v4s3_chunk_22600 v4s3t11_22800

theorem v4s3t11_22400 : ((Fpairs6s3.drop 22400).take (24000 - 22400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 22400 200 (24000 - 22400 - 200) v4s3_chunk_22400 v4s3t11_22600

theorem v4s3t11_22200 : ((Fpairs6s3.drop 22200).take (24000 - 22200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 22200 200 (24000 - 22200 - 200) v4s3_chunk_22200 v4s3t11_22400

theorem v4s3t11_22000 : ((Fpairs6s3.drop 22000).take (24000 - 22000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 22000 200 (24000 - 22000 - 200) v4s3_chunk_22000 v4s3t11_22200

end B5Q
