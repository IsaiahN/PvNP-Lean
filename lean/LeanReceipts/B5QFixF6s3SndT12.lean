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

-- B5QFixF6s3SndT12: the SELF-CONTAINED take-form thread over [a in [24000, 26000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t12_base : ((Fpairs6s3.drop 26000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t12_25800 : ((Fpairs6s3.drop 25800).take (26000 - 25800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25800 200 (26000 - 25800 - 200) v4s3_chunk_25800 v4s3t12_base

theorem v4s3t12_25600 : ((Fpairs6s3.drop 25600).take (26000 - 25600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25600 200 (26000 - 25600 - 200) v4s3_chunk_25600 v4s3t12_25800

theorem v4s3t12_25400 : ((Fpairs6s3.drop 25400).take (26000 - 25400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25400 200 (26000 - 25400 - 200) v4s3_chunk_25400 v4s3t12_25600

theorem v4s3t12_25200 : ((Fpairs6s3.drop 25200).take (26000 - 25200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25200 200 (26000 - 25200 - 200) v4s3_chunk_25200 v4s3t12_25400

theorem v4s3t12_25000 : ((Fpairs6s3.drop 25000).take (26000 - 25000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 25000 200 (26000 - 25000 - 200) v4s3_chunk_25000 v4s3t12_25200

theorem v4s3t12_24800 : ((Fpairs6s3.drop 24800).take (26000 - 24800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24800 200 (26000 - 24800 - 200) v4s3_chunk_24800 v4s3t12_25000

theorem v4s3t12_24600 : ((Fpairs6s3.drop 24600).take (26000 - 24600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24600 200 (26000 - 24600 - 200) v4s3_chunk_24600 v4s3t12_24800

theorem v4s3t12_24400 : ((Fpairs6s3.drop 24400).take (26000 - 24400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24400 200 (26000 - 24400 - 200) v4s3_chunk_24400 v4s3t12_24600

theorem v4s3t12_24200 : ((Fpairs6s3.drop 24200).take (26000 - 24200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24200 200 (26000 - 24200 - 200) v4s3_chunk_24200 v4s3t12_24400

theorem v4s3t12_24000 : ((Fpairs6s3.drop 24000).take (26000 - 24000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 24000 200 (26000 - 24000 - 200) v4s3_chunk_24000 v4s3t12_24200

end B5Q
