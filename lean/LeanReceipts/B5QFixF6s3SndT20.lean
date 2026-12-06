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

-- B5QFixF6s3SndT20: the SELF-CONTAINED take-form thread over [a in [40000, 42000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t20_base : ((Fpairs6s3.drop 42000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t20_41800 : ((Fpairs6s3.drop 41800).take (42000 - 41800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41800 200 (42000 - 41800 - 200) v4s3_chunk_41800 v4s3t20_base

theorem v4s3t20_41600 : ((Fpairs6s3.drop 41600).take (42000 - 41600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41600 200 (42000 - 41600 - 200) v4s3_chunk_41600 v4s3t20_41800

theorem v4s3t20_41400 : ((Fpairs6s3.drop 41400).take (42000 - 41400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41400 200 (42000 - 41400 - 200) v4s3_chunk_41400 v4s3t20_41600

theorem v4s3t20_41200 : ((Fpairs6s3.drop 41200).take (42000 - 41200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41200 200 (42000 - 41200 - 200) v4s3_chunk_41200 v4s3t20_41400

theorem v4s3t20_41000 : ((Fpairs6s3.drop 41000).take (42000 - 41000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 41000 200 (42000 - 41000 - 200) v4s3_chunk_41000 v4s3t20_41200

theorem v4s3t20_40800 : ((Fpairs6s3.drop 40800).take (42000 - 40800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40800 200 (42000 - 40800 - 200) v4s3_chunk_40800 v4s3t20_41000

theorem v4s3t20_40600 : ((Fpairs6s3.drop 40600).take (42000 - 40600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40600 200 (42000 - 40600 - 200) v4s3_chunk_40600 v4s3t20_40800

theorem v4s3t20_40400 : ((Fpairs6s3.drop 40400).take (42000 - 40400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40400 200 (42000 - 40400 - 200) v4s3_chunk_40400 v4s3t20_40600

theorem v4s3t20_40200 : ((Fpairs6s3.drop 40200).take (42000 - 40200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40200 200 (42000 - 40200 - 200) v4s3_chunk_40200 v4s3t20_40400

theorem v4s3t20_40000 : ((Fpairs6s3.drop 40000).take (42000 - 40000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 40000 200 (42000 - 40000 - 200) v4s3_chunk_40000 v4s3t20_40200

end B5Q
