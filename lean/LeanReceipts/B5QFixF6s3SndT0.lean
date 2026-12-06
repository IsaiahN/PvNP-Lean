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

-- B5QFixF6s3SndT0: the SELF-CONTAINED take-form thread over [a in [0, 2000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t0_base : ((Fpairs6s3.drop 2000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t0_1800 : ((Fpairs6s3.drop 1800).take (2000 - 1800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 1800 200 (2000 - 1800 - 200) v4s3_chunk_1800 v4s3t0_base

theorem v4s3t0_1600 : ((Fpairs6s3.drop 1600).take (2000 - 1600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 1600 200 (2000 - 1600 - 200) v4s3_chunk_1600 v4s3t0_1800

theorem v4s3t0_1400 : ((Fpairs6s3.drop 1400).take (2000 - 1400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 1400 200 (2000 - 1400 - 200) v4s3_chunk_1400 v4s3t0_1600

theorem v4s3t0_1200 : ((Fpairs6s3.drop 1200).take (2000 - 1200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 1200 200 (2000 - 1200 - 200) v4s3_chunk_1200 v4s3t0_1400

theorem v4s3t0_1000 : ((Fpairs6s3.drop 1000).take (2000 - 1000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 1000 200 (2000 - 1000 - 200) v4s3_chunk_1000 v4s3t0_1200

theorem v4s3t0_800 : ((Fpairs6s3.drop 800).take (2000 - 800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 800 200 (2000 - 800 - 200) v4s3_chunk_800 v4s3t0_1000

theorem v4s3t0_600 : ((Fpairs6s3.drop 600).take (2000 - 600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 600 200 (2000 - 600 - 200) v4s3_chunk_600 v4s3t0_800

theorem v4s3t0_400 : ((Fpairs6s3.drop 400).take (2000 - 400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 400 200 (2000 - 400 - 200) v4s3_chunk_400 v4s3t0_600

theorem v4s3t0_200 : ((Fpairs6s3.drop 200).take (2000 - 200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 200 200 (2000 - 200 - 200) v4s3_chunk_200 v4s3t0_400

theorem v4s3t0_0 : ((Fpairs6s3.drop 0).take (2000 - 0)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 0 200 (2000 - 0 - 200) v4s3_chunk_0 v4s3t0_200

end B5Q
