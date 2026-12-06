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

-- B5QFixF6s3SndT10: the SELF-CONTAINED take-form thread over [a in [20000, 22000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t10_base : ((Fpairs6s3.drop 22000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t10_21800 : ((Fpairs6s3.drop 21800).take (22000 - 21800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 21800 200 (22000 - 21800 - 200) v4s3_chunk_21800 v4s3t10_base

theorem v4s3t10_21600 : ((Fpairs6s3.drop 21600).take (22000 - 21600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 21600 200 (22000 - 21600 - 200) v4s3_chunk_21600 v4s3t10_21800

theorem v4s3t10_21400 : ((Fpairs6s3.drop 21400).take (22000 - 21400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 21400 200 (22000 - 21400 - 200) v4s3_chunk_21400 v4s3t10_21600

theorem v4s3t10_21200 : ((Fpairs6s3.drop 21200).take (22000 - 21200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 21200 200 (22000 - 21200 - 200) v4s3_chunk_21200 v4s3t10_21400

theorem v4s3t10_21000 : ((Fpairs6s3.drop 21000).take (22000 - 21000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 21000 200 (22000 - 21000 - 200) v4s3_chunk_21000 v4s3t10_21200

theorem v4s3t10_20800 : ((Fpairs6s3.drop 20800).take (22000 - 20800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 20800 200 (22000 - 20800 - 200) v4s3_chunk_20800 v4s3t10_21000

theorem v4s3t10_20600 : ((Fpairs6s3.drop 20600).take (22000 - 20600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 20600 200 (22000 - 20600 - 200) v4s3_chunk_20600 v4s3t10_20800

theorem v4s3t10_20400 : ((Fpairs6s3.drop 20400).take (22000 - 20400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 20400 200 (22000 - 20400 - 200) v4s3_chunk_20400 v4s3t10_20600

theorem v4s3t10_20200 : ((Fpairs6s3.drop 20200).take (22000 - 20200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 20200 200 (22000 - 20200 - 200) v4s3_chunk_20200 v4s3t10_20400

theorem v4s3t10_20000 : ((Fpairs6s3.drop 20000).take (22000 - 20000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 20000 200 (22000 - 20000 - 200) v4s3_chunk_20000 v4s3t10_20200

end B5Q
