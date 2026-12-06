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

-- B5QFixF6s3SndT19: the SELF-CONTAINED take-form thread over [a in [38000, 40000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t19_base : ((Fpairs6s3.drop 40000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t19_39800 : ((Fpairs6s3.drop 39800).take (40000 - 39800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39800 200 (40000 - 39800 - 200) v4s3_chunk_39800 v4s3t19_base

theorem v4s3t19_39600 : ((Fpairs6s3.drop 39600).take (40000 - 39600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39600 200 (40000 - 39600 - 200) v4s3_chunk_39600 v4s3t19_39800

theorem v4s3t19_39400 : ((Fpairs6s3.drop 39400).take (40000 - 39400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39400 200 (40000 - 39400 - 200) v4s3_chunk_39400 v4s3t19_39600

theorem v4s3t19_39200 : ((Fpairs6s3.drop 39200).take (40000 - 39200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39200 200 (40000 - 39200 - 200) v4s3_chunk_39200 v4s3t19_39400

theorem v4s3t19_39000 : ((Fpairs6s3.drop 39000).take (40000 - 39000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 39000 200 (40000 - 39000 - 200) v4s3_chunk_39000 v4s3t19_39200

theorem v4s3t19_38800 : ((Fpairs6s3.drop 38800).take (40000 - 38800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38800 200 (40000 - 38800 - 200) v4s3_chunk_38800 v4s3t19_39000

theorem v4s3t19_38600 : ((Fpairs6s3.drop 38600).take (40000 - 38600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38600 200 (40000 - 38600 - 200) v4s3_chunk_38600 v4s3t19_38800

theorem v4s3t19_38400 : ((Fpairs6s3.drop 38400).take (40000 - 38400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38400 200 (40000 - 38400 - 200) v4s3_chunk_38400 v4s3t19_38600

theorem v4s3t19_38200 : ((Fpairs6s3.drop 38200).take (40000 - 38200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38200 200 (40000 - 38200 - 200) v4s3_chunk_38200 v4s3t19_38400

theorem v4s3t19_38000 : ((Fpairs6s3.drop 38000).take (40000 - 38000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 38000 200 (40000 - 38000 - 200) v4s3_chunk_38000 v4s3t19_38200

end B5Q
