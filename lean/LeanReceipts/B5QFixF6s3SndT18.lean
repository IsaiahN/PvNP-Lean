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

-- B5QFixF6s3SndT18: the SELF-CONTAINED take-form thread over [a in [36000, 38000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t18_base : ((Fpairs6s3.drop 38000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t18_37800 : ((Fpairs6s3.drop 37800).take (38000 - 37800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37800 200 (38000 - 37800 - 200) v4s3_chunk_37800 v4s3t18_base

theorem v4s3t18_37600 : ((Fpairs6s3.drop 37600).take (38000 - 37600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37600 200 (38000 - 37600 - 200) v4s3_chunk_37600 v4s3t18_37800

theorem v4s3t18_37400 : ((Fpairs6s3.drop 37400).take (38000 - 37400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37400 200 (38000 - 37400 - 200) v4s3_chunk_37400 v4s3t18_37600

theorem v4s3t18_37200 : ((Fpairs6s3.drop 37200).take (38000 - 37200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37200 200 (38000 - 37200 - 200) v4s3_chunk_37200 v4s3t18_37400

theorem v4s3t18_37000 : ((Fpairs6s3.drop 37000).take (38000 - 37000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 37000 200 (38000 - 37000 - 200) v4s3_chunk_37000 v4s3t18_37200

theorem v4s3t18_36800 : ((Fpairs6s3.drop 36800).take (38000 - 36800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36800 200 (38000 - 36800 - 200) v4s3_chunk_36800 v4s3t18_37000

theorem v4s3t18_36600 : ((Fpairs6s3.drop 36600).take (38000 - 36600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36600 200 (38000 - 36600 - 200) v4s3_chunk_36600 v4s3t18_36800

theorem v4s3t18_36400 : ((Fpairs6s3.drop 36400).take (38000 - 36400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36400 200 (38000 - 36400 - 200) v4s3_chunk_36400 v4s3t18_36600

theorem v4s3t18_36200 : ((Fpairs6s3.drop 36200).take (38000 - 36200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36200 200 (38000 - 36200 - 200) v4s3_chunk_36200 v4s3t18_36400

theorem v4s3t18_36000 : ((Fpairs6s3.drop 36000).take (38000 - 36000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 36000 200 (38000 - 36000 - 200) v4s3_chunk_36000 v4s3t18_36200

end B5Q
