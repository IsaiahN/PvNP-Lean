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

-- B5QFixF6s3SndT13: the SELF-CONTAINED take-form thread over [a in [26000, 28000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4s3t13_base : ((Fpairs6s3.drop 28000).take 0).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := rfl

theorem v4s3t13_27800 : ((Fpairs6s3.drop 27800).take (28000 - 27800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27800 200 (28000 - 27800 - 200) v4s3_chunk_27800 v4s3t13_base

theorem v4s3t13_27600 : ((Fpairs6s3.drop 27600).take (28000 - 27600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27600 200 (28000 - 27600 - 200) v4s3_chunk_27600 v4s3t13_27800

theorem v4s3t13_27400 : ((Fpairs6s3.drop 27400).take (28000 - 27400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27400 200 (28000 - 27400 - 200) v4s3_chunk_27400 v4s3t13_27600

theorem v4s3t13_27200 : ((Fpairs6s3.drop 27200).take (28000 - 27200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27200 200 (28000 - 27200 - 200) v4s3_chunk_27200 v4s3t13_27400

theorem v4s3t13_27000 : ((Fpairs6s3.drop 27000).take (28000 - 27000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 27000 200 (28000 - 27000 - 200) v4s3_chunk_27000 v4s3t13_27200

theorem v4s3t13_26800 : ((Fpairs6s3.drop 26800).take (28000 - 26800)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26800 200 (28000 - 26800 - 200) v4s3_chunk_26800 v4s3t13_27000

theorem v4s3t13_26600 : ((Fpairs6s3.drop 26600).take (28000 - 26600)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26600 200 (28000 - 26600 - 200) v4s3_chunk_26600 v4s3t13_26800

theorem v4s3t13_26400 : ((Fpairs6s3.drop 26400).take (28000 - 26400)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26400 200 (28000 - 26400 - 200) v4s3_chunk_26400 v4s3t13_26600

theorem v4s3t13_26200 : ((Fpairs6s3.drop 26200).take (28000 - 26200)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26200 200 (28000 - 26200 - 200) v4s3_chunk_26200 v4s3t13_26400

theorem v4s3t13_26000 : ((Fpairs6s3.drop 26000).take (28000 - 26000)).all (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) = true := by
  exact take_thread_step (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) Fpairs6s3 26000 200 (28000 - 26000 - 200) v4s3_chunk_26000 v4s3t13_26200

end B5Q
