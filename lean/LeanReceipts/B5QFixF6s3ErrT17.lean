import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QTakeSplit

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5

-- B5QFixF6s3ErrT17: the SELF-CONTAINED take-form thread over [a in [34000, 36000)),
-- no cross-segment imports (the olean-load chain is dead).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3t17_base : ((Fpairs6s3.drop 36000).take 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := rfl

theorem v4e3t17_35800 : ((Fpairs6s3.drop 35800).take (36000 - 35800)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 35800 200 (36000 - 35800 - 200) v4e3_chunk_35800 v4e3t17_base

theorem v4e3t17_35600 : ((Fpairs6s3.drop 35600).take (36000 - 35600)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 35600 200 (36000 - 35600 - 200) v4e3_chunk_35600 v4e3t17_35800

theorem v4e3t17_35400 : ((Fpairs6s3.drop 35400).take (36000 - 35400)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 35400 200 (36000 - 35400 - 200) v4e3_chunk_35400 v4e3t17_35600

theorem v4e3t17_35200 : ((Fpairs6s3.drop 35200).take (36000 - 35200)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 35200 200 (36000 - 35200 - 200) v4e3_chunk_35200 v4e3t17_35400

theorem v4e3t17_35000 : ((Fpairs6s3.drop 35000).take (36000 - 35000)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 35000 200 (36000 - 35000 - 200) v4e3_chunk_35000 v4e3t17_35200

theorem v4e3t17_34800 : ((Fpairs6s3.drop 34800).take (36000 - 34800)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34800 200 (36000 - 34800 - 200) v4e3_chunk_34800 v4e3t17_35000

theorem v4e3t17_34600 : ((Fpairs6s3.drop 34600).take (36000 - 34600)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34600 200 (36000 - 34600 - 200) v4e3_chunk_34600 v4e3t17_34800

theorem v4e3t17_34400 : ((Fpairs6s3.drop 34400).take (36000 - 34400)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34400 200 (36000 - 34400 - 200) v4e3_chunk_34400 v4e3t17_34600

theorem v4e3t17_34200 : ((Fpairs6s3.drop 34200).take (36000 - 34200)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34200 200 (36000 - 34200 - 200) v4e3_chunk_34200 v4e3t17_34400

theorem v4e3t17_34000 : ((Fpairs6s3.drop 34000).take (36000 - 34000)).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) = true := by
  exact take_thread_step (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34000 200 (36000 - 34000 - 200) v4e3_chunk_34000 v4e3t17_34200

end B5Q
