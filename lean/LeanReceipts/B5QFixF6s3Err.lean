import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ1

-- B5QFixF6s3Err: the quarter-0 thread (9 chunks, a in [0, 1800)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q0_chain_1600 : ((Fpairs6s3.drop 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 1600 200 v4e3_chunk_1600 v4e3q1_chain_1800

theorem v4e3q0_chain_1400 : ((Fpairs6s3.drop 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 1400 200 v4e3_chunk_1400 v4e3q0_chain_1600

theorem v4e3q0_chain_1200 : ((Fpairs6s3.drop 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 1200 200 v4e3_chunk_1200 v4e3q0_chain_1400

theorem v4e3q0_chain_1000 : ((Fpairs6s3.drop 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 1000 200 v4e3_chunk_1000 v4e3q0_chain_1200

theorem v4e3q0_chain_800 : ((Fpairs6s3.drop 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 800 200 v4e3_chunk_800 v4e3q0_chain_1000

theorem v4e3q0_chain_600 : ((Fpairs6s3.drop 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 600 200 v4e3_chunk_600 v4e3q0_chain_800

theorem v4e3q0_chain_400 : ((Fpairs6s3.drop 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 400 200 v4e3_chunk_400 v4e3q0_chain_600

theorem v4e3q0_chain_200 : ((Fpairs6s3.drop 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 200 200 v4e3_chunk_200 v4e3q0_chain_400

theorem v4e3q0_chain_0 : ((Fpairs6s3.drop 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 0 200 v4e3_chunk_0 v4e3q0_chain_200

theorem F6s3_err_true : F6s3_err = true := v4e3q0_chain_0

end B5Q
