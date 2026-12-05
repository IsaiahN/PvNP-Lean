import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ5

-- B5QFixF6s3ErrQ4: the quarter-4 thread (9 chunks, a in [7200, 9000)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q4_chain_8800 : ((Fpairs6s3.drop 8800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8800 200 v4e3_chunk_8800 v4e3q5_chain_9000

theorem v4e3q4_chain_8600 : ((Fpairs6s3.drop 8600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8600 200 v4e3_chunk_8600 v4e3q4_chain_8800

theorem v4e3q4_chain_8400 : ((Fpairs6s3.drop 8400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8400 200 v4e3_chunk_8400 v4e3q4_chain_8600

theorem v4e3q4_chain_8200 : ((Fpairs6s3.drop 8200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8200 200 v4e3_chunk_8200 v4e3q4_chain_8400

theorem v4e3q4_chain_8000 : ((Fpairs6s3.drop 8000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 8000 200 v4e3_chunk_8000 v4e3q4_chain_8200

theorem v4e3q4_chain_7800 : ((Fpairs6s3.drop 7800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 7800 200 v4e3_chunk_7800 v4e3q4_chain_8000

theorem v4e3q4_chain_7600 : ((Fpairs6s3.drop 7600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 7600 200 v4e3_chunk_7600 v4e3q4_chain_7800

theorem v4e3q4_chain_7400 : ((Fpairs6s3.drop 7400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 7400 200 v4e3_chunk_7400 v4e3q4_chain_7600

theorem v4e3q4_chain_7200 : ((Fpairs6s3.drop 7200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 7200 200 v4e3_chunk_7200 v4e3q4_chain_7400

end B5Q
