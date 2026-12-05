import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ19

-- B5QFixF6s3ErrQ18: the quarter-18 thread (9 chunks, a in [32400, 34200)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q18_chain_34000 : ((Fpairs6s3.drop 34000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 34000 200 v4e3_chunk_34000 v4e3q19_chain_34200

theorem v4e3q18_chain_33800 : ((Fpairs6s3.drop 33800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 33800 200 v4e3_chunk_33800 v4e3q18_chain_34000

theorem v4e3q18_chain_33600 : ((Fpairs6s3.drop 33600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 33600 200 v4e3_chunk_33600 v4e3q18_chain_33800

theorem v4e3q18_chain_33400 : ((Fpairs6s3.drop 33400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 33400 200 v4e3_chunk_33400 v4e3q18_chain_33600

theorem v4e3q18_chain_33200 : ((Fpairs6s3.drop 33200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 33200 200 v4e3_chunk_33200 v4e3q18_chain_33400

theorem v4e3q18_chain_33000 : ((Fpairs6s3.drop 33000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 33000 200 v4e3_chunk_33000 v4e3q18_chain_33200

theorem v4e3q18_chain_32800 : ((Fpairs6s3.drop 32800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 32800 200 v4e3_chunk_32800 v4e3q18_chain_33000

theorem v4e3q18_chain_32600 : ((Fpairs6s3.drop 32600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 32600 200 v4e3_chunk_32600 v4e3q18_chain_32800

theorem v4e3q18_chain_32400 : ((Fpairs6s3.drop 32400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 32400 200 v4e3_chunk_32400 v4e3q18_chain_32600

end B5Q
