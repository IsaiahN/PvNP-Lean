import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ13

-- B5QFixF6s3ErrQ12: the quarter-12 thread (9 chunks, a in [21600, 23400)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q12_chain_23200 : ((Fpairs6s3.drop 23200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23200 200 v4e3_chunk_23200 v4e3q13_chain_23400

theorem v4e3q12_chain_23000 : ((Fpairs6s3.drop 23000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23000 200 v4e3_chunk_23000 v4e3q12_chain_23200

theorem v4e3q12_chain_22800 : ((Fpairs6s3.drop 22800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22800 200 v4e3_chunk_22800 v4e3q12_chain_23000

theorem v4e3q12_chain_22600 : ((Fpairs6s3.drop 22600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22600 200 v4e3_chunk_22600 v4e3q12_chain_22800

theorem v4e3q12_chain_22400 : ((Fpairs6s3.drop 22400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22400 200 v4e3_chunk_22400 v4e3q12_chain_22600

theorem v4e3q12_chain_22200 : ((Fpairs6s3.drop 22200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22200 200 v4e3_chunk_22200 v4e3q12_chain_22400

theorem v4e3q12_chain_22000 : ((Fpairs6s3.drop 22000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 22000 200 v4e3_chunk_22000 v4e3q12_chain_22200

theorem v4e3q12_chain_21800 : ((Fpairs6s3.drop 21800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 21800 200 v4e3_chunk_21800 v4e3q12_chain_22000

theorem v4e3q12_chain_21600 : ((Fpairs6s3.drop 21600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 21600 200 v4e3_chunk_21600 v4e3q12_chain_21800

end B5Q
