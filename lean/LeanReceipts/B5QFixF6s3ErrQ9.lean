import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ10

-- B5QFixF6s3ErrQ9: the quarter-9 thread (9 chunks, a in [16200, 18000)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q9_chain_17800 : ((Fpairs6s3.drop 17800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17800 200 v4e3_chunk_17800 v4e3q10_chain_18000

theorem v4e3q9_chain_17600 : ((Fpairs6s3.drop 17600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17600 200 v4e3_chunk_17600 v4e3q9_chain_17800

theorem v4e3q9_chain_17400 : ((Fpairs6s3.drop 17400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17400 200 v4e3_chunk_17400 v4e3q9_chain_17600

theorem v4e3q9_chain_17200 : ((Fpairs6s3.drop 17200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17200 200 v4e3_chunk_17200 v4e3q9_chain_17400

theorem v4e3q9_chain_17000 : ((Fpairs6s3.drop 17000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 17000 200 v4e3_chunk_17000 v4e3q9_chain_17200

theorem v4e3q9_chain_16800 : ((Fpairs6s3.drop 16800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16800 200 v4e3_chunk_16800 v4e3q9_chain_17000

theorem v4e3q9_chain_16600 : ((Fpairs6s3.drop 16600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16600 200 v4e3_chunk_16600 v4e3q9_chain_16800

theorem v4e3q9_chain_16400 : ((Fpairs6s3.drop 16400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16400 200 v4e3_chunk_16400 v4e3q9_chain_16600

theorem v4e3q9_chain_16200 : ((Fpairs6s3.drop 16200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16200 200 v4e3_chunk_16200 v4e3q9_chain_16400

end B5Q
