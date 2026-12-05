import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ6

-- B5QFixF6s3ErrQ5: the quarter-5 thread (9 chunks, a in [9000, 10800)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q5_chain_10600 : ((Fpairs6s3.drop 10600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10600 200 v4e3_chunk_10600 v4e3q6_chain_10800

theorem v4e3q5_chain_10400 : ((Fpairs6s3.drop 10400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10400 200 v4e3_chunk_10400 v4e3q5_chain_10600

theorem v4e3q5_chain_10200 : ((Fpairs6s3.drop 10200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10200 200 v4e3_chunk_10200 v4e3q5_chain_10400

theorem v4e3q5_chain_10000 : ((Fpairs6s3.drop 10000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10000 200 v4e3_chunk_10000 v4e3q5_chain_10200

theorem v4e3q5_chain_9800 : ((Fpairs6s3.drop 9800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 9800 200 v4e3_chunk_9800 v4e3q5_chain_10000

theorem v4e3q5_chain_9600 : ((Fpairs6s3.drop 9600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 9600 200 v4e3_chunk_9600 v4e3q5_chain_9800

theorem v4e3q5_chain_9400 : ((Fpairs6s3.drop 9400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 9400 200 v4e3_chunk_9400 v4e3q5_chain_9600

theorem v4e3q5_chain_9200 : ((Fpairs6s3.drop 9200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 9200 200 v4e3_chunk_9200 v4e3q5_chain_9400

theorem v4e3q5_chain_9000 : ((Fpairs6s3.drop 9000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 9000 200 v4e3_chunk_9000 v4e3q5_chain_9200

end B5Q
