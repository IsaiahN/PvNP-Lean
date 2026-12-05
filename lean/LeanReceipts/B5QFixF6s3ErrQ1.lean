import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ2

-- B5QFixF6s3ErrQ1: the quarter-1 thread (9 chunks, a in [1800, 3600)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q1_chain_3400 : ((Fpairs6s3.drop 3400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 3400 200 v4e3_chunk_3400 v4e3q2_chain_3600

theorem v4e3q1_chain_3200 : ((Fpairs6s3.drop 3200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 3200 200 v4e3_chunk_3200 v4e3q1_chain_3400

theorem v4e3q1_chain_3000 : ((Fpairs6s3.drop 3000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 3000 200 v4e3_chunk_3000 v4e3q1_chain_3200

theorem v4e3q1_chain_2800 : ((Fpairs6s3.drop 2800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2800 200 v4e3_chunk_2800 v4e3q1_chain_3000

theorem v4e3q1_chain_2600 : ((Fpairs6s3.drop 2600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2600 200 v4e3_chunk_2600 v4e3q1_chain_2800

theorem v4e3q1_chain_2400 : ((Fpairs6s3.drop 2400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2400 200 v4e3_chunk_2400 v4e3q1_chain_2600

theorem v4e3q1_chain_2200 : ((Fpairs6s3.drop 2200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2200 200 v4e3_chunk_2200 v4e3q1_chain_2400

theorem v4e3q1_chain_2000 : ((Fpairs6s3.drop 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 2000 200 v4e3_chunk_2000 v4e3q1_chain_2200

theorem v4e3q1_chain_1800 : ((Fpairs6s3.drop 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 1800 200 v4e3_chunk_1800 v4e3q1_chain_2000

end B5Q
