import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ3

-- B5QFixF6s3ErrQ2: the quarter-2 thread (9 chunks, a in [3600, 5400)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q2_chain_5200 : ((Fpairs6s3.drop 5200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 5200 200 v4e3_chunk_5200 v4e3q3_chain_5400

theorem v4e3q2_chain_5000 : ((Fpairs6s3.drop 5000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 5000 200 v4e3_chunk_5000 v4e3q2_chain_5200

theorem v4e3q2_chain_4800 : ((Fpairs6s3.drop 4800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4800 200 v4e3_chunk_4800 v4e3q2_chain_5000

theorem v4e3q2_chain_4600 : ((Fpairs6s3.drop 4600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4600 200 v4e3_chunk_4600 v4e3q2_chain_4800

theorem v4e3q2_chain_4400 : ((Fpairs6s3.drop 4400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4400 200 v4e3_chunk_4400 v4e3q2_chain_4600

theorem v4e3q2_chain_4200 : ((Fpairs6s3.drop 4200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4200 200 v4e3_chunk_4200 v4e3q2_chain_4400

theorem v4e3q2_chain_4000 : ((Fpairs6s3.drop 4000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 4000 200 v4e3_chunk_4000 v4e3q2_chain_4200

theorem v4e3q2_chain_3800 : ((Fpairs6s3.drop 3800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 3800 200 v4e3_chunk_3800 v4e3q2_chain_4000

theorem v4e3q2_chain_3600 : ((Fpairs6s3.drop 3600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 3600 200 v4e3_chunk_3600 v4e3q2_chain_3800

end B5Q
