import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ7

-- B5QFixF6s3ErrQ6: the quarter-6 thread (9 chunks, a in [10800, 12600)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q6_chain_12400 : ((Fpairs6s3.drop 12400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 12400 200 v4e3_chunk_12400 v4e3q7_chain_12600

theorem v4e3q6_chain_12200 : ((Fpairs6s3.drop 12200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 12200 200 v4e3_chunk_12200 v4e3q6_chain_12400

theorem v4e3q6_chain_12000 : ((Fpairs6s3.drop 12000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 12000 200 v4e3_chunk_12000 v4e3q6_chain_12200

theorem v4e3q6_chain_11800 : ((Fpairs6s3.drop 11800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 11800 200 v4e3_chunk_11800 v4e3q6_chain_12000

theorem v4e3q6_chain_11600 : ((Fpairs6s3.drop 11600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 11600 200 v4e3_chunk_11600 v4e3q6_chain_11800

theorem v4e3q6_chain_11400 : ((Fpairs6s3.drop 11400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 11400 200 v4e3_chunk_11400 v4e3q6_chain_11600

theorem v4e3q6_chain_11200 : ((Fpairs6s3.drop 11200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 11200 200 v4e3_chunk_11200 v4e3q6_chain_11400

theorem v4e3q6_chain_11000 : ((Fpairs6s3.drop 11000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 11000 200 v4e3_chunk_11000 v4e3q6_chain_11200

theorem v4e3q6_chain_10800 : ((Fpairs6s3.drop 10800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 10800 200 v4e3_chunk_10800 v4e3q6_chain_11000

end B5Q
