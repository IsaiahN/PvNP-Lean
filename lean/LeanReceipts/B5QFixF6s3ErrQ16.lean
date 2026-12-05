import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ17

-- B5QFixF6s3ErrQ16: the quarter-16 thread (9 chunks, a in [28800, 30600)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q16_chain_30400 : ((Fpairs6s3.drop 30400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 30400 200 v4e3_chunk_30400 v4e3q17_chain_30600

theorem v4e3q16_chain_30200 : ((Fpairs6s3.drop 30200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 30200 200 v4e3_chunk_30200 v4e3q16_chain_30400

theorem v4e3q16_chain_30000 : ((Fpairs6s3.drop 30000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 30000 200 v4e3_chunk_30000 v4e3q16_chain_30200

theorem v4e3q16_chain_29800 : ((Fpairs6s3.drop 29800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 29800 200 v4e3_chunk_29800 v4e3q16_chain_30000

theorem v4e3q16_chain_29600 : ((Fpairs6s3.drop 29600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 29600 200 v4e3_chunk_29600 v4e3q16_chain_29800

theorem v4e3q16_chain_29400 : ((Fpairs6s3.drop 29400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 29400 200 v4e3_chunk_29400 v4e3q16_chain_29600

theorem v4e3q16_chain_29200 : ((Fpairs6s3.drop 29200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 29200 200 v4e3_chunk_29200 v4e3q16_chain_29400

theorem v4e3q16_chain_29000 : ((Fpairs6s3.drop 29000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 29000 200 v4e3_chunk_29000 v4e3q16_chain_29200

theorem v4e3q16_chain_28800 : ((Fpairs6s3.drop 28800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28800 200 v4e3_chunk_28800 v4e3q16_chain_29000

end B5Q
