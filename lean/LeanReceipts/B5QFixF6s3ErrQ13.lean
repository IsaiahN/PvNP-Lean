import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ14

-- B5QFixF6s3ErrQ13: the quarter-13 thread (9 chunks, a in [23400, 25200)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q13_chain_25000 : ((Fpairs6s3.drop 25000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 25000 200 v4e3_chunk_25000 v4e3q14_chain_25200

theorem v4e3q13_chain_24800 : ((Fpairs6s3.drop 24800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24800 200 v4e3_chunk_24800 v4e3q13_chain_25000

theorem v4e3q13_chain_24600 : ((Fpairs6s3.drop 24600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24600 200 v4e3_chunk_24600 v4e3q13_chain_24800

theorem v4e3q13_chain_24400 : ((Fpairs6s3.drop 24400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24400 200 v4e3_chunk_24400 v4e3q13_chain_24600

theorem v4e3q13_chain_24200 : ((Fpairs6s3.drop 24200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24200 200 v4e3_chunk_24200 v4e3q13_chain_24400

theorem v4e3q13_chain_24000 : ((Fpairs6s3.drop 24000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 24000 200 v4e3_chunk_24000 v4e3q13_chain_24200

theorem v4e3q13_chain_23800 : ((Fpairs6s3.drop 23800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23800 200 v4e3_chunk_23800 v4e3q13_chain_24000

theorem v4e3q13_chain_23600 : ((Fpairs6s3.drop 23600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23600 200 v4e3_chunk_23600 v4e3q13_chain_23800

theorem v4e3q13_chain_23400 : ((Fpairs6s3.drop 23400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 23400 200 v4e3_chunk_23400 v4e3q13_chain_23600

end B5Q
