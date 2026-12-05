import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ15

-- B5QFixF6s3ErrQ14: the quarter-14 thread (9 chunks, a in [25200, 27000)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q14_chain_26800 : ((Fpairs6s3.drop 26800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26800 200 v4e3_chunk_26800 v4e3q15_chain_27000

theorem v4e3q14_chain_26600 : ((Fpairs6s3.drop 26600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26600 200 v4e3_chunk_26600 v4e3q14_chain_26800

theorem v4e3q14_chain_26400 : ((Fpairs6s3.drop 26400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26400 200 v4e3_chunk_26400 v4e3q14_chain_26600

theorem v4e3q14_chain_26200 : ((Fpairs6s3.drop 26200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26200 200 v4e3_chunk_26200 v4e3q14_chain_26400

theorem v4e3q14_chain_26000 : ((Fpairs6s3.drop 26000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 26000 200 v4e3_chunk_26000 v4e3q14_chain_26200

theorem v4e3q14_chain_25800 : ((Fpairs6s3.drop 25800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 25800 200 v4e3_chunk_25800 v4e3q14_chain_26000

theorem v4e3q14_chain_25600 : ((Fpairs6s3.drop 25600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 25600 200 v4e3_chunk_25600 v4e3q14_chain_25800

theorem v4e3q14_chain_25400 : ((Fpairs6s3.drop 25400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 25400 200 v4e3_chunk_25400 v4e3q14_chain_25600

theorem v4e3q14_chain_25200 : ((Fpairs6s3.drop 25200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 25200 200 v4e3_chunk_25200 v4e3q14_chain_25400

end B5Q
