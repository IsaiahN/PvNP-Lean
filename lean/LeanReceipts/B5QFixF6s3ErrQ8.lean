import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ9

-- B5QFixF6s3ErrQ8: the quarter-8 thread (9 chunks, a in [14400, 16200)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q8_chain_16000 : ((Fpairs6s3.drop 16000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 16000 200 v4e3_chunk_16000 v4e3q9_chain_16200

theorem v4e3q8_chain_15800 : ((Fpairs6s3.drop 15800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 15800 200 v4e3_chunk_15800 v4e3q8_chain_16000

theorem v4e3q8_chain_15600 : ((Fpairs6s3.drop 15600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 15600 200 v4e3_chunk_15600 v4e3q8_chain_15800

theorem v4e3q8_chain_15400 : ((Fpairs6s3.drop 15400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 15400 200 v4e3_chunk_15400 v4e3q8_chain_15600

theorem v4e3q8_chain_15200 : ((Fpairs6s3.drop 15200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 15200 200 v4e3_chunk_15200 v4e3q8_chain_15400

theorem v4e3q8_chain_15000 : ((Fpairs6s3.drop 15000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 15000 200 v4e3_chunk_15000 v4e3q8_chain_15200

theorem v4e3q8_chain_14800 : ((Fpairs6s3.drop 14800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 14800 200 v4e3_chunk_14800 v4e3q8_chain_15000

theorem v4e3q8_chain_14600 : ((Fpairs6s3.drop 14600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 14600 200 v4e3_chunk_14600 v4e3q8_chain_14800

theorem v4e3q8_chain_14400 : ((Fpairs6s3.drop 14400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 14400 200 v4e3_chunk_14400 v4e3q8_chain_14600

end B5Q
