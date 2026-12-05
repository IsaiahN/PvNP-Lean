import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ16

-- B5QFixF6s3ErrQ15: the quarter-15 thread (9 chunks, a in [27000, 28800)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q15_chain_28600 : ((Fpairs6s3.drop 28600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28600 200 v4e3_chunk_28600 v4e3q16_chain_28800

theorem v4e3q15_chain_28400 : ((Fpairs6s3.drop 28400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28400 200 v4e3_chunk_28400 v4e3q15_chain_28600

theorem v4e3q15_chain_28200 : ((Fpairs6s3.drop 28200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28200 200 v4e3_chunk_28200 v4e3q15_chain_28400

theorem v4e3q15_chain_28000 : ((Fpairs6s3.drop 28000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 28000 200 v4e3_chunk_28000 v4e3q15_chain_28200

theorem v4e3q15_chain_27800 : ((Fpairs6s3.drop 27800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27800 200 v4e3_chunk_27800 v4e3q15_chain_28000

theorem v4e3q15_chain_27600 : ((Fpairs6s3.drop 27600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27600 200 v4e3_chunk_27600 v4e3q15_chain_27800

theorem v4e3q15_chain_27400 : ((Fpairs6s3.drop 27400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27400 200 v4e3_chunk_27400 v4e3q15_chain_27600

theorem v4e3q15_chain_27200 : ((Fpairs6s3.drop 27200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27200 200 v4e3_chunk_27200 v4e3q15_chain_27400

theorem v4e3q15_chain_27000 : ((Fpairs6s3.drop 27000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 27000 200 v4e3_chunk_27000 v4e3q15_chain_27200

end B5Q
