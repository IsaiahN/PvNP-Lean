import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ12

-- B5QFixF6s3ErrQ11: the quarter-11 thread (9 chunks, a in [19800, 21600)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q11_chain_21400 : ((Fpairs6s3.drop 21400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 21400 200 v4e3_chunk_21400 v4e3q12_chain_21600

theorem v4e3q11_chain_21200 : ((Fpairs6s3.drop 21200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 21200 200 v4e3_chunk_21200 v4e3q11_chain_21400

theorem v4e3q11_chain_21000 : ((Fpairs6s3.drop 21000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 21000 200 v4e3_chunk_21000 v4e3q11_chain_21200

theorem v4e3q11_chain_20800 : ((Fpairs6s3.drop 20800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20800 200 v4e3_chunk_20800 v4e3q11_chain_21000

theorem v4e3q11_chain_20600 : ((Fpairs6s3.drop 20600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20600 200 v4e3_chunk_20600 v4e3q11_chain_20800

theorem v4e3q11_chain_20400 : ((Fpairs6s3.drop 20400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20400 200 v4e3_chunk_20400 v4e3q11_chain_20600

theorem v4e3q11_chain_20200 : ((Fpairs6s3.drop 20200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20200 200 v4e3_chunk_20200 v4e3q11_chain_20400

theorem v4e3q11_chain_20000 : ((Fpairs6s3.drop 20000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 20000 200 v4e3_chunk_20000 v4e3q11_chain_20200

theorem v4e3q11_chain_19800 : ((Fpairs6s3.drop 19800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 19800 200 v4e3_chunk_19800 v4e3q11_chain_20000

end B5Q
