import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5

-- B5QFixF6s3ErrQ23: the quarter-23 thread (9 chunks, a in [41400, 43200)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q23_chain_43000 : ((Fpairs6s3.drop 43000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by decide

theorem v4e3q23_chain_42800 : ((Fpairs6s3.drop 42800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42800 200 v4e3_chunk_42800 v4e3q23_chain_43000

theorem v4e3q23_chain_42600 : ((Fpairs6s3.drop 42600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42600 200 v4e3_chunk_42600 v4e3q23_chain_42800

theorem v4e3q23_chain_42400 : ((Fpairs6s3.drop 42400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42400 200 v4e3_chunk_42400 v4e3q23_chain_42600

theorem v4e3q23_chain_42200 : ((Fpairs6s3.drop 42200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42200 200 v4e3_chunk_42200 v4e3q23_chain_42400

theorem v4e3q23_chain_42000 : ((Fpairs6s3.drop 42000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 42000 200 v4e3_chunk_42000 v4e3q23_chain_42200

theorem v4e3q23_chain_41800 : ((Fpairs6s3.drop 41800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 41800 200 v4e3_chunk_41800 v4e3q23_chain_42000

theorem v4e3q23_chain_41600 : ((Fpairs6s3.drop 41600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 41600 200 v4e3_chunk_41600 v4e3q23_chain_41800

theorem v4e3q23_chain_41400 : ((Fpairs6s3.drop 41400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 41400 200 v4e3_chunk_41400 v4e3q23_chain_41600

end B5Q
