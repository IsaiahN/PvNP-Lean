import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ22

-- B5QFixF6s3ErrQ21: the quarter-21 thread (9 chunks, a in [37800, 39600)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q21_chain_39400 : ((Fpairs6s3.drop 39400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39400 200 v4e3_chunk_39400 v4e3q22_chain_39600

theorem v4e3q21_chain_39200 : ((Fpairs6s3.drop 39200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39200 200 v4e3_chunk_39200 v4e3q21_chain_39400

theorem v4e3q21_chain_39000 : ((Fpairs6s3.drop 39000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39000 200 v4e3_chunk_39000 v4e3q21_chain_39200

theorem v4e3q21_chain_38800 : ((Fpairs6s3.drop 38800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38800 200 v4e3_chunk_38800 v4e3q21_chain_39000

theorem v4e3q21_chain_38600 : ((Fpairs6s3.drop 38600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38600 200 v4e3_chunk_38600 v4e3q21_chain_38800

theorem v4e3q21_chain_38400 : ((Fpairs6s3.drop 38400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38400 200 v4e3_chunk_38400 v4e3q21_chain_38600

theorem v4e3q21_chain_38200 : ((Fpairs6s3.drop 38200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38200 200 v4e3_chunk_38200 v4e3q21_chain_38400

theorem v4e3q21_chain_38000 : ((Fpairs6s3.drop 38000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 38000 200 v4e3_chunk_38000 v4e3q21_chain_38200

theorem v4e3q21_chain_37800 : ((Fpairs6s3.drop 37800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 37800 200 v4e3_chunk_37800 v4e3q21_chain_38000

end B5Q
