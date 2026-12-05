import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts

import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5
import LeanReceipts.B5QFixF6s3ErrQ23

-- B5QFixF6s3ErrQ22: the quarter-22 thread (9 chunks, a in [39600, 41400)).

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem v4e3q22_chain_41200 : ((Fpairs6s3.drop 41200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 41200 200 v4e3_chunk_41200 v4e3q23_chain_41400

theorem v4e3q22_chain_41000 : ((Fpairs6s3.drop 41000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 41000 200 v4e3_chunk_41000 v4e3q22_chain_41200

theorem v4e3q22_chain_40800 : ((Fpairs6s3.drop 40800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40800 200 v4e3_chunk_40800 v4e3q22_chain_41000

theorem v4e3q22_chain_40600 : ((Fpairs6s3.drop 40600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40600 200 v4e3_chunk_40600 v4e3q22_chain_40800

theorem v4e3q22_chain_40400 : ((Fpairs6s3.drop 40400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40400 200 v4e3_chunk_40400 v4e3q22_chain_40600

theorem v4e3q22_chain_40200 : ((Fpairs6s3.drop 40200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40200 200 v4e3_chunk_40200 v4e3q22_chain_40400

theorem v4e3q22_chain_40000 : ((Fpairs6s3.drop 40000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 40000 200 v4e3_chunk_40000 v4e3q22_chain_40200

theorem v4e3q22_chain_39800 : ((Fpairs6s3.drop 39800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39800 200 v4e3_chunk_39800 v4e3q22_chain_40000

theorem v4e3q22_chain_39600 : ((Fpairs6s3.drop 39600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 39600 200 v4e3_chunk_39600 v4e3q22_chain_39800

end B5Q
