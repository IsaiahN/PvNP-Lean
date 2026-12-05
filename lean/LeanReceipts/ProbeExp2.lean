import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QFixF6s3ErrC0
import LeanReceipts.B5QFixF6s3ErrC1
import LeanReceipts.B5QFixF6s3ErrC2
import LeanReceipts.B5QFixF6s3ErrC3
import LeanReceipts.B5QFixF6s3ErrC4
import LeanReceipts.B5QFixF6s3ErrC5

namespace B5Q
open B5F B5J B5L Step
set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

-- THE DECOMPOSITION EXPERIMENT 2: 3 exact threads + the tail decide,
-- the full import set of the real chain files.
theorem exp2_tail : ((Fpairs6s3.drop 46600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  decide

theorem exp2_c46400 : ((Fpairs6s3.drop 46400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46400 200 v4e3_chunk_46400 exp2_tail

theorem exp2_c46200 : ((Fpairs6s3.drop 46200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46200 200 v4e3_chunk_46200 exp2_c46400

theorem exp2_c46000 : ((Fpairs6s3.drop 46000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s3 46000 200 v4e3_chunk_46000 exp2_c46200

end B5Q
