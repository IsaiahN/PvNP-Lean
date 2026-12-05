import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QInsts
import LeanReceipts.B5QFixF6s3ErrC5

namespace B5Q
open B5F B5J B5L Step
set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

-- THE DECOMPOSITION EXPERIMENT: the tail decide alone (a = 46600).
theorem exp_tail : ((Fpairs6s3.drop 46600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  decide

end B5Q
