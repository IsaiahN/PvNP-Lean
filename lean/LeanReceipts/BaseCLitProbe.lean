import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- BaseCLitProbe: the tie-in's worst-case slice probe - the LATE-offset
slice equality between the constructed OR-closure and the banked literal
(the kernel-sharing tie-in's per-slice form; forces ~88.8K construction
rows + the literal's values + a 204-row comparison). Its landing bounds
every tie-in slice decide (the earlier offsets are cheaper). NO P VS NP
CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem litTieInProbe : (orPairs8s2.drop 88600).take 204 = (orPairs8s2Lit.drop 88600).take 204 := by decide

end B5Q
