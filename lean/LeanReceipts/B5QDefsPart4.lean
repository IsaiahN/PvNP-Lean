import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.B5QDefsPart0.lean
import LeanReceipts.B5QDefsPart1.lean
import LeanReceipts.B5QDefsPart2.lean
import LeanReceipts.B5QDefsPart3.lean

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- The ≤1 resistance datum at the n = 8 entering certificates (kernel-checked:
no census gate is correct on cert8s2 or cert8s3). -/
def resist8s2_l1 : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s2.getD k []) == atB certLab8s2 k)))

def resist8s3_l1 : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s3.getD k []) == atB certLab8s3 k)))


end B5Q
