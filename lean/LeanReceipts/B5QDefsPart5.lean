import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.B5QDefsPart0.lean
import LeanReceipts.B5QDefsPart1.lean
import LeanReceipts.B5QDefsPart2.lean
import LeanReceipts.B5QDefsPart3.lean
import LeanReceipts.B5QDefsPart4.lean

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- The resistance check at n = 8 s = 2, PROVEN by 298 SMALL kernel reductions:
one bounded index case at a time (`interval_cases`), instead of one giant nested
`decide` term over the whole census × certificate product (which ballooned the
kernel elaboration). -/
theorem resist8s2_l1_true : resist8s2_l1 = true := by
  unfold resist8s2_l1
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < censusClass8.length := List.mem_range.mp hi
  rw [census8_len] at hi'
  interval_cases i <;> decide

def resist8s3_l1 : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s3.getD k []) == atB certLab8s3 k)))

/-- The resistance check at n = 8 s = 3, PROVEN by 298 SMALL kernel reductions
(the same per-index bound as the n = 8 s = 2 twin). -/
theorem resist8s3_l1_true : resist8s3_l1 = true := by
  unfold resist8s3_l1
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < censusClass8.length := List.mem_range.mp hi
  rw [census8_len] at hi'
  interval_cases i <;> decide


end B5Q
