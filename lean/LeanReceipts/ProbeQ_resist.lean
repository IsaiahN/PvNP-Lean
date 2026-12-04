import LeanReceipts.Block5qBase

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace B5Q

open B5F B5J B5L Step

def resist8s2_l1_p : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s2.getD k []) == atB certLab8s2 k)))

theorem resist8s2_l1_p_true : resist8s2_l1_p = true := by
  unfold resist8s2_l1_p
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < censusClass8.length := List.mem_range.mp hi
  rw [census8_len] at hi'
  interval_cases i <;> decide

def resist8s3_l1_p : Bool := (List.range censusClass8.length).all (fun i =>
  !((List.range 15).all (fun k =>
    midEvalR (atG censusClass8 i) (cert8s3.getD k []) == atB certLab8s3 k)))

theorem resist8s3_l1_p_true : resist8s3_l1_p = true := by
  unfold resist8s3_l1_p
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < censusClass8.length := List.mem_range.mp hi
  rw [census8_len] at hi'
  interval_cases i <;> decide

end B5Q
