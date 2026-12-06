import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage6s3

/- Probe: the 6s3 group-scan variants' ground truth (the decide's sign
is chosen from the #eval's values; the probe is deleted after the bank). -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

def headGroups6s3 : List (List Bool) := (censusClass6.map censusRow6s3).eraseDups

def restGroups6s3 : List (List Bool) := orTriples6s3

-- the data's shape
#eval censusClass6.length
#eval headGroups6s3.length
#eval restGroups6s3.length
#eval (headGroups6s3.map (·.length)).eraseDups
#eval (restGroups6s3.map (·.length)).eraseDups

-- variant A1 (the task's literal indices): the compat at the six slots
-- 0..5 (the labels atB certLab6 0..5, the sixth = false by the default),
-- the pFire at getD 6 (the dead slot on the length-6 rows)
def compatS63_lit (hs rs : List Bool) : Bool :=
  (List.range 6).all (fun k => (hs.getD k false || rs.getD k false) == atB certLab6 k)

def pFireS63_lit (hs rs : List Bool) : Bool := hs.getD 6 false || rs.getD 6 false

#eval (headGroups6s3.all (fun hs =>
  restGroups6s3.all (fun rs => !(compatS63_lit hs rs) || pFireS63_lit hs rs)))

-- variant A2: the compat at the five certLab6 points only, the pFire dead
def compatS63_a2 (hs rs : List Bool) : Bool :=
  (List.range 5).all (fun k => (hs.getD k false || rs.getD k false) == atB certLab6 k)

#eval (headGroups6s3.all (fun hs =>
  restGroups6s3.all (fun rs => !(compatS63_a2 hs rs) || pFireS63_lit hs rs)))

-- variant B (the data-correct reading: the compat at the five certLab6
-- points, the pFire at index 5 = the p6 bit)
def pFireS63_b (hs rs : List Bool) : Bool := hs.getD 5 false || rs.getD 5 false

#eval (headGroups6s3.all (fun hs =>
  restGroups6s3.all (fun rs => !(compatS63_a2 hs rs) || pFireS63_b hs rs)))

-- the head-only cross-check (the census class is closed under the OR?
-- the pairs' scan over the deduped heads themselves)
#eval (headGroups6s3.all (fun hs =>
  headGroups6s3.all (fun rs => !(compatS63_a2 hs rs) || pFireS63_b hs rs)))

end B5Q
