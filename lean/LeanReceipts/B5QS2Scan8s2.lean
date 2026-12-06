import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage8s2

/- B5QS2Scan8s2: the 8s2 window's SCAN TRUTH (the group-level dodge-free
scan, generalized to the 8s2 row-algebra's construction). The statement:
no compatible p-silent group pair exists - the dodge = 0 datum at the
8s2 census product, decomposed by the fire-set groups (the row-algebra's
construction: the OR-closure's rows). The decide-first route (the group
scan over the OR-closure's rows - the row level, feasible). NO P VS NP
CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The fire-set groups at the 8s2 window: the census rows' distinct sig
rows (the OR-closure's input level - the census gates' own rows, the
probe's measured 154). -/
def headGroups8s2 : List (List Bool) :=
  (censusClass8.map censusRow8s2).eraseDups

/-- The rest rows' groups at the 8s2 window: the OR-closure's rows (the
probe's measured 1720). -/
def restGroups8s2 : List (List Bool) := orPairs8s2

/-- The group-level product scan at the 8s2 window: no compatible p-silent
group pair exists. -/
def grpScan8s2 : Bool :=
  headGroups8s2.all (fun hs =>
    restGroups8s2.all (fun rs => !(compatS hs rs) || pFireS hs rs))

theorem grpScan8s2_false : grpScan8s2 = false := by
  decide

end B5Q
