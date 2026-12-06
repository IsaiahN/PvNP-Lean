import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QSibProbe2: the row-algebra's decisive measurement at the 8s2 window.
The class's distinct sig rows measured 1720 (B5QSibProbe, 0.9 min). This
probe computes the OR-closure of the census rows (the componentwise-OR of
the census-class gates' rows, taken pairwise) and counts its distinct rows:
if the closure's count matches the class's 1720, the row-algebra holds at
8s2 - the rest's row IS the componentwise-OR of its gates' rows - and the
sibling campaigns' construction drops to the row level. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The census class gates' signature rows (the evals at the eight cert
points + p8). -/
def censusRow8s2 (g : MidRich) : List Bool :=
  cert8s2.map (fun a => midEvalR g a) ++ [midEvalR g p8]

/-- The componentwise-OR of two rows. -/
def orRow (r s : List Bool) : List Bool := List.zipWith (fun x y => x || y) r s

/-- The OR-closure's first level: the census rows' pairwise ORs. -/
def orPairs8s2 : List (List Bool) :=
  (List.range censusClass8.length).flatMap (fun i =>
    (List.range censusClass8.length).map (fun j =>
      orRow (censusRow8s2 (atG censusClass8 i)) (censusRow8s2 (atG censusClass8 j))))

#eval (censusClass8.map censusRow8s2).eraseDups.length
#eval orPairs8s2.eraseDups.length

end B5Q
