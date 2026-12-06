import LeanReceipts.B5QDataDefsAll
import LeanReceipts.B5QRowAlgebra

/- Scratch8s2Probe3: the corrected 15-point scan's truth probe (the row
level, 298 x 298 pairs). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

def rowOf (i : Nat) : List Bool := censusRow8s2 (atG censusClass8 i)

def compatIJ (i j : Nat) : Bool :=
  (List.range 15).all (fun k =>
    ((rowOf i).getD k false || (rowOf j).getD k false) == atB certLab8s2 k)

def p8SilentIJ (i j : Nat) : Bool :=
  !((rowOf i).getD 15 false || (rowOf j).getD 15 false)

#eval ((List.range censusClass8.length).flatMap (fun i =>
  (List.range censusClass8.length).map (fun j => compatIJ i j))).countP id

#eval ((List.range censusClass8.length).flatMap (fun i =>
  (List.range censusClass8.length).map (fun j => compatIJ i j && p8SilentIJ i j))).countP id

end B5Q
