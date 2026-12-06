import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QRowAlgebra: the row-algebra's proof (the componentwise-OR
decomposition). The rest's signature row = the componentwise-OR of its
census gates' rows - definitional from the certified evalRich defun (the
OR over the middle gates). This is the small mint the sibling campaigns'
coverage routes compose over. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The census class gate's signature row (the evals at the eight cert
points + p8). -/
def censusRow8s2 (g : MidRich) : List Bool :=
  cert8s2.map (fun a => midEvalR g a) ++ [midEvalR g p8]

/-- The componentwise-OR of two rows. -/
def orRow (r s : List Bool) : List Bool := List.zipWith (fun x y => x || y) r s

/-- The signature row at the 8s2 window (the evals' row). -/
def sigRow8s2 (r : Ac0Rich) : List Bool :=
  cert8s2.map (fun a => evalRich r a) ++ [evalRich r p8]

/-- The OR-closure's first level: the census rows' pairwise ORs (the row
level - feasible at every window; the class-level 26.5M enumeration is
never needed). -/
def orPairs8s2 : List (List Bool) :=
  (List.range censusClass8.length).flatMap (fun i =>
    (List.range censusClass8.length).map (fun j =>
      orRow (censusRow8s2 (atG censusClass8 i)) (censusRow8s2 (atG censusClass8 j))))

/-- THE COMPONENTWISE-OR DECOMPOSITION (the row-algebra's core): the
two-gate rest's signature row is the componentwise-OR of its census
gates' rows. Definitional from evalRich's OR-defun. -/

theorem sigRow8s2_restOf (i j : Nat) :
    sigRow8s2 (restOf8s2 (i, j)) =
      orRow (censusRow8s2 (atG censusClass8 i)) (censusRow8s2 (atG censusClass8 j)) := by
  simp [sigRow8s2, restOf8s2, censusRow8s2, orRow, evalRich, Ac0Rich.gates, atG,
    List.zipWith_append, List.map_zipWith]

/-- The triple-gate version (the s=3 windows' shape). -/
theorem sigRow8s3_restOf (i j k : Nat) :
    sigRow8s2 (restOf8s3 (i, j, k)) =
      orRow (orRow (censusRow8s2 (atG censusClass8 i)) (censusRow8s2 (atG censusClass8 j)))
        (censusRow8s2 (atG censusClass8 k)) := by
  simp [sigRow8s2, restOf8s3, censusRow8s2, orRow, evalRich, Ac0Rich.gates, atG,
    List.zipWith_append, Bool.or_assoc, cert8s2]

end B5Q
