import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage8s2

/- B5QS2Coverage6s3: the 6s3 window's COVERAGE (the row-algebra's
application - the triple-level form, mirroring the certified 8s2
coverage). The statement: every rest class member's signature row is in
the triple-OR pairs' closure. The proof: the member's index decomposition
(the class's flatMap+flatMap+map construction) -> the member's row = the
componentwise-OR of its three census gates' rows (the certified
sigRow8s3_restOf's 6s3 analog) -> the OR-row IS the triple-OR element at
the member's indices. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The census class gate's signature row at the 6s3 window (the evals at
the six cert points + p6). -/
def censusRow6s3 (g : MidRich) : List Bool :=
  cert6s2.map (fun a => midEvalR g a) ++ [midEvalR g p6]

/-- The componentwise-OR of two rows (the 6s3 form). -/
def orRow6s3 (r s : List Bool) : List Bool := List.zipWith (fun x y => x || y) r s

/-- The signature row at the 6s3 window (the evals' row). -/
def sigRow6s3 (r : Ac0Rich) : List Bool :=
  cert6s2.map (fun a => evalRich r a) ++ [evalRich r p6]

/-- The triple-OR pairs' closure at the 6s3 window: the census rows'
componentwise-ORs, taken three at a time. -/
def orTriples6s3 : List (List Bool) :=
  (List.range censusClass6.length).flatMap (fun i =>
    (List.range censusClass6.length).flatMap (fun j =>
      (List.range censusClass6.length).map (fun k =>
        orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
          (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k)))))

/-- THE COMPONENTWISE-OR DECOMPOSITION at the 6s3 window: the three-gate
rest's signature row is the componentwise-OR of its three census gates'
rows (the certified row-algebra's 6s3 analog). -/
theorem sigRow6s3_restOf (i j k : Nat) :
    sigRow6s3 (restOf6s3 (i, j, k)) =
      orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
        (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k)) := by
  simp [sigRow6s3, restOf6s3, censusRow6s3, orRow6s3, evalRich, Ac0Rich.gates, atG,
    List.zipWith_append, Bool.or_assoc, cert6s2]

/-- The coverage at the 6s3 window, per element: the class's member at the
index triple (i, j, k) has its signature row in the triple-OR pairs'
closure. -/
theorem cover6s3_rows_at (i : Nat) (hi : i < censusClass6.length)
    (j : Nat) (hj : j < censusClass6.length) (k : Nat) (hk : k < censusClass6.length) :
    decide (sigRow6s3 (restOf6s3 (i, j, k)) ∈ orTriples6s3) = true := by
  rw [sigRow6s3_restOf]
  have hmem : orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k))
      ∈ orTriples6s3 := by
    rw [orTriples6s3]
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    apply List.mem_map.mpr
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    rfl
  rw [decide_eq_true_iff.mpr hmem]

/-- The coverage at the 6s3 window: every rest class member's signature row
is in the triple-OR pairs' closure. -/
theorem cover6s3_rows : (restClass6s3.all (fun r =>
    decide (sigRow6s3 r ∈ orTriples6s3))) = true := by
  apply List.all_eq_true.mpr
  intro r hpr
  unfold restClass6s3 at hpr
  simp only [List.mem_flatMap] at hpr
  obtain ⟨i, hi, j, hj, hrx⟩ := hpr
  rw [List.mem_map] at hrx
  obtain ⟨k, hk, hrk⟩ := hrx
  subst hrk
  exact cover6s3_rows_at i (List.mem_range.mp hi) j (List.mem_range.mp hj)
    k (List.mem_range.mp hk)

end B5Q
