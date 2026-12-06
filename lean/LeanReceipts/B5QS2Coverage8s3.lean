import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage6s3

/- B5QS2Coverage8s3: the 8s3 window's COVERAGE (the row-algebra's
application - the triple-level form, mirroring the certified 6s3 coverage,
at the 8s3 window's census/rest). The statement: every rest class member's
signature row is in the triple-OR pairs' closure. The proof: the member's
index decomposition (the class's flatMap+flatMap+map construction) -> the
member's row = the componentwise-OR of its three census gates' rows (the
certified sigRow8s3_restOf) -> the OR-row IS the triple-OR element at the
member's indices. The structural route: NO 26.5M-element enumeration. NO
P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The census class gate's signature row at the 8s3 window (the evals at
the eight cert points + p8). -/
def censusRow8s3 (g : MidRich) : List Bool := censusRow8s2 g

/-- The componentwise-OR of two rows (the 8s3 form). -/
def orRow8s3 (r s : List Bool) : List Bool := orRow r s

/-- The signature row at the 8s3 window (the evals' row). -/
def sigRow8s3 (r : Ac0Rich) : List Bool := sigRow8s2 r

/-- The triple-OR pairs' closure at the 8s3 window: the census rows'
componentwise-ORs, taken three at a time. -/
def orTriples8s3 : List (List Bool) :=
  (List.range censusClass8.length).flatMap (fun i =>
    (List.range censusClass8.length).flatMap (fun j =>
      (List.range censusClass8.length).map (fun k =>
        orRow8s3 (orRow8s3 (censusRow8s3 (atG censusClass8 i))
          (censusRow8s3 (atG censusClass8 j))) (censusRow8s3 (atG censusClass8 k)))))

-- sigRow8s3_restOf is certified in B5QRowAlgebra.

/-- The coverage at the 8s3 window, per element: the class's member at the
index triple (i, j, k) has its signature row in the triple-OR pairs'
closure. -/
theorem cover8s3_rows_at (i : Nat) (hi : i < censusClass8.length)
    (j : Nat) (hj : j < censusClass8.length) (k : Nat) (hk : k < censusClass8.length) :
    decide (sigRow8s3 (restOf8s3 (i, j, k)) ∈ orTriples8s3) = true := by
  show decide (sigRow8s2 (restOf8s3 (i, j, k)) ∈ orTriples8s3) = true
  rw [sigRow8s3_restOf]
  have hmem : orRow (orRow (censusRow8s2 (atG censusClass8 i))
      (censusRow8s2 (atG censusClass8 j))) (censusRow8s2 (atG censusClass8 k)) ∈
      orTriples8s3 := by
    rw [orTriples8s3]
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    apply List.mem_map.mpr
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    rfl
  exact decide_eq_true hmem

/-- The coverage at the 8s3 window: every rest class member's signature row
is in the triple-OR pairs' closure. -/
theorem cover8s3_rows : (restClass8s3.all (fun r =>
    decide (sigRow8s3 r ∈ orTriples8s3))) = true := by
  apply List.all_eq_true.mpr
  intro r hpr
  unfold restClass8s3 at hpr
  simp only [List.mem_flatMap] at hpr
  obtain ⟨i, hi, j, hj, hrx⟩ := hpr
  rw [List.mem_map] at hrx
  obtain ⟨k, hk, hrk⟩ := hrx
  subst hrk
  exact cover8s3_rows_at i (List.mem_range.mp hi) j (List.mem_range.mp hj)
    k (List.mem_range.mp hk)

end B5Q
