import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra

/- B5QS2Coverage8s2: the 8s2 window's COVERAGE (the row-algebra's
application - the STRUCTURAL route). The per-element kernel decides
(bounded depth each) instead of one deep decide fold. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The coverage at the 8s2 window, per element: the class's member at the
index pair (i, j) has its signature row in the OR-pairs' closure. The
proof: the row = the componentwise-OR (the certified lemma) = the orPairs
element at (i, j) by the enumeration's index-pair completeness (the
member's index decomposition: the class's flatMap+map construction). -/
theorem cover8s2_rows_at (i : Nat) (hi : i < censusClass8.length)
    (j : Nat) (hj : j < censusClass8.length) :
    decide (sigRow8s2 (restOf8s2 (i, j)) ∈ orPairs8s2) = true := by
  rw [sigRow8s2_restOf]
  have hmem : orRow (censusRow8s2 (atG censusClass8 i)) (censusRow8s2 (atG censusClass8 j))
      ∈ orPairs8s2 := by
    rw [orPairs8s2]
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    apply List.mem_map.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    rfl
  rw [decide_eq_true_iff.mpr hmem]

/-- The coverage at the 8s2 window: every rest class member's signature row
is in the OR-pairs' closure. -/
theorem cover8s2_rows : (restClass8s2.all (fun r =>
    decide (sigRow8s2 r ∈ orPairs8s2))) = true := by
  apply List.all_eq_true.mpr
  intro r hpr
  rw [restClass8s2] at hpr
  rw [List.mem_flatMap] at hpr
  obtain ⟨i, hi, hrx⟩ := hpr
  rw [List.mem_map] at hrx
  obtain ⟨j, hj, hrk⟩ := hrx
  subst hrk
  exact cover8s2_rows_at i (List.mem_range.mp hi) j (List.mem_range.mp hj)

end B5Q
