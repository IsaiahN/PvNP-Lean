import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QBank8s2Rows
import LeanReceipts.B5QBank8s2CensusGet
import LeanReceipts.B5QBank8s2Concat

/- B5QBank8s2Mem: the membership bridge the mint needs: every rest-class
member's signature row is IN the landed 1720-row bank - the structural
chain: the row-algebra's identity, the census gates' distinct-index
identity, the slice membership, the concatenation's flatMap membership,
and the eraseDups lifts. NO decides at all. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- EVERY rest-class member's signature row is in the landed bank (the
membership bridge - fully structural). -/
theorem restRow_mem_bank (i j : Nat) (hi : i < censusClass8.length)
    (hj : j < censusClass8.length) :
    sigRow8s2 (restOf8s2 (i, j)) ∈ restRows8s2D := by
  have h298i : i < 298 := by rw [census8_len] at hi; exact hi
  have h298j : j < 298 := by rw [census8_len] at hj; exact hj
  rw [sigRow8s2_restOf]
  rw [censusRow_getD_lit i h298i, censusRow_getD_lit j h298j]
  have h154i : censusDidxOf i < 154 := by
    interval_cases i <;> simp
  have h154j : censusDidxOf j < 154 := by
    interval_cases j <;> simp
  have hmem : orRow (censusRows8s2DLit.getD (censusDidxOf i) []) (censusRows8s2DLit.getD (censusDidxOf j) [])
      ∈ perSliceDedup (censusDidxOf i) := mem_slice_of_pair (censusDidxOf i) (censusDidxOf j) h154j
  rw [← concat8s2_eq_bank]
  apply List.mem_eraseDups.mpr
  rw [concat8s2]
  rw [List.mem_flatMap]
  exact ⟨censusDidxOf i, List.mem_range.mpr h154i, hmem⟩

end B5Q
