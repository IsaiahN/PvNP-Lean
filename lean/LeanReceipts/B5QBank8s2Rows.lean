import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/- B5QBank8s2Rows: the 8s2 bank's FIRST stage (the verified two-stage
dedup route): the DISTINCT census rows (the OR-closure's diagonal,
deduped in first-occurrence order - 154 rows, Python-verified) banked as
the literal, with the tie-in decide (the constructed 298-row eraseDups =
the literal) and the per-slice dedup definition + its structural
membership bridge. NO P VS NP CLAIM. -/

/-- THE DISTINCT CENSUS ROWS at the 8s2 window (the diagonal's
first-occurrence dedup - 154 rows; the kernel check is
censusRows8s2D_eq_lit below). -/
def censusRows8s2DLit : List (List Bool) :=
  [[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false],
  [true, true, false, false, false, true, true, true, true, true, false, true, false, false, true, false],
  [true, true, false, false, true, false, true, true, true, true, false, true, true, false, true, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, false, false, false],
  [true, true, false, false, true, true, true, false, true, true, false, false, false, false, true, false],
  [true, true, false, false, true, true, true, true, false, true, false, true, true, false, true, false],
  [true, true, false, false, true, true, true, true, true, false, false, true, true, false, true, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, false],
  [false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, false, false, false, true, true, true, true, false, true, false, false, true, false],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, false, false, false],
  [true, true, true, false, false, true, true, false, true, true, false, false, false, false, true, false],
  [true, true, true, false, false, true, true, true, false, true, false, true, false, false, true, false],
  [true, true, true, false, false, true, true, true, true, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, false, true, false],
  [false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false],
  [true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, false],
  [true, false, false, true, false, true, true, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, false, true, false, true, true, false, false, false, true, true, true],
  [true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, true, false, true],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false],
  [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
  [false, false, true, true, false, true, false, false, false, false, true, false, false, true, false, true],
  [false, false, false, true, true, true, false, false, false, false, true, false, true, true, false, true],
  [true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, false, false, false],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, false, false],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, false, true, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false],
  [false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, false],
  [false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true],
  [true, true, true, true, true, true, true, false, true, true, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, true, false, false, false, true, true, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, false, true, false, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true],
  [false, false, false, false, false, true, false, true, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false],
  [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
  [false, false, true, true, false, false, false, false, true, false, true, false, false, true, false, true],
  [false, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, true],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, false],
  [false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, false],
  [false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, false, false, true],
  [true, true, true, false, false, true, true, true, true, false, false, true, false, false, true, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, true, true, false],
  [true, true, false, false, true, true, true, true, true, false, false, true, true, false, true, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, false, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, false, true],
  [false, true, true, true, false, false, false, false, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false],
  [true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  [false, true, true, true, false, false, false, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [true, true, false, false, true, true, true, false, true, true, true, false, false, false, true, false],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, false, true, false],
  [false, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, true, true, true, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, true, false, true],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, false, false, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, true, true, true],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, true],
  [false, true, true, true, false, true, false, false, false, false, true, true, true, true, true, true],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, true, false, true, false, false, false, false, false, false, true, false, false, true, false],
  [false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, true],
  [true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true],
  [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
  [true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, true, true, false, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, true, false, false, true, true, true],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, true, false, true],
  [false, false, true, true, false, false, false, true, false, false, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, false, false, false, false, true, false, true, true, false, true]]

/-- The banked distinct-census-rows' length (Python-verified 154). -/
theorem censusRows8s2DLit_len : censusRows8s2DLit.length = 154 := by decide

/-- THE TIE-IN: the constructed distinct census rows ARE the banked
literal (the 298-row eraseDups - one cheap decide). -/
theorem censusRows8s2D_eq_lit : ((censusClass8.map censusRow8s2).eraseDups) = censusRows8s2DLit := by decide

/-- The k-slice's pair-rows' dedup: the OR-pairs of the k-th distinct
census row against every distinct census row, deduplicated. -/
def perSliceDedup (k : Nat) : List (List Bool) :=
  ((List.range 154).map (fun j => orRow (censusRows8s2DLit.getD k []) (censusRows8s2DLit.getD j []))).eraseDups

/-- The (k, j)-pair-row's membership in the k-slice's dedup (the
eraseDups membership's lift + the map's membership - structural). -/
theorem mem_slice_of_pair (k j : Nat) (hj : j < 154) :
    orRow (censusRows8s2DLit.getD k []) (censusRows8s2DLit.getD j []) ∈ perSliceDedup k := by
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  exact ⟨j, List.mem_range.mpr hj, rfl⟩

end B5Q
