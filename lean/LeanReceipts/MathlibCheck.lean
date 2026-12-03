import Mathlib

/-- The Mathlib-import check (run 384): the gateway's import verification. -/
theorem mathlib_import_check : (2 : ℕ) + 2 = 4 := by
  norm_num
