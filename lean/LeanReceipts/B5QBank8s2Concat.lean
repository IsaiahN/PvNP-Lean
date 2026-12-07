import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QBank8s2Rows

/- B5QBank8s2Concat: the 8s2 bank's FINAL stage: the per-slice dedups'
concatenation (the Python-verified 9,317 rows) whose eraseDups IS the
landed 1720-row bank (the one big decide - the two-stage route's whole
cost: 86.8M slot-comparisons, minutes). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The per-slice dedups' concatenation (154 slices, Python-verified
9,317 rows total). -/
def concat8s2 : List (List Bool) := (List.range 154).flatMap perSliceDedup

/-- THE BANK'S KERNEL CHECK (the two-stage route's landing): the
concatenation's dedup IS the landed 1720-row bank. -/
theorem concat8s2_eq_bank : concat8s2.eraseDups = restRows8s2D := by decide

end B5Q
