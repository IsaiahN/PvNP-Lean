/-! Prints the axioms each Solution theorem depends on.
Run: lake env lean scripts/PrintAxioms.lean
Expected: every theorem on the standard axioms only
(propext, Classical.choice, Quot.sound) - no sorryAx, no compiler trust. -/

import LeanReceipts.Solution

#print axioms receipt7
#print axioms receipt8
#print axioms receipt10
#print axioms receipt10w
#print axioms receipt_s2wall
#print axioms receipt_general
