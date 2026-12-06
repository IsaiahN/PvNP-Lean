import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseC0: the two banked tie-in decides (the chunked
route's data layer). (1) The OR-closure's DEFINITION equals the banked
88804-row literal - the construction-only decide (no eraseDups, no
banked-rest comparison in the same decide). (2) The banked literal's
eraseDups equals the banked 1720-row rest bank - the dedup-only decide
(no census evals in the same decide). Each decide's cost is bounded by
ONE of the two walls the killed single decide fused together. NO P VS
NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The OR-closure's definition IS the banked literal (the kernel's
tie-in decide: the construction + the element comparison). -/
theorem orPairs8s2_eq_lit : orPairs8s2 = orPairs8s2Lit := by decide

/-- The banked literal's dedup IS the banked 1720-row rest bank (the
kernel's tie-in decide: the literal's values + eraseDups). -/
theorem orPairs8s2Lit_eraseDups_eq_restRows8s2D :
    orPairs8s2Lit.eraseDups = restRows8s2D := by decide

end B5Q
