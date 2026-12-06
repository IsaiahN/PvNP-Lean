import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- BaseCProbe1: the STAGE-1 kernel probe (the construction-only decide):
orPairs8s2 (the definition) vs the banked 88804-row literal - NO
eraseDups, NO dedup in the decide. NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem orPairs8s2_eq_lit_probe : orPairs8s2 = orPairs8s2Lit := by decide

end B5Q
