import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- BaseCProbe2: the STAGE-2 kernel probe (the dedup-only decide): the
banked 88804-row literal's eraseDups vs the banked 1720-row rest literal
- NO construction (no census evals) in the decide. NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem litD_eq_rest_probe : orPairs8s2Lit.eraseDups = restRows8s2D := by decide

end B5Q
