import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseC0: the chunked recovery's structural length layer.
The OR-closure's length (the structural 298^2 form, NO decide - the
whole-list decide classes were measured as memory walls: the
construction-vs-literal Eq decide ballooned to 31.6 GB and the
dedup-vs-bank Eq decide to 20.4 GB, both floor-killed - see
baseC_kill_log.txt). The dedup side is landed by the LADDER chunk files
(BaseCR1/CR2 rungs + BaseCC chain). NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The OR-closure's length (the structural 298^2 form). -/
theorem orPairs8s2_length : orPairs8s2.length = 88804 := by
  simp [orPairs8s2, List.length_flatMap, List.length_map, census8_len]

end B5Q
