import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage6s3

/- B5QS2Scan6s3Lit: the 6s3 scan lane's literal extractor. The kernel has
no effective sharing (the probe's verdict), so the scan module enumerates
the triple-OR rows over an EMBEDDED literal of the 34 distinct head rows
(constructor-form, the O(1) re-reference), tied back by one cheap decide.
This probe prints the literal. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

def headGroups6s3 : List (List Bool) := (censusClass6.map censusRow6s3).eraseDups

#eval headGroups6s3

#eval headGroups6s3.length

end B5Q
