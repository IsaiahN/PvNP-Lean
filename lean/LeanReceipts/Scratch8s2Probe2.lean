import LeanReceipts.B5QDataDefsAll

/- Scratch8s2Probe2: the exhibit indices. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

#eval ((List.range censusClass8.length).filter (fun i => !(midEvalR (atG censusClass8 i) p8))).take 3

-- the exhibit triple's decide-checks (to be hardcoded in the datum module)
#eval midEvalR (atG censusClass8 0) p8
#eval midEvalR (atG censusClass8 1) p8
#eval midEvalR (atG censusClass8 2) p8
#eval midEvalR (atG censusClass8 3) p8
#eval midEvalR (atG censusClass8 4) p8

end B5Q
