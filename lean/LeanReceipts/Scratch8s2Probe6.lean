import LeanReceipts.B5QDataDefsAll
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2

/- Scratch8s2Probe6: the deduped rest rows' dump. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

#eval IO.FS.writeFile (System.FilePath.mk "rows8s2D.txt")
  (String.intercalate "\n" ((orPairs8s2.eraseDups).map
    (fun r => String.intercalate " " (r.map toString))))

end B5Q
