import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2

/- B5QS2Datum8s2Base: the 8s2 window's corrected 15-point scan's defs.
The pair-compatibility at the row level: the pair (head row, OR-row)
matches the certificate's labels at ALL FIFTEEN cert points (the
cert-correctness's row-level form - defeats3's row mirror). The p8-fire:
the sixteenth slot (the entering point). The scan: no 15-compatible
p8-silent group pair exists - exactly the datum's row-level form. NO P
VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The 15-point pair compatibility at the 8s2 window (the fast form - the
cert points\' slots hardcoded, no idxOf searches per pair). -/
def compat15fast (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab8s2 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab8s2 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab8s2 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab8s2 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab8s2 4) &&
  ((hs.getD 5 false || rs.getD 5 false) == atB certLab8s2 5) &&
  ((hs.getD 6 false || rs.getD 6 false) == atB certLab8s2 6) &&
  ((hs.getD 7 false || rs.getD 7 false) == atB certLab8s2 7) &&
  ((hs.getD 8 false || rs.getD 8 false) == atB certLab8s2 8) &&
  ((hs.getD 9 false || rs.getD 9 false) == atB certLab8s2 9) &&
  ((hs.getD 10 false || rs.getD 10 false) == atB certLab8s2 10) &&
  ((hs.getD 11 false || rs.getD 11 false) == atB certLab8s2 11) &&
  ((hs.getD 12 false || rs.getD 12 false) == atB certLab8s2 12) &&
  ((hs.getD 13 false || rs.getD 13 false) == atB certLab8s2 13) &&
  ((hs.getD 14 false || rs.getD 14 false) == atB certLab8s2 14)

/-- The p8-fire at the 8s2 window: the sixteenth slot (the entering
point\'s OR-slot). -/
def pFire15 (hs rs : List Bool) : Bool :=
  hs.getD 15 false || rs.getD 15 false

/-- The scan\'s predicate per group pair. -/
def scanPred8s2p (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compat15fast hs rs) || pFire15 hs rs

end B5Q
