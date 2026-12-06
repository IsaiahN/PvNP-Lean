import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.Block5q

/- B5QS2Datum8s2Prep: the datum mint's HEAVY part split out (the
fast-path split): the banked deduped rest rows as the LOCAL literal
(restRows8s2DL, byte-verbatim from the killed B5QS2Datum8s2Base.lean's
bank) plus the mint's whole decide apparatus (the 298 per-head decides,
the dispatch, the bridges and slot lemmas) over that local literal. The
bridge to the BaseC-composed bank (restRows8s2D = restRows8s2DL) lives
in the final mint. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The 15-point pair compatibility at the 8s2 window (the fast form - the
cert points' slots hardcoded, no idxOf searches per pair). -/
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
point's OR-slot). -/
def pFire15 (hs rs : List Bool) : Bool :=
  hs.getD 15 false || rs.getD 15 false

/-- The scan's predicate per group pair. -/
def scanPred8s2p (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compat15fast hs rs) || pFire15 hs rs

/-- THE BANKED DEDUPED REST ROWS at the 8s2 window as the LOCAL literal
(the OR-closure's 1720 distinct rows - byte-verbatim from the killed
B5QS2Datum8s2Base.lean's bank; the bridge to the BaseC-composed bank is
restRows8s2D = restRows8s2DL in the final mint). -/
def restRows8s2DL : List (List Bool) :=
  [[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false],
  [true, true, false, false, false, true, true, true, true, true, false, true, false, false, true, false],
  [true, true, false, false, true, false, true, true, true, true, false, true, true, false, true, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, false, false, false],
  [true, true, false, false, true, true, true, false, true, true, false, false, false, false, true, false],
  [true, true, false, false, true, true, true, true, false, true, false, true, true, false, true, false],
  [true, true, false, false, true, true, true, true, true, false, false, true, true, false, true, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, false],
  [false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, false, false, false, true, true, true, true, false, true, false, false, true, false],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, false, false, false],
  [true, true, true, false, false, true, true, false, true, true, false, false, false, false, true, false],
  [true, true, true, false, false, true, true, true, false, true, false, true, false, false, true, false],
  [true, true, true, false, false, true, true, true, true, false, false, true, false, false, true, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, false, true, false],
  [false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false],
  [true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, false],
  [true, false, false, true, false, true, true, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, false, true, false, true, true, false, false, false, true, true, true],
  [true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, true, false, true],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false],
  [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
  [false, false, true, true, false, true, false, false, false, false, true, false, false, true, false, true],
  [false, false, false, true, true, true, false, false, false, false, true, false, true, true, false, true],
  [true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, false, false, false],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, false, false],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, false, true, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false],
  [false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, false],
  [false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true],
  [true, true, true, true, true, true, true, false, true, true, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, true, false, false, false, true, true, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, false, true, false, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true],
  [false, false, false, false, false, true, false, true, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false],
  [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
  [false, false, true, true, false, false, false, false, true, false, true, false, false, true, false, true],
  [false, false, false, true, true, false, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, true],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, false],
  [false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, false],
  [false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, false, false, true],
  [true, true, true, false, false, true, true, true, true, false, false, true, false, false, true, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, true, true, false],
  [true, true, false, false, true, true, true, true, true, false, false, true, true, false, true, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, false, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, false, true],
  [false, true, true, true, false, false, false, false, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false],
  [true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  [false, true, true, true, false, false, false, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [true, true, false, false, true, true, true, false, true, true, true, false, false, false, true, false],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, false, true, false],
  [false, true, true, true, false, false, false, true, false, false, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, true, true, true, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, true, false, true],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, false, false, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, true, true, true],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, true],
  [false, true, true, true, false, true, false, false, false, false, true, true, true, true, true, true],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, true, false, true, false, false, false, false, false, false, true, false, false, true, false],
  [false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, true],
  [true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true],
  [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
  [true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, true, true, false, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, true, false, false, true, true, true],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, true, false, true],
  [false, false, true, true, false, false, false, true, false, false, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, false, false, false, false, true, false, true, true, false, true],
  [true, true, false, false, false, true, true, true, true, true, false, true, true, false, true, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, false, true, false],
  [true, true, false, false, true, true, true, false, true, true, false, true, true, false, true, false],
  [false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false],
  [false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false],
  [false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false],
  [false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false],
  [false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false],
  [false, true, false, false, true, false, false, false, false, false, false, true, true, false, true, false],
  [false, true, true, false, false, false, false, false, false, false, false, true, true, false, true, false],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false],
  [false, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true],
  [false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true],
  [false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false],
  [false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true],
  [false, true, false, true, false, false, false, false, false, false, true, true, true, true, true, true],
  [true, true, true, false, false, false, true, true, true, true, false, true, true, false, true, false],
  [true, true, true, false, false, true, false, true, true, true, false, true, true, false, true, false],
  [true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false],
  [true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, false],
  [true, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false],
  [true, true, true, false, false, true, true, true, true, true, false, true, true, false, true, false],
  [false, true, true, false, true, false, false, false, false, false, false, true, true, false, true, false],
  [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false],
  [true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true],
  [false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, true],
  [false, true, false, false, false, false, false, true, false, false, true, true, true, false, true, false],
  [false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, true],
  [false, true, false, true, true, false, false, false, false, false, true, true, true, true, true, true],
  [false, true, false, true, true, true, false, false, false, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, false, true, true, false, true, true, false, true, false],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, false],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false],
  [false, true, false, true, true, false, false, false, false, false, true, true, true, false, true, false],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, false, true, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, true, true, true],
  [false, true, false, true, true, false, true, false, false, false, true, true, true, false, true, false],
  [false, true, false, false, false, true, true, false, false, false, false, true, true, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, false, true, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, false],
  [false, true, false, true, true, false, false, false, false, false, false, true, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true],
  [false, true, true, true, false, false, false, true, false, false, false, true, true, true, true, true],
  [true, true, false, false, true, true, true, false, true, true, true, true, true, false, true, false],
  [false, true, false, true, true, false, false, true, false, false, false, true, true, true, true, true],
  [false, true, false, false, false, true, false, true, false, false, true, true, true, false, true, false],
  [false, true, false, false, false, false, true, true, false, false, true, true, true, true, true, true],
  [false, true, false, true, true, false, false, false, true, false, true, true, true, true, true, true],
  [false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false],
  [false, true, false, false, false, false, true, false, true, false, false, true, true, true, true, true],
  [false, true, false, false, false, false, false, true, true, false, true, true, true, false, true, false],
  [false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false],
  [false, true, false, true, true, false, false, false, false, false, true, true, true, true, true, false],
  [false, true, false, true, true, false, false, false, false, true, true, true, true, true, true, false],
  [false, true, false, false, false, true, false, false, false, true, false, true, true, false, true, true],
  [false, true, false, false, false, false, true, false, false, true, false, true, true, true, true, false],
  [false, true, false, false, false, false, false, true, false, true, true, true, true, false, true, true],
  [false, true, false, false, false, false, false, false, true, true, false, true, true, false, true, true],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, true],
  [true, true, true, false, false, true, true, true, true, false, false, true, true, false, true, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, true, false, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true],
  [true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, false],
  [true, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true],
  [false, true, false, false, false, false, true, false, false, true, false, true, true, true, true, true],
  [false, true, false, true, true, false, false, false, false, true, true, true, true, true, true, true],
  [false, true, false, true, true, false, false, true, false, false, true, true, true, true, true, true],
  [false, true, false, true, true, false, true, false, false, false, true, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, false, false, true, false],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false],
  [true, true, false, false, false, true, true, true, true, true, false, true, false, false, true, true],
  [true, true, false, false, false, true, true, true, true, true, true, true, true, false, true, false],
  [true, true, false, false, false, true, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, false],
  [true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false],
  [true, true, false, false, true, true, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false],
  [true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true],
  [true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, false, false, false, true, true, true, true, true, false, true, false, true, true, false],
  [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false],
  [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false],
  [true, true, false, false, true, true, true, true, true, true, false, true, false, false, true, true],
  [true, true, false, false, false, true, true, true, true, true, true, true, true, false, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
  [true, true, false, false, false, true, true, true, true, true, true, true, false, false, true, false],
  [true, true, false, false, true, true, true, true, true, true, true, true, false, false, true, false],
  [true, true, true, false, true, false, true, true, true, true, false, true, true, false, true, false],
  [true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true],
  [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false],
  [true, true, false, false, true, false, true, true, true, true, false, true, true, false, true, true],
  [true, true, false, false, true, false, true, true, true, true, true, true, true, false, true, false],
  [true, true, false, false, true, false, true, true, true, true, false, true, true, true, true, true],
  [true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, false],
  [true, true, false, true, true, false, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false],
  [true, true, false, true, true, false, true, true, true, true, false, true, true, true, true, true],
  [true, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true],
  [true, true, false, false, true, false, true, true, true, true, false, true, true, true, true, false],
  [true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, false],
  [true, true, false, false, true, false, true, true, true, true, true, true, true, false, true, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true],
  [true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, false, false, false],
  [true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false],
  [true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false],
  [true, true, false, false, true, true, false, true, true, true, false, true, true, false, false, true],
  [true, true, false, false, true, true, false, true, true, true, true, true, true, false, false, false],
  [true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
  [true, true, true, false, true, true, false, true, true, true, false, true, true, false, false, false],
  [true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true],
  [true, true, true, true, true, true, false, true, true, true, false, true, true, false, false, false],
  [true, true, false, true, true, true, false, true, true, true, true, true, true, false, false, false],
  [true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, true, true, false],
  [true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, false],
  [true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, false, false, true],
  [true, true, false, false, true, true, false, true, true, true, true, true, true, false, false, true],
  [true, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, true, false, false, true, true, true, false, true, true, false, false, true, false, true, false],
  [true, true, false, false, true, true, true, true, true, true, false, false, false, false, true, false],
  [true, true, true, false, true, true, true, false, true, true, false, true, false, false, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false],
  [true, true, false, false, true, true, true, false, true, true, false, false, false, false, true, true],
  [true, true, false, false, true, true, true, false, true, true, false, false, false, true, true, true],
  [true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true],
  [true, true, true, false, true, true, true, false, true, true, false, false, false, false, true, false],
  [true, true, true, false, true, true, true, false, true, true, false, false, true, false, true, false],
  [true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, false, false, false, false, true, false],
  [true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, false, false, false, true, false],
  [true, true, false, false, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, false, false, false, true, true, false],
  [true, true, false, true, true, true, true, false, true, true, false, false, false, true, true, true],
  [true, true, false, false, true, true, true, false, true, true, false, false, false, true, true, false],
  [true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, false, false, true, true, false],
  [true, true, false, false, true, true, true, true, true, true, false, false, false, false, true, true],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, false, true, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, false, true, true],
  [true, true, false, false, true, true, true, false, true, true, true, false, true, false, true, false],
  [true, true, true, false, true, true, true, false, true, true, true, false, true, false, true, false],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true],
  [true, true, false, true, true, true, true, false, true, true, true, false, false, true, true, true],
  [true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true],
  [true, true, true, false, true, true, true, true, false, true, false, true, true, false, true, false],
  [true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false],
  [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false],
  [true, true, false, false, true, true, true, true, false, true, false, true, true, false, true, true],
  [true, true, false, false, true, true, true, true, false, true, true, true, true, false, true, false],
  [true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true],
  [true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true],
  [true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false],
  [true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, false, true, true, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, false],
  [true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false],
  [true, true, false, false, true, true, true, true, false, true, true, true, true, false, true, true],
  [true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, false],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false],
  [true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, true, false, true, true, true, false, true, false],
  [true, true, false, false, true, true, true, true, true, false, false, true, true, true, true, true],
  [true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true],
  [true, true, false, true, true, true, true, true, true, false, true, true, true, false, true, false],
  [true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false],
  [true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true],
  [true, true, false, false, true, true, true, true, true, false, false, true, true, true, true, false],
  [true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, false],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true],
  [true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false],
  [false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false],
  [false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, false, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true],
  [false, false, false, true, false, false, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false],
  [false, false, true, true, false, true, false, false, false, true, true, false, false, true, false, true],
  [false, false, false, true, true, true, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, false, false, false],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false],
  [false, false, true, true, false, false, true, false, false, true, true, false, false, false, true, false],
  [false, false, false, true, true, false, true, false, false, true, true, false, true, false, true, false],
  [false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true],
  [false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true],
  [false, false, true, true, false, false, false, true, false, true, false, true, true, true, false, true],
  [false, false, false, true, true, false, false, true, false, true, false, true, false, true, false, true],
  [false, false, false, false, false, true, false, true, false, true, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, true, false, true, true, true, true, true, true, true],
  [false, false, true, true, false, false, false, false, true, true, true, false, false, true, false, true],
  [false, false, false, true, true, false, false, false, true, true, true, false, true, true, false, true],
  [false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, true, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false],
  [false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false],
  [false, true, true, true, false, false, false, true, false, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false],
  [false, true, true, true, false, false, false, true, false, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false],
  [false, true, true, true, false, false, true, false, false, true, true, true, true, false, false, false],
  [false, true, true, true, false, false, true, false, false, true, true, true, true, true, true, true],
  [false, true, true, true, false, true, false, false, false, true, true, true, true, true, true, true],
  [false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false],
  [false, true, true, false, true, false, false, false, false, true, false, true, false, false, true, false],
  [false, false, false, true, false, false, false, false, false, true, true, false, false, true, false, true],
  [false, true, true, true, true, false, false, false, false, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, false, true, true, true, true, true, false, true],
  [false, false, false, true, true, false, true, false, false, true, true, false, true, true, true, true],
  [false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, false, false, true, true, false, false, true, true, true],
  [false, false, true, true, true, false, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false],
  [false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false],
  [false, true, true, false, false, false, false, false, true, false, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, true, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, true, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, false, false, true, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true],
  [false, false, false, true, false, false, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false],
  [false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false],
  [false, false, true, true, false, true, false, false, true, false, true, false, false, true, false, true],
  [false, false, false, true, true, true, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, true, true, false, false, false, true, false, true, false, true, false, false, false],
  [false, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false],
  [false, false, true, true, false, false, true, false, true, false, true, false, false, false, true, false],
  [false, false, false, true, true, false, true, false, true, false, true, false, true, false, true, false],
  [false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, true, false, false, false, false, true, false, true],
  [false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, true],
  [false, false, true, true, false, false, false, true, true, false, false, true, true, true, false, true],
  [false, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true],
  [false, false, false, false, false, true, false, true, true, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, true, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false],
  [false, false, false, true, true, false, false, false, true, false, true, false, true, true, false, false],
  [false, false, true, true, false, false, false, false, true, false, true, false, false, true, false, false],
  [false, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false],
  [false, false, false, true, true, false, false, false, true, true, true, false, true, true, false, false],
  [false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, true, false, true, true, false, false, false, true, true, false],
  [false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, true],
  [false, true, true, true, false, false, false, false, true, true, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false],
  [false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false],
  [false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true],
  [false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false],
  [false, true, true, true, false, false, true, false, true, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, true, false, true, false, true, true, true, true, true, true],
  [false, true, true, true, false, true, false, false, true, false, true, true, true, true, true, true],
  [false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false],
  [false, true, true, false, true, false, false, false, true, false, false, true, false, false, true, false],
  [false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, true],
  [false, true, true, true, true, false, false, false, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, true, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true],
  [false, false, true, true, false, false, false, true, true, false, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, false, true, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, true, false, true, false],
  [false, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false],
  [false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false],
  [true, false, false, false, true, true, true, true, true, true, false, true, true, false, false, false],
  [false, true, true, false, false, false, false, true, false, false, false, true, true, false, true, false],
  [false, true, true, true, false, false, false, true, false, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, true, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, true],
  [false, false, false, false, false, false, false, true, false, false, false, true, true, true, true, true],
  [false, false, false, true, false, false, false, true, false, false, true, true, true, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
  [true, true, true, false, false, true, false, true, true, true, false, true, true, false, false, false],
  [true, false, false, false, false, true, true, true, true, true, false, true, true, false, false, false],
  [false, false, true, false, false, false, false, true, false, false, false, true, true, false, false, false],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, false, false, false],
  [true, false, false, true, false, true, true, true, true, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, true, true, true, true],
  [true, false, false, false, true, false, true, true, true, true, false, true, true, false, false, false],
  [false, false, true, true, false, true, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, true, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, false, true, false, false, true, true, true, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, false, true, true, false, false, false],
  [false, false, true, true, false, false, false, true, false, false, true, true, true, false, false, false],
  [false, false, true, true, false, false, true, true, false, false, true, true, true, false, true, false],
  [true, false, false, false, true, true, false, true, true, true, false, true, true, true, true, true],
  [false, false, false, true, true, false, true, true, false, false, true, true, true, false, true, false],
  [false, false, false, false, false, true, true, true, false, false, false, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, false, true, true, true, false, true],
  [true, false, false, false, true, true, true, true, false, true, false, true, true, false, false, false],
  [false, false, false, false, false, true, false, true, true, false, false, true, true, false, false, false],
  [false, false, false, false, false, false, true, true, true, false, false, true, true, true, true, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, true, true, true, false],
  [false, false, false, true, true, false, false, true, false, false, true, true, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, true, true, false, false, false],
  [false, false, true, true, false, false, false, true, false, false, true, true, true, true, false, false],
  [false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, true, true, false, false, true],
  [false, false, false, true, true, false, false, true, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, true, false, true, false, true, false, true, true, false, false, true],
  [false, false, false, false, false, false, true, true, false, true, false, true, true, true, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, true],
  [false, true, true, true, false, false, false, true, false, true, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, true],
  [true, true, true, false, false, true, false, true, true, true, false, true, true, true, false, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false],
  [false, true, true, true, false, false, true, true, false, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, true, true, false, false, true, true, true, true, true, true],
  [false, false, false, false, false, false, true, true, false, true, false, true, true, true, true, true],
  [false, true, true, true, false, true, false, true, false, false, true, true, true, true, true, true],
  [false, true, true, false, true, false, false, true, false, false, false, true, true, false, true, false],
  [false, true, true, true, true, false, false, true, false, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, false, true, true, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, false, true, true, true, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, true, false, false, true, true, true, true, true, true],
  [false, false, true, true, true, false, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, false, true, false],
  [false, true, true, false, false, false, true, false, false, false, false, true, false, false, true, false],
  [false, true, true, true, false, false, true, false, false, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true],
  [false, false, false, false, false, false, true, false, false, false, true, true, true, false, true, false],
  [false, false, false, true, false, false, true, false, false, false, true, false, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, false, true, false],
  [false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false],
  [false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false],
  [true, false, false, true, false, true, true, true, true, true, true, false, true, true, true, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true],
  [false, false, false, false, false, false, true, true, false, false, true, true, true, false, true, false],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false],
  [false, false, true, true, false, true, true, false, false, false, true, false, false, true, true, true],
  [false, false, false, true, true, true, true, false, false, false, true, false, true, true, true, true],
  [false, false, false, true, true, false, true, false, false, false, false, false, false, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, false, true, false],
  [false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, true],
  [false, false, true, true, false, false, true, true, false, false, false, true, true, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, false],
  [false, false, false, true, true, false, true, true, false, false, false, true, false, true, true, true],
  [false, false, false, false, false, true, true, true, false, false, true, true, true, false, true, false],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, false, true, false],
  [false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, false, true, false],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, false],
  [false, false, true, true, false, false, true, false, false, true, true, false, false, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true],
  [false, false, false, true, true, false, true, false, false, true, true, false, true, true, true, false],
  [false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, true],
  [false, false, false, false, false, false, true, true, false, true, true, true, true, false, true, true],
  [false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, true],
  [false, true, true, true, false, false, true, false, false, true, true, true, true, true, true, false],
  [false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false],
  [false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false],
  [false, true, true, true, false, false, true, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false],
  [false, true, true, true, false, true, true, false, false, false, true, true, true, true, true, true],
  [false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false],
  [false, true, true, false, true, false, true, false, false, false, false, true, false, false, true, false],
  [false, false, false, true, false, false, true, false, false, false, true, false, false, true, true, true],
  [false, true, true, true, true, false, true, false, false, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, false, true, true],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, true, true, true],
  [false, false, true, true, true, false, true, false, false, false, true, false, true, true, true, true],
  [false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false],
  [false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false],
  [false, true, true, true, false, true, false, false, false, false, true, true, true, false, false, false],
  [false, true, true, true, false, true, false, false, false, false, false, false, false, true, true, true],
  [false, true, true, true, false, true, false, false, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true],
  [false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, true],
  [false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false],
  [false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false],
  [false, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false],
  [false, false, true, true, false, true, true, false, false, false, true, false, false, false, true, false],
  [false, false, false, true, true, true, true, false, false, false, true, false, true, false, true, false],
  [false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true],
  [false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true],
  [false, false, true, true, false, true, false, true, false, false, false, true, true, true, false, true],
  [false, false, false, true, true, true, false, true, false, false, false, true, false, true, false, true],
  [false, false, false, false, false, true, true, true, false, false, true, true, true, true, true, true],
  [false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false],
  [false, false, false, true, true, true, false, false, false, false, true, false, true, true, false, false],
  [false, false, true, true, false, true, false, false, false, false, true, false, false, true, false, false],
  [false, false, true, true, false, true, false, false, false, true, true, false, false, true, false, false],
  [false, false, false, true, true, true, false, false, false, true, true, false, true, true, false, false],
  [false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, false],
  [false, false, false, false, false, true, false, true, false, true, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, false, false, true, true, true, true, true, true, false],
  [false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false],
  [false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false],
  [false, true, true, true, false, true, false, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true],
  [false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false],
  [false, true, true, true, false, true, true, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false],
  [false, true, true, false, true, true, false, false, false, false, false, true, false, false, true, false],
  [false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, true],
  [false, true, true, true, true, true, false, false, false, false, true, true, true, true, true, true],
  [false, false, true, true, true, true, false, false, false, false, true, false, true, true, false, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, true, false, false, false],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true],
  [false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, true, false, true, false, true, true, false, false, true, true, true, true],
  [false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, true],
  [false, false, false, false, true, false, false, true, false, false, true, true, true, false, false, false],
  [false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true],
  [true, false, false, false, true, false, true, true, true, true, false, false, true, false, false, false],
  [true, true, true, true, true, true, false, false, true, true, false, false, true, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, true, false, false, false],
  [false, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false],
  [false, false, true, true, true, false, true, false, false, false, true, false, true, false, true, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, true, true, true, true],
  [false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, false, false, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, false, false, true, true, true, false],
  [false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, true, false, false, false],
  [false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true],
  [true, true, true, true, true, true, true, false, true, true, false, false, true, true, true, true],
  [false, false, true, true, true, false, false, true, false, false, false, true, true, true, false, true],
  [false, false, false, false, true, true, false, true, false, false, true, true, true, false, false, false],
  [false, false, false, false, true, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, false, true, false, false, true, false, false, false],
  [false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false],
  [false, false, false, false, true, false, true, false, true, false, false, false, true, true, true, true],
  [false, false, false, false, true, false, false, true, true, false, true, true, true, false, false, false],
  [false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, true, false, false, false],
  [false, false, true, true, true, false, false, false, false, false, true, false, true, true, false, false],
  [false, false, true, true, true, false, false, false, false, true, true, false, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, true, false, false, true],
  [false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true],
  [false, false, false, false, true, false, true, false, false, true, false, false, true, true, true, false],
  [false, false, false, false, true, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, false, false, true, false, false, false, true, true, false, false, true, false, false, true],
  [false, true, true, true, true, false, false, false, false, true, true, true, true, true, true, false],
  [false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false],
  [false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false],
  [false, true, true, true, true, false, false, true, false, false, false, false, true, true, true, true],
  [false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true],
  [false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false],
  [false, true, true, true, true, false, true, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, true, false, true, false, false, true, false, false, true, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, true, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, true, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, false],
  [true, true, true, false, true, true, true, true, true, true, false, false, false, false, true, false],
  [true, false, false, false, true, true, true, true, true, true, false, true, false, false, false, false],
  [true, false, true, false, true, true, true, true, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, true, true, true, false, false, true, false, false, false],
  [true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, false, false, false],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, false, false, false],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, false, true, false],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false],
  [true, false, false, true, true, true, true, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true],
  [true, false, false, true, true, true, true, true, true, true, false, true, false, true, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, true, true, false],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, false],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, true, false, false],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, false, false, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, false, true, false, false, false],
  [true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false],
  [true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, false],
  [true, true, false, false, true, true, true, true, true, true, true, false, false, false, true, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false, true, false, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, true, false, true],
  [true, true, false, false, true, true, true, true, true, true, false, true, true, true, false, true],
  [true, false, false, true, true, true, true, true, true, true, true, false, false, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
  [true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, false, true, false, true, true, true],
  [false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true],
  [false, true, true, false, false, false, false, false, false, false, true, true, true, false, true, false],
  [false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, false, true, true, true],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, false, true, false],
  [true, true, true, false, false, true, true, false, true, true, false, true, false, false, true, false],
  [false, true, true, false, false, false, false, true, false, false, false, true, false, false, true, false],
  [true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, true],
  [false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true],
  [false, true, true, false, false, false, false, true, false, false, true, true, true, false, true, false],
  [false, true, true, false, false, false, true, false, false, false, false, true, false, true, true, true],
  [true, true, true, false, true, false, true, true, true, true, false, true, false, false, true, false],
  [false, true, true, true, false, true, false, false, false, false, true, true, false, true, true, true],
  [true, true, true, true, true, true, false, false, true, true, false, true, false, false, true, false],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, false, true, false],
  [true, true, true, false, true, true, false, true, true, true, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, false],
  [false, true, true, true, false, false, true, false, false, false, true, true, false, false, true, false],
  [true, true, true, false, true, true, false, true, true, true, false, true, false, true, true, true],
  [false, true, true, true, true, false, true, false, false, false, true, true, true, false, true, false],
  [false, true, true, false, false, true, true, false, false, false, false, true, false, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, false, true, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, false, true, false, true, true, false],
  [false, true, true, true, true, false, false, false, false, false, false, true, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, false, true, false, true, true, true],
  [true, true, true, false, true, true, true, false, true, true, true, true, true, false, true, false],
  [false, true, true, true, true, false, false, true, false, false, false, true, false, true, true, true],
  [false, true, true, false, false, true, false, true, false, false, true, true, true, false, true, false],
  [false, true, true, false, false, false, true, true, false, false, true, true, true, true, true, true],
  [true, true, true, false, true, true, true, true, false, true, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, true, false, true, true, false, true, true, true],
  [false, true, true, false, false, true, false, false, true, false, false, true, false, false, true, false],
  [false, true, true, false, false, false, true, false, true, false, false, true, false, true, true, true],
  [false, true, true, false, false, false, false, true, true, false, true, true, true, false, true, false],
  [false, true, true, false, false, false, true, false, false, false, false, true, false, true, true, false],
  [true, true, true, false, true, true, true, true, true, false, false, true, false, false, true, false],
  [false, true, true, true, false, false, false, false, false, false, true, true, false, true, true, false],
  [false, true, true, true, false, false, false, false, false, true, true, true, false, true, true, false],
  [true, true, true, false, true, true, true, true, true, false, false, true, false, false, true, true],
  [false, true, true, false, false, true, false, false, false, true, false, true, false, false, true, true],
  [false, true, true, false, false, false, true, false, false, true, false, true, false, true, true, false],
  [false, true, true, false, false, false, false, true, false, true, true, true, true, false, true, true],
  [false, true, true, false, false, false, false, false, true, true, false, true, false, false, true, true],
  [false, true, true, true, false, false, false, true, false, false, false, true, false, true, true, true],
  [false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false],
  [true, true, true, false, true, true, true, false, true, true, true, true, false, false, true, false],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, true, true, true],
  [true, true, true, false, true, true, false, true, true, true, false, true, true, true, true, true],
  [false, true, true, false, false, false, true, false, false, true, false, true, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, false, true, true, true],
  [false, true, true, true, false, false, true, false, false, false, true, true, false, true, true, true],
  [true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true],
  [true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true],
  [true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, true],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, true, false, true],
  [true, true, true, true, false, false, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, true, false, true, false, true, true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, false],
  [true, true, true, true, false, true, true, true, false, true, true, true, true, false, true, false],
  [true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, false, false, false],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, true, false, true],
  [true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, false],
  [false, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true],
  [false, true, true, true, true, true, false, false, false, false, true, true, true, true, false, true],
  [true, true, true, true, true, true, false, false, true, true, true, true, true, false, false, false],
  [true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, true],
  [false, true, true, true, true, false, false, true, false, false, true, true, true, true, false, true],
  [false, true, true, true, false, true, false, true, false, false, true, true, true, false, false, false],
  [true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true],
  [false, true, true, true, true, false, false, false, true, false, true, true, true, true, false, true],
  [false, true, true, true, false, true, false, false, true, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, true, true, false, true, true, true, false, false, false],
  [false, true, true, true, true, false, false, false, false, false, true, true, true, true, false, false],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, false, false, false, false, true, true, true, true, false, false],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false],
  [true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true],
  [false, true, true, true, true, false, false, false, false, true, true, true, true, true, false, false],
  [false, true, true, true, false, true, false, false, false, true, true, true, true, false, false, true],
  [false, true, true, true, false, false, false, true, false, true, true, true, true, false, false, true],
  [false, true, true, true, false, false, false, false, true, true, true, true, true, false, false, true],
  [true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true],
  [true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true],
  [false, true, true, true, true, false, false, false, false, true, true, true, true, true, false, true],
  [false, true, true, true, false, false, false, false, false, true, true, true, true, true, false, true],
  [false, true, true, true, false, false, false, false, false, false, true, false, true, true, true, true],
  [false, true, true, true, false, false, false, false, false, false, true, false, false, true, true, true],
  [true, true, true, true, false, false, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, false, true, true, false, false, false, true, true, true],
  [true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, false, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, true, false, false, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true],
  [false, true, true, true, true, false, false, false, false, false, true, false, true, true, true, true],
  [true, true, true, true, true, false, true, true, true, true, false, false, false, true, true, true],
  [false, true, true, true, false, true, false, false, false, false, true, false, false, true, true, true],
  [false, true, true, true, true, true, false, false, false, false, true, false, true, true, true, true],
  [true, true, true, true, true, true, false, false, true, true, false, false, false, true, true, true],
  [true, true, true, true, true, true, false, true, true, true, false, false, false, true, true, true],
  [false, true, true, true, false, false, true, false, false, false, true, false, false, true, true, true],
  [false, true, true, true, true, false, true, false, false, false, true, false, true, true, true, true],
  [false, true, true, true, false, true, true, false, false, false, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, true],
  [false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, true, false, true, false, false, false, true, true, true],
  [false, true, true, true, false, false, false, false, true, false, true, false, false, true, true, true],
  [false, true, true, true, true, false, false, false, true, false, true, false, true, true, true, true],
  [false, true, true, true, false, true, false, false, true, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, true, false, true, false, false, false, false, true, true, true],
  [true, true, true, true, true, true, true, true, true, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, false, false, false, true, true, false, false, true, true, true],
  [false, true, true, true, true, false, false, false, false, true, true, false, true, true, true, true],
  [false, true, true, true, false, true, false, false, false, true, false, false, false, true, true, true],
  [false, true, true, true, false, false, true, false, false, true, false, false, false, true, true, true],
  [false, true, true, true, false, false, false, false, true, true, false, false, false, true, true, true],
  [true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true],
  [true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, false],
  [true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false],
  [true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, false],
  [true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, false],
  [true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false],
  [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false],
  [false, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false],
  [false, true, true, true, false, true, false, true, false, false, true, true, true, true, true, false],
  [false, true, true, true, false, true, false, false, true, false, true, true, true, true, true, false],
  [false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true],
  [true, true, true, false, false, false, true, true, true, true, false, true, false, false, true, true],
  [true, true, true, false, false, true, false, true, true, true, false, true, false, false, false, true],
  [true, true, true, false, false, true, true, false, true, true, false, false, false, false, true, true],
  [true, true, true, false, false, true, true, true, false, true, false, true, false, false, true, true],
  [false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true],
  [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, false, false, true],
  [false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, true],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, false, false, true],
  [true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, true],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, true],
  [true, false, false, false, true, true, false, true, true, true, false, false, false, false, false, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, true],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, true],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, false, true, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true],
  [false, false, false, false, false, true, false, true, false, false, true, true, true, false, false, true],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true],
  [true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true],
  [true, true, false, false, true, true, true, false, true, true, true, false, false, false, true, true],
  [true, true, true, false, false, true, true, true, true, true, true, true, true, false, true, true],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, false, false, true],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true],
  [false, true, true, false, true, false, false, false, false, false, false, true, false, false, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, true, true, true, true, false, true],
  [false, false, true, true, false, false, false, false, false, false, true, true, true, true, false, true],
  [true, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false],
  [true, true, true, false, false, true, false, true, true, true, true, true, true, false, false, false],
  [true, true, true, false, false, true, true, true, false, true, true, true, true, false, true, false],
  [true, true, true, false, false, true, true, true, true, false, true, true, true, false, true, false],
  [true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false],
  [false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, true],
  [false, false, false, false, false, false, true, false, false, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, false, true, true, true, true, false, true],
  [true, false, false, false, true, false, true, true, true, true, true, true, true, false, false, false],
  [false, false, true, true, false, true, false, false, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, true, false, false, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, true, true, true, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false],
  [false, false, true, true, false, false, true, false, false, false, true, true, true, false, true, false],
  [true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, false, false, false, true, true, true, false, true, false],
  [false, false, false, false, false, true, true, false, false, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, false, true, true, true, true, false, false, false],
  [false, false, true, true, false, false, false, false, true, false, true, true, true, true, false, true],
  [false, false, false, true, true, false, false, false, true, false, true, true, true, true, false, true],
  [false, false, false, false, false, true, false, false, true, false, true, true, true, false, false, false],
  [false, false, false, false, false, false, true, false, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, false, true, false, false, false, true, true, true, true, true, false],
  [false, false, false, true, true, false, false, false, false, false, true, true, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, true, true, true, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false],
  [false, false, true, true, false, false, false, false, false, true, true, true, true, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, true, true, true, false, false, true],
  [false, false, false, true, true, false, false, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, true, false, false, false, true, true, true, true, false, false, true],
  [false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true],
  [true, true, true, false, false, true, true, true, true, false, true, true, true, false, true, true],
  [true, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true],
  [true, true, true, false, false, true, false, true, true, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false],
  [true, true, false, false, true, true, false, true, true, true, true, true, true, true, false, true],
  [true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, true],
  [false, true, true, false, true, false, false, false, false, false, true, true, true, false, true, false],
  [false, false, false, true, true, false, false, false, false, true, true, true, true, true, false, true],
  [false, false, false, true, true, false, true, false, false, false, true, true, true, true, true, true],
  [false, false, true, true, false, false, false, false, false, true, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, false, false, false, true, true, true, true, true, true],
  [false, false, true, true, true, false, false, false, false, false, true, true, true, true, false, true],
  [false, false, false, true, false, false, false, false, false, false, true, false, true, true, true, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true],
  [true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, false, false, true, true, false, true, true, false, false, false, true, true, true],
  [true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, true],
  [true, true, true, false, false, true, true, true, true, false, false, true, false, true, true, true],
  [false, false, false, false, false, false, false, true, false, false, false, true, false, true, true, true],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, true, true, true],
  [false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true],
  [false, false, true, false, true, false, false, false, false, false, false, false, true, true, true, true],
  [false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, true],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, true, true, true],
  [false, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true],
  [false, false, false, true, true, true, false, false, false, false, true, false, true, true, true, true],
  [false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, true, false, false, false, true, true, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, false, true, false, true, true, true],
  [false, false, false, false, false, true, false, true, false, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, true, false, true, false, true, true, true, true],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, true, true, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, true, true, true],
  [false, false, false, false, false, true, false, false, false, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, true, false, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, true],
  [true, true, true, false, false, true, true, false, true, true, true, false, true, true, true, true],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, true],
  [true, true, false, false, true, true, true, false, true, true, true, false, false, true, true, true],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true],
  [false, true, true, false, true, false, false, false, false, false, false, true, false, true, true, true],
  [false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, true, true, true, true, true, true],
  [false, false, true, true, false, false, false, true, false, false, true, true, true, true, true, true],
  [false, false, true, true, true, false, false, false, false, false, true, false, true, true, true, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true],
  [true, true, true, true, true, false, true, false, true, true, true, false, true, true, true, true],
  [true, false, false, true, true, false, true, true, true, true, true, false, true, true, false, true],
  [false, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true],
  [true, true, true, true, true, true, false, false, true, true, true, false, true, true, false, true],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, true, false, true],
  [true, false, false, true, true, true, false, true, true, true, true, false, true, true, false, true],
  [false, false, true, true, false, false, true, false, false, false, true, false, true, true, true, true],
  [true, false, false, true, true, true, false, true, true, true, true, false, true, true, true, true],
  [false, false, false, true, false, true, true, false, false, false, true, false, true, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true],
  [true, false, false, true, true, true, true, false, true, true, true, false, true, true, false, true],
  [true, false, false, true, true, true, true, false, true, true, true, true, true, true, false, true],
  [false, false, false, true, false, true, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, true, false, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, false, true, true, true, true, true, false, true, true, false, true, true, false, true],
  [false, false, true, true, false, false, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, true, false, true, false, false, true, false, true, false, true, true, false, true],
  [false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, true],
  [false, false, false, true, false, false, false, true, true, false, true, true, true, true, false, true],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, true],
  [false, false, true, true, false, false, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, true, false, true, false, false, false, true, true, false, true, true, false, true],
  [false, false, false, true, false, false, true, false, false, true, true, false, true, true, true, true],
  [false, false, false, true, false, false, false, true, false, true, true, true, true, true, false, true],
  [false, false, false, true, false, false, false, false, true, true, true, false, true, true, false, true],
  [false, false, false, true, false, false, false, true, false, false, true, false, true, true, false, true],
  [false, true, true, true, false, false, false, true, false, false, true, false, true, true, true, true],
  [false, false, false, true, false, false, true, false, false, false, true, false, true, true, false, true],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, true, false, true],
  [true, true, true, true, false, false, true, true, true, true, true, true, false, true, true, true],
  [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true],
  [true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true],
  [true, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, false, true, true, false, true, true, true],
  [false, false, true, true, false, false, false, true, false, false, true, true, false, true, false, true],
  [true, false, true, true, false, true, true, true, true, true, true, false, false, true, false, true],
  [true, false, true, true, false, true, true, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, true, false, true, false, true, true, true, false, false, true, true, true],
  [true, false, true, true, true, false, true, true, true, true, true, false, false, true, false, true],
  [true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, true],
  [true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, true],
  [true, false, true, true, true, true, false, true, true, true, true, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true],
  [true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true],
  [true, false, true, true, true, true, true, false, true, true, true, false, false, true, false, true],
  [true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true],
  [false, false, true, true, true, false, false, true, false, false, true, true, false, true, false, true],
  [true, false, true, true, true, true, true, true, false, true, true, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, true, false, true],
  [false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, true],
  [false, true, true, true, false, false, false, true, false, false, true, false, false, true, true, true],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, true],
  [false, true, true, true, true, false, false, false, false, false, true, true, false, true, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true],
  [true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, true, true, true, true, false, true, false, true, true, true],
  [true, true, true, true, false, false, true, true, true, true, true, true, false, false, true, false],
  [true, true, true, true, false, false, true, true, true, true, false, true, true, true, true, true],
  [true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, false],
  [true, true, true, true, false, false, true, true, true, true, true, true, false, true, true, false],
  [true, true, true, false, false, false, true, true, true, true, true, true, true, false, true, true],
  [true, true, true, false, false, false, true, true, true, true, true, true, false, false, true, false],
  [true, true, true, false, true, true, true, true, true, true, true, true, false, false, true, false],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, false, false, false],
  [true, true, true, true, true, true, false, true, true, true, false, true, false, false, false, false],
  [true, true, true, false, true, true, false, true, true, true, false, true, false, false, false, false],
  [true, true, true, true, false, true, false, true, true, true, true, true, false, false, false, false],
  [true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true],
  [true, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true],
  [true, true, true, true, false, true, false, true, true, true, false, true, true, true, false, true],
  [true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, true, true, false],
  [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, false],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, false, false, true],
  [true, true, true, false, false, true, false, true, true, true, true, true, true, false, false, true],
  [true, true, true, false, false, true, false, true, true, true, true, true, false, false, false, false],
  [true, true, true, false, false, true, true, true, true, true, false, false, false, false, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false],
  [true, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false],
  [true, true, true, false, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, true, true, false, false, true, true, false, true, true, false, false, false, true, true, false],
  [true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, false],
  [true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, false],
  [true, true, true, false, true, true, true, true, true, true, false, false, false, false, true, true],
  [true, true, true, false, false, true, true, false, true, true, true, false, false, false, true, false],
  [true, true, true, false, true, true, true, false, true, true, true, false, false, false, true, false],
  [true, true, true, true, false, true, true, true, false, true, true, true, false, false, true, false],
  [true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, false],
  [true, true, true, true, false, true, true, true, false, true, true, true, false, true, true, false],
  [true, true, true, false, false, true, true, true, false, true, true, true, true, false, true, true],
  [true, true, true, false, false, true, true, true, false, true, true, true, false, false, true, false],
  [true, true, true, true, false, true, true, true, true, false, true, true, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false],
  [true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, true],
  [true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, false, true, true, true, true, true, true],
  [true, true, true, false, false, true, true, true, true, false, false, true, false, true, true, false],
  [true, true, true, true, false, true, true, true, true, false, true, true, false, true, true, false],
  [true, true, true, false, false, true, true, true, true, false, true, true, false, false, true, false],
  [true, false, false, false, false, true, true, true, true, true, false, true, false, false, false, false],
  [false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, false, true, true, true],
  [true, false, false, false, true, false, true, true, true, true, false, true, false, false, false, false],
  [false, false, true, true, false, true, false, true, false, false, true, true, false, true, false, true],
  [true, false, false, false, true, true, false, true, true, true, false, true, false, false, false, false],
  [false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false],
  [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, false],
  [true, false, false, false, true, true, false, true, true, true, false, true, false, true, true, true],
  [false, false, false, false, false, true, true, true, false, false, false, true, false, true, true, true],
  [false, false, true, true, false, false, false, true, false, false, false, true, false, true, false, true],
  [true, false, false, false, true, true, true, true, false, true, false, true, false, false, false, false],
  [false, false, true, true, false, false, false, true, true, false, true, true, false, true, false, true],
  [false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, true, true, true, false, false, true, false, true, true, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, true, false, false, false, false],
  [false, false, true, true, false, false, false, true, false, false, true, true, false, true, false, false],
  [false, false, true, true, false, false, false, true, false, true, true, true, false, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, true, false, false, false, true],
  [false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, true],
  [false, false, false, false, false, false, true, true, false, true, false, true, false, true, true, false],
  [false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true],
  [false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true],
  [false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, true, true, false, true, false, true, false, true, true, true],
  [false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false],
  [false, true, true, false, true, false, false, true, false, false, false, true, false, false, true, false],
  [false, false, false, true, false, false, false, true, false, false, true, true, false, true, false, true],
  [true, false, false, false, true, true, true, true, true, true, false, true, false, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, false, true, false, true, true, true],
  [false, false, true, true, false, false, false, true, false, true, true, true, false, true, false, true],
  [false, false, true, true, false, false, true, true, false, false, true, true, false, true, true, true],
  [true, false, true, false, false, true, true, true, true, true, false, false, false, false, false, false],
  [true, false, true, true, false, true, true, true, true, true, true, false, false, false, false, false],
  [true, false, true, true, false, true, true, true, true, true, true, false, false, false, true, false],
  [true, false, true, true, false, true, true, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, false, true, true, true, true, true, false, true, true, true, false, true],
  [true, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, true, true, false],
  [true, false, true, true, false, true, true, true, true, true, true, false, false, true, false, false],
  [true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, true],
  [true, false, false, false, false, true, true, true, true, true, true, false, true, false, false, false],
  [true, true, true, false, false, true, true, true, true, true, true, false, true, false, true, false],
  [true, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false],
  [true, false, false, false, false, true, true, true, true, true, false, false, false, true, false, true],
  [true, true, true, false, false, true, true, true, true, true, false, true, false, true, false, true],
  [true, false, false, true, false, true, true, true, true, true, true, false, false, true, false, true],
  [true, false, true, true, false, true, true, true, true, true, true, true, true, true, false, true],
  [true, false, true, true, false, true, true, true, true, true, true, false, false, true, true, true],
  [false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true],
  [false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false],
  [false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, true],
  [true, false, true, false, true, false, true, true, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, false, true, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, false, true, true, true, false, false, false, true, true, true],
  [false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, true],
  [false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true],
  [true, false, true, false, true, true, true, false, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, false, true, true, true, true, true, false, false, false],
  [false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, true],
  [false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false],
  [false, false, true, false, false, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, true, false, true, true, true, true, false, true, false, false, false, false, false, false],
  [false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, true],
  [false, false, true, false, false, false, false, true, true, false, true, true, true, false, false, false],
  [false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false],
  [true, false, true, false, true, true, true, true, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, true, true, false, false, false, false, false, false, true],
  [false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true],
  [false, false, true, false, false, false, true, false, false, true, false, false, false, true, true, false],
  [false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true],
  [false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false],
  [false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true],
  [false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, true, false, false, true, false, false, false, true, true, true],
  [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, true, true, true, false, false, false, false, false, true],
  [true, false, true, false, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, false, true, false, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, false],
  [false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, true],
  [false, false, true, false, true, false, false, true, false, false, true, true, true, false, false, false],
  [false, false, true, false, true, false, true, false, false, false, false, false, true, true, true, true],
  [true, false, true, false, true, false, true, true, true, true, false, false, true, false, false, false],
  [true, false, true, false, true, true, false, true, true, true, false, false, true, false, false, false],
  [true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, true],
  [false, false, true, false, true, true, true, false, false, false, false, false, true, true, true, true],
  [true, false, true, false, true, true, true, false, true, true, false, false, true, false, false, false],
  [false, false, true, false, true, true, false, true, false, false, true, true, true, false, false, false],
  [false, false, true, false, true, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, true, false, true, true, true, true, false, true, false, false, true, false, false, false],
  [false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, false],
  [false, false, true, false, true, false, true, false, true, false, false, false, true, true, true, true],
  [false, false, true, false, true, false, false, true, true, false, true, true, true, false, false, false],
  [false, false, true, false, true, false, true, false, false, false, false, false, true, true, true, false],
  [true, false, true, false, true, true, true, true, true, false, false, false, true, false, false, false],
  [true, false, true, false, true, true, true, true, true, false, false, false, true, false, false, true],
  [false, false, true, false, true, true, false, false, false, true, false, false, true, false, false, true],
  [false, false, true, false, true, false, true, false, false, true, false, false, true, true, true, false],
  [false, false, true, false, true, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, true, false, true, false, false, false, true, true, false, false, true, false, false, true],
  [false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false],
  [false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, false],
  [false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true],
  [false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false],
  [false, false, true, false, true, false, true, false, false, true, false, false, true, true, true, true],
  [true, false, true, false, true, true, true, true, true, true, false, false, true, false, false, true],
  [true, false, true, false, true, true, true, true, true, true, false, false, true, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false],
  [true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true],
  [true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true],
  [true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true],
  [true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, true],
  [true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, false],
  [false, false, false, true, true, false, false, false, false, true, true, false, true, false, false, true],
  [false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true],
  [false, false, true, true, false, false, true, false, false, true, true, false, false, false, true, true],
  [false, false, false, true, true, false, true, false, false, true, true, false, true, false, true, true],
  [false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true],
  [false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true],
  [false, true, true, true, false, false, true, false, false, true, true, true, true, false, false, true],
  [false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true],
  [false, true, true, false, true, false, false, false, false, true, false, true, false, false, true, true],
  [false, false, false, false, false, false, true, true, false, false, true, true, true, true, true, false],
  [false, false, false, false, false, false, true, true, false, true, true, true, true, true, true, false],
  [false, false, false, false, false, false, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, false, false, false, true, true, false, false, true, true, true, false, false, false],
  [false, true, true, false, true, false, false, true, false, false, true, true, true, false, true, false],
  [false, false, false, false, false, false, true, false, false, false, true, false, true, true, true, true],
  [false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true],
  [false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true],
  [false, true, true, false, true, false, true, false, false, false, false, true, false, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, true, false, true, true, false, true],
  [false, true, true, true, true, false, false, true, false, false, true, false, true, true, true, true],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, true, false, true],
  [false, true, true, true, true, false, true, false, false, false, true, true, true, true, false, true],
  [true, false, false, true, true, false, true, true, true, true, true, false, true, false, false, false],
  [true, false, true, true, true, false, true, true, true, true, true, false, false, false, false, false],
  [true, false, true, true, true, false, true, true, true, true, true, false, false, false, true, false],
  [true, false, false, true, true, false, true, true, true, true, true, false, true, false, true, false],
  [true, false, false, true, true, false, true, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, true, false, true, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, true, false, true, true, true, true, false, true, true, true, false, true],
  [true, false, false, true, true, false, true, true, true, true, false, true, false, true, false, true],
  [true, false, false, false, true, false, true, true, true, true, true, true, true, true, true, true],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, true, true, false],
  [true, false, false, true, true, false, true, true, true, true, true, false, true, true, false, false],
  [true, false, true, true, true, false, true, true, true, true, true, false, false, true, false, false],
  [true, false, false, false, true, false, true, true, true, true, true, true, true, false, false, true],
  [true, false, false, false, true, false, true, true, true, true, true, false, true, false, false, false],
  [true, false, false, false, true, false, true, true, true, true, true, false, false, false, false, false],
  [true, false, false, false, true, false, true, true, true, true, false, false, false, true, false, true],
  [true, false, false, true, true, false, true, true, true, true, true, false, false, true, false, true],
  [true, false, false, true, true, false, true, true, true, true, true, true, true, true, false, true],
  [true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true],
  [true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, true],
  [true, false, true, true, true, false, true, true, true, true, true, false, false, true, true, true],
  [true, false, true, true, true, false, true, true, true, true, true, false, true, true, false, true],
  [false, false, true, true, true, true, true, false, false, false, true, false, true, true, true, true],
  [false, false, true, true, true, true, false, false, false, false, true, false, false, true, false, true],
  [false, false, true, true, true, true, false, true, false, false, true, true, false, true, false, true],
  [false, false, true, true, false, true, true, true, false, false, true, true, true, true, true, true],
  [false, false, true, true, true, true, false, false, true, false, true, false, true, true, false, true],
  [false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true],
  [false, false, true, true, false, true, false, true, true, false, true, true, true, true, false, true],
  [false, false, true, true, true, true, false, false, false, true, true, false, true, true, false, true],
  [false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, true],
  [false, false, true, true, false, true, false, true, false, true, true, true, true, true, false, true],
  [false, false, true, true, false, true, false, false, true, true, true, false, false, true, false, true],
  [false, false, true, true, false, true, false, true, false, false, true, false, false, true, false, true],
  [false, true, true, true, false, true, false, true, false, false, true, false, false, true, true, true],
  [false, false, true, true, false, true, true, false, false, false, true, false, false, true, false, true],
  [false, true, true, true, false, true, true, false, false, false, true, true, true, true, false, true],
  [false, true, true, true, true, true, false, false, false, false, true, true, false, true, true, true],
  [false, false, true, true, true, true, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, true, true, true, true, true, false, false, true, true, true, true, true, true],
  [false, false, false, true, true, true, true, false, true, false, true, false, true, true, true, true],
  [false, false, false, true, true, true, false, true, true, false, true, true, true, true, false, true],
  [false, false, false, true, true, true, true, false, false, true, true, false, true, true, true, true],
  [false, false, false, true, true, true, false, true, false, true, true, true, true, true, false, true],
  [false, false, false, true, true, true, false, false, true, true, true, false, true, true, false, true],
  [false, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true],
  [false, true, true, true, true, true, false, false, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, true, false, true, false, false, true, false, true, true, false, true],
  [false, true, true, true, true, true, false, true, false, false, true, false, true, true, true, true],
  [false, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true],
  [false, false, false, true, true, true, true, false, false, false, true, false, true, true, false, true],
  [false, true, true, true, true, true, true, false, false, false, true, true, true, true, false, true],
  [false, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true],
  [true, true, true, true, true, true, false, false, true, true, true, false, true, false, false, false],
  [true, true, true, true, true, true, false, true, true, true, false, false, false, false, false, false],
  [true, true, true, true, true, true, false, false, true, true, true, false, false, false, false, false],
  [true, true, true, true, true, true, false, false, true, true, false, false, false, true, false, true],
  [true, true, true, true, true, true, true, false, true, true, false, false, false, false, false, false],
  [true, true, true, true, true, true, false, false, true, true, true, false, true, true, false, false],
  [true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, false],
  [true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true],
  [true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true],
  [true, true, true, true, true, true, false, true, false, true, true, true, true, true, false, false],
  [true, true, true, true, true, true, false, true, true, false, true, true, true, true, false, false],
  [true, false, false, true, true, true, false, true, true, true, true, false, true, false, false, false],
  [true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, false],
  [true, false, false, true, true, true, true, false, true, true, true, false, true, false, false, false],
  [true, false, false, true, true, true, true, false, true, true, true, true, true, false, false, false],
  [false, false, false, true, true, true, false, true, false, false, true, true, true, false, false, false],
  [true, false, false, true, true, true, true, true, false, true, true, false, true, false, false, false],
  [false, false, false, true, true, true, false, false, true, false, true, false, true, false, false, false],
  [false, false, false, true, true, false, false, true, true, false, true, true, true, false, false, false],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, false, false, false],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, false, false, true],
  [false, false, false, true, true, true, false, false, false, true, true, false, true, false, false, true],
  [false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, false, true, true, false, false, false, true, true, true, false, true, false, false, true],
  [true, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true],
  [true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true],
  [false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, false],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, false, false, false],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, false, false, true],
  [true, false, false, true, true, true, true, true, true, true, true, true, true, false, false, false],
  [true, false, true, true, true, true, false, true, true, true, true, false, false, false, false, false],
  [true, false, false, true, true, true, false, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, true, true, false, true, true, true, false, false, false, true, false, true],
  [true, false, true, true, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, false, false, true, true, true, false, true, true, true, false, true, false, true, false, true],
  [true, false, false, true, true, true, false, true, true, true, true, false, true, true, false, false],
  [true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false],
  [true, false, false, false, true, true, false, true, true, true, true, true, true, false, false, true],
  [true, false, false, false, true, true, false, true, true, true, true, false, true, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, true, false, false, false, false, false],
  [true, false, false, false, true, true, false, true, true, true, false, false, false, true, false, true],
  [true, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true],
  [true, false, false, true, true, true, false, true, true, true, true, false, false, true, false, true],
  [true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true],
  [true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
  [true, false, true, true, true, true, false, true, true, true, true, false, true, true, false, true],
  [true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, false],
  [true, false, true, true, true, true, true, false, true, true, true, false, false, false, false, false],
  [true, false, true, true, true, true, true, false, true, true, true, true, true, false, false, false],
  [false, false, true, true, false, true, false, true, false, false, true, true, true, false, false, false],
  [true, false, true, true, true, true, true, true, false, true, true, false, false, false, false, false],
  [false, false, true, true, false, true, false, false, true, false, true, false, false, false, false, false],
  [false, false, true, true, false, false, false, true, true, false, true, true, true, false, false, false],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, false, false, false],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, false, false, true],
  [false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, true],
  [false, false, true, true, false, false, false, true, false, true, true, true, true, false, false, true],
  [false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, true],
  [true, true, true, true, false, true, true, true, true, false, true, true, false, false, true, true],
  [true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, false],
  [true, true, true, true, false, true, true, false, true, true, true, false, true, false, true, false],
  [false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, false],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false],
  [false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false],
  [false, true, true, true, true, false, false, false, false, false, true, true, false, false, true, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, false, false, true],
  [true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false],
  [false, false, true, true, true, false, true, false, false, false, true, false, false, true, true, true],
  [true, false, true, true, true, true, true, false, true, true, true, false, false, false, true, false],
  [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, false],
  [false, false, true, true, true, false, true, true, false, false, true, true, false, true, true, true],
  [false, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false],
  [true, false, true, true, true, true, true, true, false, true, true, false, false, false, true, false],
  [false, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true],
  [false, false, true, true, false, true, true, false, true, false, true, false, false, false, true, false],
  [false, false, true, true, false, false, true, true, true, false, true, true, true, false, true, false],
  [false, false, true, true, true, false, true, false, false, false, true, false, true, true, true, false],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, false, true, false],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, false, true, true],
  [false, false, true, true, true, false, true, false, false, true, true, false, true, true, true, false],
  [false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true],
  [false, false, true, true, false, false, true, true, false, true, true, true, true, false, true, true],
  [false, false, true, true, false, false, true, false, true, true, true, false, false, false, true, true],
  [false, false, true, true, false, false, true, false, false, false, true, false, true, false, true, false],
  [false, false, true, true, false, false, true, true, false, false, true, false, false, false, true, false],
  [false, true, true, true, false, false, true, true, false, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, true, false, false, false, true, false, false, false, true, false],
  [false, true, true, true, true, false, true, false, false, false, true, true, false, false, true, false],
  [false, false, true, true, true, false, true, false, false, true, true, false, true, true, true, true],
  [false, false, true, true, true, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, true, true, false, false, false, true, true],
  [true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
  [true, false, false, true, true, true, false, true, true, true, false, false, false, true, true, true],
  [true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, true],
  [true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, true],
  [true, false, false, true, true, true, false, true, true, true, false, true, false, true, true, true],
  [true, false, false, false, true, true, false, true, true, true, true, false, true, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true],
  [true, false, false, false, true, true, false, true, true, true, true, false, false, true, true, true],
  [true, true, false, false, true, true, true, true, true, true, true, false, false, true, true, true],
  [true, false, false, true, true, true, false, true, true, true, true, false, false, true, true, true],
  [true, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true],
  [true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
  [true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true],
  [true, false, false, true, true, true, true, false, true, true, true, false, true, false, true, false],
  [true, false, false, true, true, true, true, false, true, true, true, true, true, false, true, false],
  [false, false, false, true, true, true, true, true, false, false, true, true, true, false, true, false],
  [true, false, false, true, true, true, true, true, false, true, true, false, true, false, true, false],
  [false, false, false, true, true, true, true, false, true, false, true, false, true, false, true, false],
  [false, false, false, true, true, false, true, true, true, false, true, true, true, false, true, false],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, false, true, false],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, false, true, true],
  [false, false, false, true, true, true, true, false, false, true, true, false, true, false, true, true],
  [false, false, false, true, true, false, true, true, false, true, true, true, true, false, true, true],
  [false, false, false, true, true, false, true, false, true, true, true, false, true, false, true, true],
  [false, true, true, true, true, false, true, false, false, true, true, true, true, true, true, false],
  [false, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, true, false, false, true, false, true, false, true, false],
  [false, true, true, true, true, false, true, true, false, false, true, false, true, true, true, true],
  [false, true, true, true, true, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, false, true, false, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, false],
  [false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true],
  [false, false, true, true, false, true, true, false, false, false, false, false, false, true, true, true],
  [false, false, true, true, false, true, true, true, false, false, false, true, true, true, true, true],
  [false, false, false, true, true, true, true, true, false, false, false, true, false, true, true, true],
  [false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, true, true, true, false, true, true, true, true, true, true, true],
  [false, false, false, false, false, true, true, false, true, true, false, false, false, true, true, true],
  [false, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true],
  [false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, true, true, false, false, false, true, false, true, true, true, true],
  [false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, true],
  [false, true, true, true, false, true, true, true, false, false, false, false, false, true, true, true],
  [false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, true],
  [false, true, true, true, false, true, true, true, false, false, true, true, true, true, true, true],
  [false, false, false, false, true, true, true, false, false, false, false, false, false, true, true, true],
  [false, true, true, false, true, true, true, false, false, false, false, true, false, true, true, true],
  [false, false, false, true, false, true, true, false, false, false, true, false, false, true, true, true],
  [true, true, true, true, true, true, true, true, true, false, false, false, false, true, true, false],
  [true, false, false, true, true, true, true, false, true, true, false, false, false, true, false, true],
  [true, false, false, true, true, true, true, true, false, true, false, false, false, true, false, true],
  [false, false, true, true, true, false, false, false, true, false, true, false, false, true, false, true],
  [false, false, false, true, true, true, false, false, true, false, false, false, false, true, false, true],
  [false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true],
  [true, false, false, true, true, true, true, true, true, false, false, false, false, true, false, true],
  [false, false, true, true, true, false, false, false, false, true, true, false, false, true, false, true],
  [false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, true],
  [false, false, false, true, true, false, true, false, false, true, false, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, true, true, false, false, false, true, false, true],
  [false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, true],
  [false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true],
  [false, false, false, true, true, false, false, false, false, false, true, false, false, true, false, true],
  [false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, true],
  [true, false, false, true, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, false, true, true, true, true, true, false, true, true, false, false, false, true, false, true],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, true, true, false],
  [true, false, false, true, true, true, true, false, true, true, true, false, true, true, false, false],
  [true, false, true, true, true, true, true, false, true, true, true, false, false, true, false, false],
  [true, false, false, false, true, true, true, false, true, true, true, false, true, false, false, false],
  [true, false, false, false, true, true, true, false, true, true, true, false, false, false, false, false],
  [true, false, false, false, true, true, true, false, true, true, false, false, false, true, false, true],
  [true, false, false, true, true, true, true, false, true, true, true, false, false, true, false, true],
  [true, false, false, true, true, true, true, false, true, true, true, false, true, true, true, true],
  [true, false, true, true, true, true, true, false, true, true, true, false, false, true, true, true],
  [true, false, true, true, true, true, true, false, true, true, true, false, true, true, false, true],
  [true, false, true, true, true, true, true, true, false, true, false, false, false, true, false, true],
  [false, false, true, true, false, true, false, false, true, false, false, false, false, true, false, true],
  [false, false, true, true, false, false, true, false, true, false, false, false, false, true, true, true],
  [true, false, true, true, true, true, true, true, true, false, false, false, false, true, false, true],
  [false, false, true, true, false, true, false, false, false, true, false, false, false, true, false, true],
  [false, false, true, true, false, false, true, false, false, true, false, false, false, true, true, true],
  [false, false, true, true, false, false, false, false, true, true, false, false, false, true, false, true],
  [false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, true],
  [false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true],
  [true, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true],
  [true, false, true, true, true, true, true, true, false, true, false, true, true, true, false, true],
  [false, false, true, true, true, false, false, true, true, false, true, true, true, true, false, true],
  [false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, true],
  [false, false, true, true, false, false, true, true, true, false, false, true, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, false, false, true, true, true, false, true],
  [false, false, true, true, true, false, false, true, false, true, true, true, true, true, false, true],
  [false, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true],
  [false, false, true, true, false, false, true, true, false, true, false, true, true, true, true, true],
  [false, false, true, true, false, false, false, true, true, true, false, true, true, true, false, true],
  [false, false, true, true, false, false, true, true, false, false, false, true, true, true, false, true],
  [false, true, true, true, false, false, true, true, false, false, true, true, true, true, false, true],
  [false, true, true, true, true, false, false, true, false, false, false, true, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, true, true, false],
  [true, false, false, true, true, true, true, false, true, true, true, true, true, true, false, false],
  [true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, false],
  [true, false, false, false, true, true, true, false, true, true, true, true, true, true, false, true],
  [true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true],
  [true, false, false, true, true, true, true, false, true, true, true, true, true, true, true, true],
  [true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
  [true, false, false, true, true, true, true, true, false, true, false, true, false, true, false, true],
  [false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true],
  [false, false, false, true, true, true, false, true, true, false, false, true, false, true, false, true],
  [false, false, false, true, true, false, true, true, true, false, false, true, false, true, true, true],
  [true, false, false, true, true, true, true, true, true, false, false, true, false, true, false, true],
  [false, false, true, true, true, false, false, true, false, true, true, true, false, true, false, true],
  [false, false, false, true, true, true, false, true, false, true, false, true, false, true, false, true],
  [false, false, false, true, true, false, true, true, false, true, false, true, false, true, true, true],
  [false, false, false, true, true, false, false, true, true, true, false, true, false, true, false, true],
  [false, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true],
  [false, true, true, true, true, false, false, true, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, false, false, true, true, false, true, false, true],
  [false, false, false, true, true, false, true, true, false, false, false, true, false, true, false, true],
  [false, true, true, true, true, false, true, true, false, false, true, true, true, true, false, true],
  [true, false, false, true, true, true, true, true, true, true, false, true, false, true, true, true],
  [false, false, false, false, false, true, true, true, false, false, true, true, true, true, true, false],
  [false, false, false, true, true, true, false, true, false, false, true, true, true, true, false, false],
  [false, false, true, true, false, true, false, true, false, false, true, true, true, true, false, false],
  [false, false, true, true, false, true, false, true, false, true, true, true, true, true, false, false],
  [false, false, false, true, true, true, false, true, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, true, true, true, false, true, true, true, true, true, true, false],
  [false, false, false, false, false, true, false, true, true, true, true, true, true, false, false, true],
  [false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false],
  [false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true],
  [false, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true],
  [false, false, false, false, false, true, false, true, false, false, true, true, true, true, false, true],
  [false, false, false, false, false, true, true, true, false, false, true, true, true, false, false, false],
  [false, true, true, true, false, true, true, true, false, false, true, true, true, false, false, false],
  [false, true, true, false, true, true, false, true, false, false, true, true, true, false, true, false],
  [true, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true],
  [false, false, true, true, false, false, true, true, true, false, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, true, true, false, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true],
  [false, false, true, true, false, false, true, true, false, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, true, true, false, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true],
  [false, true, true, true, false, false, true, true, false, true, true, true, true, true, true, true],
  [false, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true],
  [false, true, true, false, true, false, true, true, false, false, true, true, true, true, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, true, true, false],
  [true, false, false, true, true, true, true, true, false, true, true, false, true, true, false, false],
  [true, false, true, true, true, true, true, true, false, true, true, false, false, true, false, false],
  [true, false, false, false, true, true, true, true, false, true, true, true, true, false, false, true],
  [true, false, false, false, true, true, true, true, false, true, true, false, true, false, false, false],
  [true, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false],
  [true, false, false, false, true, true, true, true, false, true, false, false, false, true, false, true],
  [true, false, false, true, true, true, true, true, false, true, true, false, false, true, false, true],
  [true, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true],
  [true, false, false, true, true, true, true, true, false, true, true, false, true, true, true, true],
  [true, false, true, true, true, true, true, true, false, true, true, true, true, true, false, true],
  [true, false, true, true, true, true, true, true, false, true, true, false, false, true, true, true],
  [true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true],
  [false, false, true, true, true, false, false, false, true, true, true, false, true, true, false, true],
  [false, false, true, true, false, false, true, false, true, true, true, false, false, true, true, true],
  [false, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true],
  [false, false, true, true, false, false, false, true, true, false, true, false, false, true, false, true],
  [false, true, true, true, false, false, false, true, true, false, true, false, false, true, true, true],
  [false, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true],
  [false, true, true, true, false, false, true, false, true, false, true, true, true, true, false, true],
  [false, true, true, true, true, false, false, false, true, false, true, true, false, true, true, true],
  [false, false, false, true, true, false, true, false, true, true, true, false, true, true, true, true],
  [false, false, false, true, true, false, false, true, true, true, true, true, true, true, false, true],
  [false, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true],
  [false, false, false, true, true, false, false, true, true, false, true, false, true, true, false, true],
  [false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true],
  [false, false, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [false, true, true, true, true, false, true, false, true, false, true, true, true, true, false, true],
  [false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, false],
  [false, false, false, true, true, true, false, false, true, false, true, false, true, true, false, false],
  [false, false, true, true, false, true, false, false, true, false, true, false, false, true, false, false],
  [false, false, true, true, false, true, false, false, true, true, true, false, false, true, false, false],
  [false, false, false, true, true, true, false, false, true, true, true, false, true, true, false, false],
  [false, false, false, false, false, true, true, false, true, true, false, false, false, true, true, false],
  [false, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false],
  [false, true, true, true, false, true, false, false, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false],
  [false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false],
  [false, true, true, true, false, true, false, true, true, false, false, false, false, true, true, true],
  [false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true],
  [false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false],
  [false, true, true, true, false, true, true, false, true, false, true, true, true, false, false, false],
  [false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false],
  [false, true, true, false, true, true, false, false, true, false, false, true, false, false, true, false],
  [false, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true],
  [false, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, true, false, true, false, true, false, true, true, true, true],
  [false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, true],
  [false, true, true, true, false, false, true, true, true, false, false, false, false, true, true, true],
  [false, false, false, false, false, false, true, false, true, false, true, false, false, true, true, true],
  [false, false, false, false, true, false, true, false, true, false, false, false, false, true, true, true],
  [false, true, true, false, true, false, true, false, true, false, false, true, false, true, true, true],
  [false, false, false, true, false, false, true, false, true, false, true, false, false, true, true, true],
  [false, false, false, false, false, false, true, true, true, false, true, true, true, true, true, false],
  [false, false, false, true, true, false, false, true, true, false, true, true, true, true, false, false],
  [false, false, true, true, false, false, false, true, true, false, true, true, true, true, false, false],
  [false, false, true, true, false, false, false, true, true, true, true, true, true, true, false, false],
  [false, false, false, true, true, false, false, true, true, true, true, true, true, true, false, false],
  [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false],
  [false, true, true, true, false, false, false, true, true, true, true, true, true, true, true, false],
  [false, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true],
  [false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, true],
  [false, false, false, false, false, false, true, true, true, false, true, true, true, false, false, false],
  [false, true, true, true, false, false, true, true, true, false, true, true, true, false, false, false],
  [false, true, true, false, true, false, false, true, true, false, true, true, true, false, true, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, true, true, false],
  [false, false, false, false, false, false, true, false, false, false, true, false, true, true, true, false],
  [true, true, true, false, false, true, true, false, true, true, true, false, true, true, true, false],
  [false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false],
  [false, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false],
  [true, true, false, false, true, true, true, false, true, true, true, false, false, true, true, false],
  [true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false],
  [true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false],
  [false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, false],
  [false, true, true, false, true, false, true, false, false, false, false, true, false, true, true, false],
  [true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, false],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false],
  [false, false, false, true, true, false, false, true, false, false, true, false, true, true, false, false],
  [false, false, false, true, true, false, true, false, false, false, true, false, true, true, false, false],
  [false, true, true, true, true, false, true, false, false, false, true, true, true, true, false, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false],
  [true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, true, false, false],
  [true, false, false, false, true, true, true, true, true, false, true, false, true, false, false, false],
  [true, false, false, false, true, true, true, true, true, false, true, false, false, false, false, false],
  [true, false, false, false, true, true, true, true, true, false, false, false, false, true, false, true],
  [true, false, false, true, true, true, true, true, true, false, true, false, false, true, false, true],
  [true, false, false, true, true, true, true, true, true, false, true, true, true, true, false, true],
  [true, false, false, true, true, true, true, true, true, false, true, false, true, true, true, true],
  [true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true],
  [true, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true],
  [true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true],
  [false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false],
  [true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, false],
  [false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false],
  [false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, false],
  [false, true, true, true, false, false, true, false, false, false, true, true, true, true, false, false],
  [false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, false],
  [false, true, true, true, true, false, false, false, false, false, true, true, false, true, true, false],
  [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false],
  [true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false],
  [false, false, true, true, false, false, false, false, false, true, true, false, true, true, false, false],
  [false, false, true, true, false, false, false, true, false, true, true, false, false, true, false, false],
  [false, true, true, true, false, false, false, true, false, true, true, false, false, true, true, true],
  [false, false, true, true, false, false, true, false, false, true, true, false, false, true, false, false],
  [false, true, true, true, false, false, true, false, false, true, true, true, true, true, false, false],
  [false, false, true, true, true, false, false, false, false, true, true, false, false, true, false, false],
  [false, true, true, true, true, false, false, false, false, true, true, true, false, true, true, false],
  [true, false, false, false, true, true, true, true, true, false, true, false, true, false, false, true],
  [true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true],
  [true, false, false, false, true, true, true, true, true, false, true, false, false, false, false, true],
  [true, true, false, false, true, true, true, true, true, true, true, false, false, false, true, true],
  [false, false, false, true, true, false, false, true, false, true, true, false, true, true, false, false],
  [false, true, true, true, true, false, false, true, false, true, true, false, true, true, true, true],
  [false, false, false, true, true, false, true, false, false, true, true, false, true, true, false, false],
  [false, true, true, true, true, false, true, false, false, true, true, true, true, true, false, false],
  [false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, true],
  [false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true],
  [false, true, true, true, false, true, false, true, false, true, false, false, false, true, true, true],
  [false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true],
  [false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, true],
  [false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true],
  [false, true, true, true, false, true, true, false, false, true, true, true, true, false, false, true],
  [false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true],
  [false, true, true, false, true, true, false, false, false, true, false, true, false, false, true, true],
  [false, false, false, true, false, true, false, false, false, true, true, false, false, true, false, true],
  [false, false, false, false, false, false, true, false, false, true, true, false, true, true, true, false],
  [false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false],
  [false, true, true, true, false, false, true, true, false, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, true, true, false, false, true, true, false],
  [false, false, false, false, true, false, true, false, false, true, false, false, false, true, true, false],
  [false, true, true, false, true, false, true, false, false, true, false, true, false, true, true, false],
  [false, false, false, true, false, false, true, false, false, true, true, false, false, true, true, true],
  [false, false, false, false, false, false, false, true, false, true, true, true, true, true, false, true],
  [false, false, false, false, false, false, true, true, false, true, true, true, true, false, false, true],
  [false, true, true, true, false, false, true, true, false, true, true, true, true, false, false, true],
  [false, true, true, false, true, false, false, true, false, true, true, true, true, false, true, true],
  [false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, true],
  [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true],
  [false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true],
  [false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true],
  [false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true],
  [false, true, true, true, false, false, true, false, true, true, true, true, true, false, false, true],
  [false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true],
  [false, true, true, false, true, false, false, false, true, true, false, true, false, false, true, true],
  [false, false, false, true, false, false, false, false, true, true, true, false, false, true, false, true],
  [true, true, true, false, false, true, true, true, true, false, true, true, false, false, true, true],
  [true, true, true, false, true, true, true, true, true, true, true, true, false, false, true, true],
  [true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, true],
  [false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, true],
  [false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false],
  [false, false, false, false, false, false, true, false, false, true, true, false, true, true, true, true],
  [true, false, false, false, true, true, true, true, true, true, true, false, true, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, false, true, true, true, true],
  [false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true],
  [false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, true],
  [false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, true, false, false, true, false, false, true, false, true],
  [false, false, false, true, true, false, false, true, false, true, true, false, true, true, false, true],
  [false, false, false, true, true, false, true, true, false, false, true, false, true, true, true, true],
  [false, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true],
  [false, false, true, true, false, false, true, true, false, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, false, true, false, false, true, false, true, true, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true],
  [true, true, true, false, false, true, false, true, true, true, true, true, false, true, false, true],
  [false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false],
  [true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, true, true, false, false, true, true, true],
  [false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false],
  [false, true, true, false, true, false, false, false, false, false, true, true, false, false, true, false],
  [true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, false, false, true, true, true],
  [true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true],
  [true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, true],
  [false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, true, false, false, false, true, false, false, true, false, true],
  [false, false, false, true, true, false, true, false, false, true, true, false, true, true, false, true],
  [false, false, false, true, true, false, true, true, false, false, true, true, true, true, false, true],
  [false, false, true, true, false, false, true, false, false, true, true, false, false, true, false, true],
  [false, false, true, true, false, false, true, true, false, false, true, true, true, true, false, true],
  [false, false, true, true, true, false, true, false, false, false, true, false, true, true, false, true],
  [false, true, true, true, true, false, true, false, false, true, true, true, true, true, false, true],
  [false, true, true, true, false, false, true, false, false, true, true, true, true, true, false, true],
  [false, false, false, false, true, false, true, false, false, true, false, false, false, true, true, true],
  [false, true, true, false, true, false, true, false, false, true, false, true, false, true, true, true],
  [false, true, true, true, true, false, false, false, false, true, true, true, false, true, true, true],
  [false, true, true, true, true, false, true, false, false, false, true, true, false, true, true, true],
  [true, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true]]

/-- cert8s2's point count (the 15-point entering certificate). -/
theorem cert8s2_len15 : cert8s2.length = 15 := by decide

/-- The getD-at-bounds helper (the slot extraction's base). -/
theorem getD_eq_getElemprime {alpha : Type} {l : List alpha} {i : Nat} {d : alpha}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

/-- The census row's length (the 15 cert points + the entering point). -/
theorem censusRow_len (g : MidRich) : (censusRow8s2 g).length = 16 := by
  unfold censusRow8s2
  simp [cert8s2_len15]

/-- The sig row's length. -/
theorem sigRow_len (r : Ac0Rich) : (sigRow8s2 r).length = 16 := by
  unfold sigRow8s2
  simp [cert8s2_len15]

/-- The census row's cert-point slot (the map's slot k). -/
theorem censusRow_getD (g : MidRich) (k : Nat) (hk : k < 15) :
    (censusRow8s2 g).getD k false = midEvalR g (cert8s2.getD k []) := by
  have hlen : k < (censusRow8s2 g).length := by rw [censusRow_len]; omega
  rw [getD_eq_getElemprime hlen,
    getD_eq_getElemprime (by rw [cert8s2_len15]; omega)]
  simp [censusRow8s2, List.getElem_append, List.getElem_map, hk, cert8s2_len15]

/-- The census row's entering-point slot (the appended one). -/
theorem censusRow_getD_p8 (g : MidRich) :
    (censusRow8s2 g).getD 15 false = midEvalR g p8 := by
  have hlen : 15 < (censusRow8s2 g).length := by rw [censusRow_len]; omega
  rw [getD_eq_getElemprime hlen,
    getD_eq_getElemprime (by rw [cert8s2_len15]; omega)]
  simp [censusRow8s2, List.getElem_append, cert8s2_len15]

/-- The sig row's cert-point slot. -/
theorem sigRow_getD (r : Ac0Rich) (k : Nat) (hk : k < 15) :
    (sigRow8s2 r).getD k false = evalRich r (cert8s2.getD k []) := by
  have hlen : k < (sigRow8s2 r).length := by rw [sigRow_len]; omega
  rw [getD_eq_getElemprime hlen,
    getD_eq_getElemprime (by rw [cert8s2_len15]; omega)]
  simp [sigRow8s2, List.getElem_append, List.getElem_map, hk, cert8s2_len15]

/-- The sig row's entering-point slot. -/
theorem sigRow_getD_p8 (r : Ac0Rich) :
    (sigRow8s2 r).getD 15 false = evalRich r p8 := by
  have hlen : 15 < (sigRow8s2 r).length := by rw [sigRow_len]; omega
  rw [getD_eq_getElemprime hlen,
    getD_eq_getElemprime (by rw [cert8s2_len15]; omega)]
  simp [sigRow8s2, List.getElem_append, cert8s2_len15]

/-- **THE SIG BRIDGE (the cert-correctness's row-level form):** a
cert-correct census-product pair's rows are 15-point compatible - the
slot-wise reading of defeats3 via the rows-are-the-evals lemmas. -/
theorem compat15_bridge {g : MidRich} {rest : Ac0Rich}
    (hcorr : B5F.defeats3 cert8s2 (pairCirc g rest)) :
    compat15fast (censusRow8s2 g) (sigRow8s2 rest) = true := by
  unfold compat15fast
  have hslot : forall k : Nat, k < 15 ->
      (((censusRow8s2 g).getD k false || (sigRow8s2 rest).getD k false) == atB certLab8s2 k) = true := by
    intro k hk
    rw [censusRow_getD g k hk, sigRow_getD rest k hk, certLab8s2_at k hk]
    have hpt : cert8s2.getD k [] ∈ cert8s2 := getD_mem cert8s2 [] k hk
    have hc := hcorr (cert8s2.getD k []) hpt
    rw [B5F.evalRich_pairCirc] at hc
    exact beq_iff_eq.mpr hc
  rw [hslot 0 (by decide), hslot 1 (by decide), hslot 2 (by decide), hslot 3 (by decide),
      hslot 4 (by decide), hslot 5 (by decide), hslot 6 (by decide), hslot 7 (by decide),
      hslot 8 (by decide), hslot 9 (by decide), hslot 10 (by decide), hslot 11 (by decide),
      hslot 12 (by decide), hslot 13 (by decide), hslot 14 (by decide)]
  simp

/-- The rest class's member's index decomposition (the flatMap+map
construction's completeness). -/
theorem mem_restClass8s2 {rest : Ac0Rich} (h : rest ∈ restClass8s2) :
    ∃ i j, i < censusClass8.length ∧ j < censusClass8.length ∧ restOf8s2 (i, j) = rest := by
  rw [restClass8s2] at h
  rw [List.mem_flatMap] at h
  obtain ⟨i, hi, hrx⟩ := h
  rw [List.mem_map] at hrx
  obtain ⟨j, hj, hrk⟩ := hrx
  exact ⟨i, List.mem_range.mp hi, j, List.mem_range.mp hj, hrk⟩

/-- The scan's per-pair extraction: a compatible pair's predicate is the
p8-fire. -/
theorem pFire_of_compat {hs rs : List Bool}
    (h1 : restRows8s2DL.all (scanPred8s2p hs) = true)
    (hr : rs ∈ restRows8s2DL)
    (hcomp : compat15fast hs rs = true) :
    pFire15 hs rs = true := by
  have h2 := List.all_eq_true.mp h1 rs hr
  unfold scanPred8s2p at h2
  rw [hcomp] at h2
  simpa using h2

/-- The per-index-head scan (the 0-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_0 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 0)))) = true := by

  decide

/-- The per-index-head scan (the 1-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_1 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 1)))) = true := by

  decide

/-- The per-index-head scan (the 2-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_2 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 2)))) = true := by

  decide

/-- The per-index-head scan (the 3-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_3 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 3)))) = true := by

  decide

/-- The per-index-head scan (the 4-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_4 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 4)))) = true := by

  decide

/-- The per-index-head scan (the 5-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_5 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 5)))) = true := by

  decide

/-- The per-index-head scan (the 6-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_6 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 6)))) = true := by

  decide

/-- The per-index-head scan (the 7-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_7 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 7)))) = true := by

  decide

/-- The per-index-head scan (the 8-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_8 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 8)))) = true := by

  decide

/-- The per-index-head scan (the 9-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_9 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 9)))) = true := by

  decide

/-- The per-index-head scan (the 10-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_10 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 10)))) = true := by

  decide

/-- The per-index-head scan (the 11-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_11 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 11)))) = true := by

  decide

/-- The per-index-head scan (the 12-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_12 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 12)))) = true := by

  decide

/-- The per-index-head scan (the 13-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_13 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 13)))) = true := by

  decide

/-- The per-index-head scan (the 14-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_14 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 14)))) = true := by

  decide

/-- The per-index-head scan (the 15-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_15 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 15)))) = true := by

  decide

/-- The per-index-head scan (the 16-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_16 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 16)))) = true := by

  decide

/-- The per-index-head scan (the 17-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_17 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 17)))) = true := by

  decide

/-- The per-index-head scan (the 18-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_18 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 18)))) = true := by

  decide

/-- The per-index-head scan (the 19-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_19 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 19)))) = true := by

  decide

/-- The per-index-head scan (the 20-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_20 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 20)))) = true := by

  decide

/-- The per-index-head scan (the 21-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_21 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 21)))) = true := by

  decide

/-- The per-index-head scan (the 22-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_22 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 22)))) = true := by

  decide

/-- The per-index-head scan (the 23-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_23 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 23)))) = true := by

  decide

/-- The per-index-head scan (the 24-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_24 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 24)))) = true := by

  decide

/-- The per-index-head scan (the 25-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_25 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 25)))) = true := by

  decide

/-- The per-index-head scan (the 26-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_26 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 26)))) = true := by

  decide

/-- The per-index-head scan (the 27-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_27 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 27)))) = true := by

  decide

/-- The per-index-head scan (the 28-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_28 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 28)))) = true := by

  decide

/-- The per-index-head scan (the 29-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_29 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 29)))) = true := by

  decide

/-- The per-index-head scan (the 30-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_30 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 30)))) = true := by

  decide

/-- The per-index-head scan (the 31-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_31 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 31)))) = true := by

  decide

/-- The per-index-head scan (the 32-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_32 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 32)))) = true := by

  decide

/-- The per-index-head scan (the 33-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_33 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 33)))) = true := by

  decide

/-- The per-index-head scan (the 34-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_34 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 34)))) = true := by

  decide

/-- The per-index-head scan (the 35-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_35 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 35)))) = true := by

  decide

/-- The per-index-head scan (the 36-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_36 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 36)))) = true := by

  decide

/-- The per-index-head scan (the 37-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_37 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 37)))) = true := by

  decide

/-- The per-index-head scan (the 38-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_38 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 38)))) = true := by

  decide

/-- The per-index-head scan (the 39-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_39 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 39)))) = true := by

  decide

/-- The per-index-head scan (the 40-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_40 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 40)))) = true := by

  decide

/-- The per-index-head scan (the 41-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_41 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 41)))) = true := by

  decide

/-- The per-index-head scan (the 42-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_42 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 42)))) = true := by

  decide

/-- The per-index-head scan (the 43-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_43 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 43)))) = true := by

  decide

/-- The per-index-head scan (the 44-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_44 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 44)))) = true := by

  decide

/-- The per-index-head scan (the 45-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_45 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 45)))) = true := by

  decide

/-- The per-index-head scan (the 46-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_46 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 46)))) = true := by

  decide

/-- The per-index-head scan (the 47-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_47 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 47)))) = true := by

  decide

/-- The per-index-head scan (the 48-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_48 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 48)))) = true := by

  decide

/-- The per-index-head scan (the 49-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_49 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 49)))) = true := by

  decide

/-- The per-index-head scan (the 50-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_50 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 50)))) = true := by

  decide

/-- The per-index-head scan (the 51-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_51 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 51)))) = true := by

  decide

/-- The per-index-head scan (the 52-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_52 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 52)))) = true := by

  decide

/-- The per-index-head scan (the 53-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_53 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 53)))) = true := by

  decide

/-- The per-index-head scan (the 54-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_54 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 54)))) = true := by

  decide

/-- The per-index-head scan (the 55-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_55 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 55)))) = true := by

  decide

/-- The per-index-head scan (the 56-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_56 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 56)))) = true := by

  decide

/-- The per-index-head scan (the 57-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_57 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 57)))) = true := by

  decide

/-- The per-index-head scan (the 58-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_58 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 58)))) = true := by

  decide

/-- The per-index-head scan (the 59-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_59 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 59)))) = true := by

  decide

/-- The per-index-head scan (the 60-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_60 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 60)))) = true := by

  decide

/-- The per-index-head scan (the 61-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_61 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 61)))) = true := by

  decide

/-- The per-index-head scan (the 62-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_62 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 62)))) = true := by

  decide

/-- The per-index-head scan (the 63-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_63 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 63)))) = true := by

  decide

/-- The per-index-head scan (the 64-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_64 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 64)))) = true := by

  decide

/-- The per-index-head scan (the 65-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_65 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 65)))) = true := by

  decide

/-- The per-index-head scan (the 66-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_66 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 66)))) = true := by

  decide

/-- The per-index-head scan (the 67-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_67 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 67)))) = true := by

  decide

/-- The per-index-head scan (the 68-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_68 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 68)))) = true := by

  decide

/-- The per-index-head scan (the 69-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_69 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 69)))) = true := by

  decide

/-- The per-index-head scan (the 70-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_70 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 70)))) = true := by

  decide

/-- The per-index-head scan (the 71-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_71 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 71)))) = true := by

  decide

/-- The per-index-head scan (the 72-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_72 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 72)))) = true := by

  decide

/-- The per-index-head scan (the 73-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_73 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 73)))) = true := by

  decide

/-- The per-index-head scan (the 74-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_74 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 74)))) = true := by

  decide

/-- The per-index-head scan (the 75-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_75 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 75)))) = true := by

  decide

/-- The per-index-head scan (the 76-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_76 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 76)))) = true := by

  decide

/-- The per-index-head scan (the 77-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_77 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 77)))) = true := by

  decide

/-- The per-index-head scan (the 78-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_78 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 78)))) = true := by

  decide

/-- The per-index-head scan (the 79-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_79 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 79)))) = true := by

  decide

/-- The per-index-head scan (the 80-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_80 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 80)))) = true := by

  decide

/-- The per-index-head scan (the 81-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_81 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 81)))) = true := by

  decide

/-- The per-index-head scan (the 82-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_82 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 82)))) = true := by

  decide

/-- The per-index-head scan (the 83-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_83 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 83)))) = true := by

  decide

/-- The per-index-head scan (the 84-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_84 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 84)))) = true := by

  decide

/-- The per-index-head scan (the 85-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_85 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 85)))) = true := by

  decide

/-- The per-index-head scan (the 86-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_86 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 86)))) = true := by

  decide

/-- The per-index-head scan (the 87-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_87 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 87)))) = true := by

  decide

/-- The per-index-head scan (the 88-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_88 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 88)))) = true := by

  decide

/-- The per-index-head scan (the 89-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_89 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 89)))) = true := by

  decide

/-- The per-index-head scan (the 90-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_90 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 90)))) = true := by

  decide

/-- The per-index-head scan (the 91-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_91 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 91)))) = true := by

  decide

/-- The per-index-head scan (the 92-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_92 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 92)))) = true := by

  decide

/-- The per-index-head scan (the 93-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_93 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 93)))) = true := by

  decide

/-- The per-index-head scan (the 94-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_94 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 94)))) = true := by

  decide

/-- The per-index-head scan (the 95-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_95 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 95)))) = true := by

  decide

/-- The per-index-head scan (the 96-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_96 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 96)))) = true := by

  decide

/-- The per-index-head scan (the 97-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_97 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 97)))) = true := by

  decide

/-- The per-index-head scan (the 98-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_98 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 98)))) = true := by

  decide

/-- The per-index-head scan (the 99-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_99 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 99)))) = true := by

  decide

/-- The per-index-head scan (the 100-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_100 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 100)))) = true := by

  decide

/-- The per-index-head scan (the 101-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_101 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 101)))) = true := by

  decide

/-- The per-index-head scan (the 102-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_102 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 102)))) = true := by

  decide

/-- The per-index-head scan (the 103-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_103 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 103)))) = true := by

  decide

/-- The per-index-head scan (the 104-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_104 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 104)))) = true := by

  decide

/-- The per-index-head scan (the 105-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_105 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 105)))) = true := by

  decide

/-- The per-index-head scan (the 106-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_106 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 106)))) = true := by

  decide

/-- The per-index-head scan (the 107-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_107 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 107)))) = true := by

  decide

/-- The per-index-head scan (the 108-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_108 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 108)))) = true := by

  decide

/-- The per-index-head scan (the 109-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_109 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 109)))) = true := by

  decide

/-- The per-index-head scan (the 110-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_110 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 110)))) = true := by

  decide

/-- The per-index-head scan (the 111-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_111 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 111)))) = true := by

  decide

/-- The per-index-head scan (the 112-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_112 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 112)))) = true := by

  decide

/-- The per-index-head scan (the 113-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_113 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 113)))) = true := by

  decide

/-- The per-index-head scan (the 114-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_114 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 114)))) = true := by

  decide

/-- The per-index-head scan (the 115-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_115 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 115)))) = true := by

  decide

/-- The per-index-head scan (the 116-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_116 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 116)))) = true := by

  decide

/-- The per-index-head scan (the 117-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_117 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 117)))) = true := by

  decide

/-- The per-index-head scan (the 118-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_118 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 118)))) = true := by

  decide

/-- The per-index-head scan (the 119-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_119 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 119)))) = true := by

  decide

/-- The per-index-head scan (the 120-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_120 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 120)))) = true := by

  decide

/-- The per-index-head scan (the 121-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_121 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 121)))) = true := by

  decide

/-- The per-index-head scan (the 122-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_122 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 122)))) = true := by

  decide

/-- The per-index-head scan (the 123-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_123 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 123)))) = true := by

  decide

/-- The per-index-head scan (the 124-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_124 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 124)))) = true := by

  decide

/-- The per-index-head scan (the 125-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_125 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 125)))) = true := by

  decide

/-- The per-index-head scan (the 126-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_126 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 126)))) = true := by

  decide

/-- The per-index-head scan (the 127-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_127 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 127)))) = true := by

  decide

/-- The per-index-head scan (the 128-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_128 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 128)))) = true := by

  decide

/-- The per-index-head scan (the 129-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_129 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 129)))) = true := by

  decide

/-- The per-index-head scan (the 130-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_130 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 130)))) = true := by

  decide

/-- The per-index-head scan (the 131-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_131 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 131)))) = true := by

  decide

/-- The per-index-head scan (the 132-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_132 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 132)))) = true := by

  decide

/-- The per-index-head scan (the 133-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_133 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 133)))) = true := by

  decide

/-- The per-index-head scan (the 134-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_134 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 134)))) = true := by

  decide

/-- The per-index-head scan (the 135-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_135 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 135)))) = true := by

  decide

/-- The per-index-head scan (the 136-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_136 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 136)))) = true := by

  decide

/-- The per-index-head scan (the 137-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_137 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 137)))) = true := by

  decide

/-- The per-index-head scan (the 138-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_138 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 138)))) = true := by

  decide

/-- The per-index-head scan (the 139-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_139 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 139)))) = true := by

  decide

/-- The per-index-head scan (the 140-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_140 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 140)))) = true := by

  decide

/-- The per-index-head scan (the 141-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_141 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 141)))) = true := by

  decide

/-- The per-index-head scan (the 142-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_142 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 142)))) = true := by

  decide

/-- The per-index-head scan (the 143-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_143 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 143)))) = true := by

  decide

/-- The per-index-head scan (the 144-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_144 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 144)))) = true := by

  decide

/-- The per-index-head scan (the 145-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_145 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 145)))) = true := by

  decide

/-- The per-index-head scan (the 146-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_146 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 146)))) = true := by

  decide

/-- The per-index-head scan (the 147-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_147 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 147)))) = true := by

  decide

/-- The per-index-head scan (the 148-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_148 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 148)))) = true := by

  decide

/-- The per-index-head scan (the 149-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_149 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 149)))) = true := by

  decide

/-- The per-index-head scan (the 150-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_150 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 150)))) = true := by

  decide

/-- The per-index-head scan (the 151-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_151 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 151)))) = true := by

  decide

/-- The per-index-head scan (the 152-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_152 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 152)))) = true := by

  decide

/-- The per-index-head scan (the 153-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_153 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 153)))) = true := by

  decide

/-- The per-index-head scan (the 154-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_154 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 154)))) = true := by

  decide

/-- The per-index-head scan (the 155-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_155 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 155)))) = true := by

  decide

/-- The per-index-head scan (the 156-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_156 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 156)))) = true := by

  decide

/-- The per-index-head scan (the 157-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_157 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 157)))) = true := by

  decide

/-- The per-index-head scan (the 158-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_158 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 158)))) = true := by

  decide

/-- The per-index-head scan (the 159-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_159 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 159)))) = true := by

  decide

/-- The per-index-head scan (the 160-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_160 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 160)))) = true := by

  decide

/-- The per-index-head scan (the 161-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_161 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 161)))) = true := by

  decide

/-- The per-index-head scan (the 162-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_162 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 162)))) = true := by

  decide

/-- The per-index-head scan (the 163-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_163 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 163)))) = true := by

  decide

/-- The per-index-head scan (the 164-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_164 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 164)))) = true := by

  decide

/-- The per-index-head scan (the 165-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_165 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 165)))) = true := by

  decide

/-- The per-index-head scan (the 166-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_166 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 166)))) = true := by

  decide

/-- The per-index-head scan (the 167-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_167 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 167)))) = true := by

  decide

/-- The per-index-head scan (the 168-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_168 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 168)))) = true := by

  decide

/-- The per-index-head scan (the 169-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_169 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 169)))) = true := by

  decide

/-- The per-index-head scan (the 170-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_170 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 170)))) = true := by

  decide

/-- The per-index-head scan (the 171-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_171 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 171)))) = true := by

  decide

/-- The per-index-head scan (the 172-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_172 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 172)))) = true := by

  decide

/-- The per-index-head scan (the 173-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_173 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 173)))) = true := by

  decide

/-- The per-index-head scan (the 174-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_174 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 174)))) = true := by

  decide

/-- The per-index-head scan (the 175-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_175 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 175)))) = true := by

  decide

/-- The per-index-head scan (the 176-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_176 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 176)))) = true := by

  decide

/-- The per-index-head scan (the 177-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_177 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 177)))) = true := by

  decide

/-- The per-index-head scan (the 178-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_178 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 178)))) = true := by

  decide

/-- The per-index-head scan (the 179-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_179 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 179)))) = true := by

  decide

/-- The per-index-head scan (the 180-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_180 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 180)))) = true := by

  decide

/-- The per-index-head scan (the 181-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_181 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 181)))) = true := by

  decide

/-- The per-index-head scan (the 182-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_182 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 182)))) = true := by

  decide

/-- The per-index-head scan (the 183-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_183 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 183)))) = true := by

  decide

/-- The per-index-head scan (the 184-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_184 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 184)))) = true := by

  decide

/-- The per-index-head scan (the 185-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_185 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 185)))) = true := by

  decide

/-- The per-index-head scan (the 186-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_186 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 186)))) = true := by

  decide

/-- The per-index-head scan (the 187-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_187 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 187)))) = true := by

  decide

/-- The per-index-head scan (the 188-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_188 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 188)))) = true := by

  decide

/-- The per-index-head scan (the 189-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_189 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 189)))) = true := by

  decide

/-- The per-index-head scan (the 190-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_190 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 190)))) = true := by

  decide

/-- The per-index-head scan (the 191-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_191 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 191)))) = true := by

  decide

/-- The per-index-head scan (the 192-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_192 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 192)))) = true := by

  decide

/-- The per-index-head scan (the 193-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_193 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 193)))) = true := by

  decide

/-- The per-index-head scan (the 194-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_194 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 194)))) = true := by

  decide

/-- The per-index-head scan (the 195-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_195 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 195)))) = true := by

  decide

/-- The per-index-head scan (the 196-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_196 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 196)))) = true := by

  decide

/-- The per-index-head scan (the 197-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_197 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 197)))) = true := by

  decide

/-- The per-index-head scan (the 198-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_198 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 198)))) = true := by

  decide

/-- The per-index-head scan (the 199-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_199 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 199)))) = true := by

  decide

/-- The per-index-head scan (the 200-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_200 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 200)))) = true := by

  decide

/-- The per-index-head scan (the 201-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_201 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 201)))) = true := by

  decide

/-- The per-index-head scan (the 202-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_202 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 202)))) = true := by

  decide

/-- The per-index-head scan (the 203-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_203 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 203)))) = true := by

  decide

/-- The per-index-head scan (the 204-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_204 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 204)))) = true := by

  decide

/-- The per-index-head scan (the 205-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_205 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 205)))) = true := by

  decide

/-- The per-index-head scan (the 206-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_206 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 206)))) = true := by

  decide

/-- The per-index-head scan (the 207-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_207 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 207)))) = true := by

  decide

/-- The per-index-head scan (the 208-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_208 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 208)))) = true := by

  decide

/-- The per-index-head scan (the 209-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_209 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 209)))) = true := by

  decide

/-- The per-index-head scan (the 210-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_210 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 210)))) = true := by

  decide

/-- The per-index-head scan (the 211-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_211 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 211)))) = true := by

  decide

/-- The per-index-head scan (the 212-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_212 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 212)))) = true := by

  decide

/-- The per-index-head scan (the 213-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_213 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 213)))) = true := by

  decide

/-- The per-index-head scan (the 214-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_214 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 214)))) = true := by

  decide

/-- The per-index-head scan (the 215-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_215 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 215)))) = true := by

  decide

/-- The per-index-head scan (the 216-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_216 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 216)))) = true := by

  decide

/-- The per-index-head scan (the 217-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_217 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 217)))) = true := by

  decide

/-- The per-index-head scan (the 218-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_218 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 218)))) = true := by

  decide

/-- The per-index-head scan (the 219-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_219 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 219)))) = true := by

  decide

/-- The per-index-head scan (the 220-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_220 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 220)))) = true := by

  decide

/-- The per-index-head scan (the 221-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_221 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 221)))) = true := by

  decide

/-- The per-index-head scan (the 222-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_222 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 222)))) = true := by

  decide

/-- The per-index-head scan (the 223-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_223 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 223)))) = true := by

  decide

/-- The per-index-head scan (the 224-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_224 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 224)))) = true := by

  decide

/-- The per-index-head scan (the 225-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_225 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 225)))) = true := by

  decide

/-- The per-index-head scan (the 226-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_226 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 226)))) = true := by

  decide

/-- The per-index-head scan (the 227-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_227 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 227)))) = true := by

  decide

/-- The per-index-head scan (the 228-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_228 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 228)))) = true := by

  decide

/-- The per-index-head scan (the 229-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_229 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 229)))) = true := by

  decide

/-- The per-index-head scan (the 230-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_230 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 230)))) = true := by

  decide

/-- The per-index-head scan (the 231-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_231 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 231)))) = true := by

  decide

/-- The per-index-head scan (the 232-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_232 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 232)))) = true := by

  decide

/-- The per-index-head scan (the 233-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_233 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 233)))) = true := by

  decide

/-- The per-index-head scan (the 234-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_234 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 234)))) = true := by

  decide

/-- The per-index-head scan (the 235-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_235 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 235)))) = true := by

  decide

/-- The per-index-head scan (the 236-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_236 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 236)))) = true := by

  decide

/-- The per-index-head scan (the 237-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_237 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 237)))) = true := by

  decide

/-- The per-index-head scan (the 238-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_238 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 238)))) = true := by

  decide

/-- The per-index-head scan (the 239-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_239 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 239)))) = true := by

  decide

/-- The per-index-head scan (the 240-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_240 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 240)))) = true := by

  decide

/-- The per-index-head scan (the 241-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_241 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 241)))) = true := by

  decide

/-- The per-index-head scan (the 242-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_242 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 242)))) = true := by

  decide

/-- The per-index-head scan (the 243-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_243 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 243)))) = true := by

  decide

/-- The per-index-head scan (the 244-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_244 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 244)))) = true := by

  decide

/-- The per-index-head scan (the 245-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_245 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 245)))) = true := by

  decide

/-- The per-index-head scan (the 246-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_246 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 246)))) = true := by

  decide

/-- The per-index-head scan (the 247-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_247 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 247)))) = true := by

  decide

/-- The per-index-head scan (the 248-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_248 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 248)))) = true := by

  decide

/-- The per-index-head scan (the 249-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_249 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 249)))) = true := by

  decide

/-- The per-index-head scan (the 250-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_250 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 250)))) = true := by

  decide

/-- The per-index-head scan (the 251-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_251 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 251)))) = true := by

  decide

/-- The per-index-head scan (the 252-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_252 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 252)))) = true := by

  decide

/-- The per-index-head scan (the 253-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_253 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 253)))) = true := by

  decide

/-- The per-index-head scan (the 254-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_254 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 254)))) = true := by

  decide

/-- The per-index-head scan (the 255-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_255 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 255)))) = true := by

  decide

/-- The per-index-head scan (the 256-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_256 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 256)))) = true := by

  decide

/-- The per-index-head scan (the 257-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_257 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 257)))) = true := by

  decide

/-- The per-index-head scan (the 258-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_258 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 258)))) = true := by

  decide

/-- The per-index-head scan (the 259-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_259 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 259)))) = true := by

  decide

/-- The per-index-head scan (the 260-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_260 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 260)))) = true := by

  decide

/-- The per-index-head scan (the 261-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_261 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 261)))) = true := by

  decide

/-- The per-index-head scan (the 262-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_262 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 262)))) = true := by

  decide

/-- The per-index-head scan (the 263-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_263 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 263)))) = true := by

  decide

/-- The per-index-head scan (the 264-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_264 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 264)))) = true := by

  decide

/-- The per-index-head scan (the 265-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_265 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 265)))) = true := by

  decide

/-- The per-index-head scan (the 266-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_266 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 266)))) = true := by

  decide

/-- The per-index-head scan (the 267-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_267 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 267)))) = true := by

  decide

/-- The per-index-head scan (the 268-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_268 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 268)))) = true := by

  decide

/-- The per-index-head scan (the 269-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_269 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 269)))) = true := by

  decide

/-- The per-index-head scan (the 270-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_270 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 270)))) = true := by

  decide

/-- The per-index-head scan (the 271-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_271 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 271)))) = true := by

  decide

/-- The per-index-head scan (the 272-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_272 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 272)))) = true := by

  decide

/-- The per-index-head scan (the 273-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_273 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 273)))) = true := by

  decide

/-- The per-index-head scan (the 274-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_274 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 274)))) = true := by

  decide

/-- The per-index-head scan (the 275-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_275 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 275)))) = true := by

  decide

/-- The per-index-head scan (the 276-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_276 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 276)))) = true := by

  decide

/-- The per-index-head scan (the 277-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_277 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 277)))) = true := by

  decide

/-- The per-index-head scan (the 278-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_278 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 278)))) = true := by

  decide

/-- The per-index-head scan (the 279-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_279 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 279)))) = true := by

  decide

/-- The per-index-head scan (the 280-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_280 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 280)))) = true := by

  decide

/-- The per-index-head scan (the 281-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_281 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 281)))) = true := by

  decide

/-- The per-index-head scan (the 282-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_282 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 282)))) = true := by

  decide

/-- The per-index-head scan (the 283-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_283 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 283)))) = true := by

  decide

/-- The per-index-head scan (the 284-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_284 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 284)))) = true := by

  decide

/-- The per-index-head scan (the 285-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_285 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 285)))) = true := by

  decide

/-- The per-index-head scan (the 286-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_286 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 286)))) = true := by

  decide

/-- The per-index-head scan (the 287-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_287 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 287)))) = true := by

  decide

/-- The per-index-head scan (the 288-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_288 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 288)))) = true := by

  decide

/-- The per-index-head scan (the 289-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_289 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 289)))) = true := by

  decide

/-- The per-index-head scan (the 290-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_290 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 290)))) = true := by

  decide

/-- The per-index-head scan (the 291-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_291 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 291)))) = true := by

  decide

/-- The per-index-head scan (the 292-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_292 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 292)))) = true := by

  decide

/-- The per-index-head scan (the 293-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_293 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 293)))) = true := by

  decide

/-- The per-index-head scan (the 294-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_294 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 294)))) = true := by

  decide

/-- The per-index-head scan (the 295-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_295 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 295)))) = true := by

  decide

/-- The per-index-head scan (the 296-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_296 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 296)))) = true := by

  decide

/-- The per-index-head scan (the 297-th census gate's row against the banked rest rows). -/

theorem scanInner8s2p_per_297 : (restRows8s2DL.all (scanPred8s2p (censusRow8s2 (atG censusClass8 297)))) = true := by

  decide

/-- The scan's per-head form at a census member: the member's index gives
the per-index-head theorem (the 298-way dispatch). -/
theorem scanInner_of_mem (g : MidRich) (hg : g ∈ censusClass8) :
    restRows8s2DL.all (scanPred8s2p (censusRow8s2 g)) = true := by
  obtain ⟨i, hi, hgi⟩ := mem_atG hg
  rw [← hgi]
  have h298 : i < 298 := by rw [census8_len] at hi; exact hi
  interval_cases i
  · exact scanInner8s2p_per_0
  · exact scanInner8s2p_per_1
  · exact scanInner8s2p_per_2
  · exact scanInner8s2p_per_3
  · exact scanInner8s2p_per_4
  · exact scanInner8s2p_per_5
  · exact scanInner8s2p_per_6
  · exact scanInner8s2p_per_7
  · exact scanInner8s2p_per_8
  · exact scanInner8s2p_per_9
  · exact scanInner8s2p_per_10
  · exact scanInner8s2p_per_11
  · exact scanInner8s2p_per_12
  · exact scanInner8s2p_per_13
  · exact scanInner8s2p_per_14
  · exact scanInner8s2p_per_15
  · exact scanInner8s2p_per_16
  · exact scanInner8s2p_per_17
  · exact scanInner8s2p_per_18
  · exact scanInner8s2p_per_19
  · exact scanInner8s2p_per_20
  · exact scanInner8s2p_per_21
  · exact scanInner8s2p_per_22
  · exact scanInner8s2p_per_23
  · exact scanInner8s2p_per_24
  · exact scanInner8s2p_per_25
  · exact scanInner8s2p_per_26
  · exact scanInner8s2p_per_27
  · exact scanInner8s2p_per_28
  · exact scanInner8s2p_per_29
  · exact scanInner8s2p_per_30
  · exact scanInner8s2p_per_31
  · exact scanInner8s2p_per_32
  · exact scanInner8s2p_per_33
  · exact scanInner8s2p_per_34
  · exact scanInner8s2p_per_35
  · exact scanInner8s2p_per_36
  · exact scanInner8s2p_per_37
  · exact scanInner8s2p_per_38
  · exact scanInner8s2p_per_39
  · exact scanInner8s2p_per_40
  · exact scanInner8s2p_per_41
  · exact scanInner8s2p_per_42
  · exact scanInner8s2p_per_43
  · exact scanInner8s2p_per_44
  · exact scanInner8s2p_per_45
  · exact scanInner8s2p_per_46
  · exact scanInner8s2p_per_47
  · exact scanInner8s2p_per_48
  · exact scanInner8s2p_per_49
  · exact scanInner8s2p_per_50
  · exact scanInner8s2p_per_51
  · exact scanInner8s2p_per_52
  · exact scanInner8s2p_per_53
  · exact scanInner8s2p_per_54
  · exact scanInner8s2p_per_55
  · exact scanInner8s2p_per_56
  · exact scanInner8s2p_per_57
  · exact scanInner8s2p_per_58
  · exact scanInner8s2p_per_59
  · exact scanInner8s2p_per_60
  · exact scanInner8s2p_per_61
  · exact scanInner8s2p_per_62
  · exact scanInner8s2p_per_63
  · exact scanInner8s2p_per_64
  · exact scanInner8s2p_per_65
  · exact scanInner8s2p_per_66
  · exact scanInner8s2p_per_67
  · exact scanInner8s2p_per_68
  · exact scanInner8s2p_per_69
  · exact scanInner8s2p_per_70
  · exact scanInner8s2p_per_71
  · exact scanInner8s2p_per_72
  · exact scanInner8s2p_per_73
  · exact scanInner8s2p_per_74
  · exact scanInner8s2p_per_75
  · exact scanInner8s2p_per_76
  · exact scanInner8s2p_per_77
  · exact scanInner8s2p_per_78
  · exact scanInner8s2p_per_79
  · exact scanInner8s2p_per_80
  · exact scanInner8s2p_per_81
  · exact scanInner8s2p_per_82
  · exact scanInner8s2p_per_83
  · exact scanInner8s2p_per_84
  · exact scanInner8s2p_per_85
  · exact scanInner8s2p_per_86
  · exact scanInner8s2p_per_87
  · exact scanInner8s2p_per_88
  · exact scanInner8s2p_per_89
  · exact scanInner8s2p_per_90
  · exact scanInner8s2p_per_91
  · exact scanInner8s2p_per_92
  · exact scanInner8s2p_per_93
  · exact scanInner8s2p_per_94
  · exact scanInner8s2p_per_95
  · exact scanInner8s2p_per_96
  · exact scanInner8s2p_per_97
  · exact scanInner8s2p_per_98
  · exact scanInner8s2p_per_99
  · exact scanInner8s2p_per_100
  · exact scanInner8s2p_per_101
  · exact scanInner8s2p_per_102
  · exact scanInner8s2p_per_103
  · exact scanInner8s2p_per_104
  · exact scanInner8s2p_per_105
  · exact scanInner8s2p_per_106
  · exact scanInner8s2p_per_107
  · exact scanInner8s2p_per_108
  · exact scanInner8s2p_per_109
  · exact scanInner8s2p_per_110
  · exact scanInner8s2p_per_111
  · exact scanInner8s2p_per_112
  · exact scanInner8s2p_per_113
  · exact scanInner8s2p_per_114
  · exact scanInner8s2p_per_115
  · exact scanInner8s2p_per_116
  · exact scanInner8s2p_per_117
  · exact scanInner8s2p_per_118
  · exact scanInner8s2p_per_119
  · exact scanInner8s2p_per_120
  · exact scanInner8s2p_per_121
  · exact scanInner8s2p_per_122
  · exact scanInner8s2p_per_123
  · exact scanInner8s2p_per_124
  · exact scanInner8s2p_per_125
  · exact scanInner8s2p_per_126
  · exact scanInner8s2p_per_127
  · exact scanInner8s2p_per_128
  · exact scanInner8s2p_per_129
  · exact scanInner8s2p_per_130
  · exact scanInner8s2p_per_131
  · exact scanInner8s2p_per_132
  · exact scanInner8s2p_per_133
  · exact scanInner8s2p_per_134
  · exact scanInner8s2p_per_135
  · exact scanInner8s2p_per_136
  · exact scanInner8s2p_per_137
  · exact scanInner8s2p_per_138
  · exact scanInner8s2p_per_139
  · exact scanInner8s2p_per_140
  · exact scanInner8s2p_per_141
  · exact scanInner8s2p_per_142
  · exact scanInner8s2p_per_143
  · exact scanInner8s2p_per_144
  · exact scanInner8s2p_per_145
  · exact scanInner8s2p_per_146
  · exact scanInner8s2p_per_147
  · exact scanInner8s2p_per_148
  · exact scanInner8s2p_per_149
  · exact scanInner8s2p_per_150
  · exact scanInner8s2p_per_151
  · exact scanInner8s2p_per_152
  · exact scanInner8s2p_per_153
  · exact scanInner8s2p_per_154
  · exact scanInner8s2p_per_155
  · exact scanInner8s2p_per_156
  · exact scanInner8s2p_per_157
  · exact scanInner8s2p_per_158
  · exact scanInner8s2p_per_159
  · exact scanInner8s2p_per_160
  · exact scanInner8s2p_per_161
  · exact scanInner8s2p_per_162
  · exact scanInner8s2p_per_163
  · exact scanInner8s2p_per_164
  · exact scanInner8s2p_per_165
  · exact scanInner8s2p_per_166
  · exact scanInner8s2p_per_167
  · exact scanInner8s2p_per_168
  · exact scanInner8s2p_per_169
  · exact scanInner8s2p_per_170
  · exact scanInner8s2p_per_171
  · exact scanInner8s2p_per_172
  · exact scanInner8s2p_per_173
  · exact scanInner8s2p_per_174
  · exact scanInner8s2p_per_175
  · exact scanInner8s2p_per_176
  · exact scanInner8s2p_per_177
  · exact scanInner8s2p_per_178
  · exact scanInner8s2p_per_179
  · exact scanInner8s2p_per_180
  · exact scanInner8s2p_per_181
  · exact scanInner8s2p_per_182
  · exact scanInner8s2p_per_183
  · exact scanInner8s2p_per_184
  · exact scanInner8s2p_per_185
  · exact scanInner8s2p_per_186
  · exact scanInner8s2p_per_187
  · exact scanInner8s2p_per_188
  · exact scanInner8s2p_per_189
  · exact scanInner8s2p_per_190
  · exact scanInner8s2p_per_191
  · exact scanInner8s2p_per_192
  · exact scanInner8s2p_per_193
  · exact scanInner8s2p_per_194
  · exact scanInner8s2p_per_195
  · exact scanInner8s2p_per_196
  · exact scanInner8s2p_per_197
  · exact scanInner8s2p_per_198
  · exact scanInner8s2p_per_199
  · exact scanInner8s2p_per_200
  · exact scanInner8s2p_per_201
  · exact scanInner8s2p_per_202
  · exact scanInner8s2p_per_203
  · exact scanInner8s2p_per_204
  · exact scanInner8s2p_per_205
  · exact scanInner8s2p_per_206
  · exact scanInner8s2p_per_207
  · exact scanInner8s2p_per_208
  · exact scanInner8s2p_per_209
  · exact scanInner8s2p_per_210
  · exact scanInner8s2p_per_211
  · exact scanInner8s2p_per_212
  · exact scanInner8s2p_per_213
  · exact scanInner8s2p_per_214
  · exact scanInner8s2p_per_215
  · exact scanInner8s2p_per_216
  · exact scanInner8s2p_per_217
  · exact scanInner8s2p_per_218
  · exact scanInner8s2p_per_219
  · exact scanInner8s2p_per_220
  · exact scanInner8s2p_per_221
  · exact scanInner8s2p_per_222
  · exact scanInner8s2p_per_223
  · exact scanInner8s2p_per_224
  · exact scanInner8s2p_per_225
  · exact scanInner8s2p_per_226
  · exact scanInner8s2p_per_227
  · exact scanInner8s2p_per_228
  · exact scanInner8s2p_per_229
  · exact scanInner8s2p_per_230
  · exact scanInner8s2p_per_231
  · exact scanInner8s2p_per_232
  · exact scanInner8s2p_per_233
  · exact scanInner8s2p_per_234
  · exact scanInner8s2p_per_235
  · exact scanInner8s2p_per_236
  · exact scanInner8s2p_per_237
  · exact scanInner8s2p_per_238
  · exact scanInner8s2p_per_239
  · exact scanInner8s2p_per_240
  · exact scanInner8s2p_per_241
  · exact scanInner8s2p_per_242
  · exact scanInner8s2p_per_243
  · exact scanInner8s2p_per_244
  · exact scanInner8s2p_per_245
  · exact scanInner8s2p_per_246
  · exact scanInner8s2p_per_247
  · exact scanInner8s2p_per_248
  · exact scanInner8s2p_per_249
  · exact scanInner8s2p_per_250
  · exact scanInner8s2p_per_251
  · exact scanInner8s2p_per_252
  · exact scanInner8s2p_per_253
  · exact scanInner8s2p_per_254
  · exact scanInner8s2p_per_255
  · exact scanInner8s2p_per_256
  · exact scanInner8s2p_per_257
  · exact scanInner8s2p_per_258
  · exact scanInner8s2p_per_259
  · exact scanInner8s2p_per_260
  · exact scanInner8s2p_per_261
  · exact scanInner8s2p_per_262
  · exact scanInner8s2p_per_263
  · exact scanInner8s2p_per_264
  · exact scanInner8s2p_per_265
  · exact scanInner8s2p_per_266
  · exact scanInner8s2p_per_267
  · exact scanInner8s2p_per_268
  · exact scanInner8s2p_per_269
  · exact scanInner8s2p_per_270
  · exact scanInner8s2p_per_271
  · exact scanInner8s2p_per_272
  · exact scanInner8s2p_per_273
  · exact scanInner8s2p_per_274
  · exact scanInner8s2p_per_275
  · exact scanInner8s2p_per_276
  · exact scanInner8s2p_per_277
  · exact scanInner8s2p_per_278
  · exact scanInner8s2p_per_279
  · exact scanInner8s2p_per_280
  · exact scanInner8s2p_per_281
  · exact scanInner8s2p_per_282
  · exact scanInner8s2p_per_283
  · exact scanInner8s2p_per_284
  · exact scanInner8s2p_per_285
  · exact scanInner8s2p_per_286
  · exact scanInner8s2p_per_287
  · exact scanInner8s2p_per_288
  · exact scanInner8s2p_per_289
  · exact scanInner8s2p_per_290
  · exact scanInner8s2p_per_291
  · exact scanInner8s2p_per_292
  · exact scanInner8s2p_per_293
  · exact scanInner8s2p_per_294
  · exact scanInner8s2p_per_295
  · exact scanInner8s2p_per_296
  · exact scanInner8s2p_per_297


end B5Q
