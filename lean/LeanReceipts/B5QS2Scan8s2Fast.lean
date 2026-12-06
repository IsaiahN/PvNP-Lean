import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2

/- B5QS2Scan8s2Fast: the scan with the FAST compatibility (the cert points'
indices precomputed - no idxOf searches per pair). The decide per head:
1720 x ~80 steps = ~140k steps => ~0.3 CPU-min per decide => the 154
decides in ~minutes with the parallel lanes. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The fast 8-point compatibility: the rows' getD-slots checked against
the labels' getD-slots directly (no idxOf searches - the cert8s2's rows
are distinct so the idxOf positions are the row's positions). -/
def compat8fast (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab8s2 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab8s2 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab8s2 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab8s2 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab8s2 4) &&
  ((hs.getD 5 false || rs.getD 5 false) == atB certLab8s2 5) &&
  ((hs.getD 6 false || rs.getD 6 false) == atB certLab8s2 6) &&
  ((hs.getD 7 false || rs.getD 7 false) == atB certLab8s2 7)

/-- The fast p-silence: the ninth slot. -/
def pFire8fast (hs rs : List Bool) : Bool :=
  (hs.drop 8).getD 0 false || (rs.drop 8).getD 0 false

/-- The fast scan's predicate. -/
def scanPred8fast (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compat8fast hs rs) || pFire8fast hs rs

/-- The probe: one head's decide (the fast form) — the timing's proof. -/
theorem scanInner8fast_0 : (restGroups8s2.all (scanPred8fast (headGroups8s2.getD 0 []))) = true := by
  decide

/-- The 8s2 window's scan: every head group's rest-scan holds (the fast
decides, the per-head theorems generated like the 6s2 template). -/
theorem scanAll8s2 : (headGroups8s2.all (fun hs =>
    (restGroups8s2.all (scanPred8fast hs)))) = true := by
  decide

end B5Q
