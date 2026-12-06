import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed

/- B5QS2Scan8s2Fixed2: the CORRECTED 8s2 scan (the p-fire read at SLOT 15,
the p8 bit's actual slot) over the landed groups' product. The landed
B5QS2Scan8s2Fixed's pFireS8 reads slot 8 - the NINTH cert slot, which
compatS8 itself checks against certLab8s2[8] = true (the probe
B5QProbe82Tauto banked the tautology: scanPred8s2 is true for every pair,
so the landed scan's TRUE verdict is vacuous). This module mirrors the
mint-Prep's corrected reading (compat15fast + pFire15) over the landed
groups: headGroups8s2 (154) x restGroups8s2 (88804). The landed modules
stay untouched as the banked record. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The 15-point pair compatibility at the 8s2 window (the fast form -
the cert points' slots hardcoded, no idxOf searches per pair; the slots
0..14 exactly, so the p8 slot 15 is NOT inside the compatibility). -/
def compat15fast2 (hs rs : List Bool) : Bool :=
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

/-- The p8-fire at the 8s2 window: the SIXTEENTH slot (slot 15, the
entering point's OR-slot - the bit the censusRow actually appends). -/
def pFire15f2 (hs rs : List Bool) : Bool :=
  hs.getD 15 false || rs.getD 15 false

/-- The corrected scan's predicate per group pair (disjoint slot sets:
compat checks 0..14, the p-fire reads 15 - NOT a tautology). -/
def scanPred8s2f2 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compat15fast2 hs rs) || pFire15f2 hs rs

/-- The corrected group-level product scan at the 8s2 window: no
15-point-compatible slot-15-silent group pair exists. -/
def grpScan8s2_fixed2 : Bool :=
  headGroups8s2.all (fun hs =>
    restGroups8s2.all (fun rs => scanPred8s2f2 hs rs))

/-! #### the decide-cost map (native #evals, before the first compile) -/

-- the corrected scan's native truth (expect true - the probe's count was 0)
#eval grpScan8s2_fixed2

-- the failing heads (expect [] - the per-head decides each expect true)
#eval (List.range (headGroups8s2.length)).filter (fun i =>
  !(restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD i []))))

-- the corrected predicate is NOT a tautology: it rejects a pair
#eval scanPred8s2f2 ((List.range 15).map (fun k => atB certLab8s2 k) ++ [false])
  (List.replicate 16 false)

#eval headGroups8s2.length
#eval restGroups8s2.length

end B5Q
