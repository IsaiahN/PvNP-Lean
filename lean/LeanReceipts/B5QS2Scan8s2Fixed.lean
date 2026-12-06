import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2

/- B5QS2Scan8s2Fixed: the 8s2 window's scan with the WINDOW'S OWN
predicate (the 8-point compatibility + the p8 slot). The previous scan's
false was the 6s2's compatS (the certLab6-based six-point form) applied to
the 8s2 rows - the category error. The corrected scan decides the REAL
question: the completeness of the banked vacuity (F8s2idx = 0, the
emitted class empty). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The 8-point compatibility at the 8s2 window: the OR of the two rows
matches the certificate's labels at every one of the eight cert points. -/
def compatS8 (hs rs : List Bool) : Bool :=
  (cert8s2.all (fun a =>
    let k := cert8s2.idxOf a
    ((hs.getD k false || rs.getD k false) == atB certLab8s2 k))) &&
  (hs.length == rs.length)

/-- The p-silence at the 8s2 window: neither row fires at p8 (the ninth
slot). -/
def pFireS8 (hs rs : List Bool) : Bool :=
  (hs.drop 8).getD 0 false || (rs.drop 8).getD 0 false

/-- The corrected group-level product scan at the 8s2 window: no
8-point-compatible p-silent group pair exists. -/
def grpScan8s2_fixed : Bool :=
  headGroups8s2.all (fun hs =>
    restGroups8s2.all (fun rs => !(compatS8 hs rs) || pFireS8 hs rs))

#eval grpScan8s2_fixed

/-- The scan's predicate per group pair. -/
def scanPred8s2 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compatS8 hs rs) || pFireS8 hs rs

end B5Q
