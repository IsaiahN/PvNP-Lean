import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage8s3

/- B5QS2Scan8s3: the 8s3 window's SCAN TRUTH (the group-level dodge-free
scan at the triple-OR closure's rows, the row-algebra's construction). The
predicate: the 8-point compatibility (the OR of the two rows matches
certLab8s3 at the eight cert points) + the p8 slot (the ninth slot's fire).
The scan: no compatible p-silent group pair exists at the 8s3 window. NO
P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The fire-set groups at the 8s3 window: the census rows' distinct sig
rows (the OR-closure's input level - the census gates' own rows). -/
def headGroups8s3 : List (List Bool) :=
  (censusClass8.map censusRow8s2).eraseDups

/-- The rest rows' groups at the 8s3 window: the triple-OR pairs' closure
(the row level; no class-level enumeration). -/
def restGroups8s3 : List (List Bool) := orTriples8s3

/-- The 8-point compatibility at the 8s3 window: the OR of the two rows
matches the certificate's labels at every one of the eight cert points. -/
def compatS83 (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab8s3 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab8s3 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab8s3 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab8s3 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab8s3 4) &&
  ((hs.getD 5 false || rs.getD 5 false) == atB certLab8s3 5) &&
  ((hs.getD 6 false || rs.getD 6 false) == atB certLab8s3 6) &&
  ((hs.getD 7 false || rs.getD 7 false) == atB certLab8s3 7)

/-- The p-fire at the 8s3 window: the ninth slot (the p8 bit). -/
def pFireS83 (hs rs : List Bool) : Bool :=
  (hs.drop 8).getD 0 false || (rs.drop 8).getD 0 false

/-- The scan's predicate per group pair. -/
def scanPred8s3 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compatS83 hs rs) || pFireS83 hs rs

/-- The group-level product scan at the 8s3 window: no compatible p-silent
group pair exists. -/
def grpScan8s3 : Bool :=
  headGroups8s3.all (fun hs =>
    restGroups8s3.all (fun rs => !(compatS83 hs rs) || pFireS83 hs rs))

/- The scan-truth reduction: the scan is FALSE iff the lab pattern is the
4-fold OR of p8-silent census rows' 9-slot projections (the head's row and
the rest triple's three component rows, all p8-silent). The projections'
patterns live in the 2^8 space (the ninth slot pinned false), so the
4-fold OR-closure is small and the kernel decides it directly. -/

/-- The 9-slot projection (the eight cert points + the p8 slot). -/
def projRow9 (r : List Bool) : List Bool := r.take 9

/-- The p8-silent census rows' distinct 9-slot projections. -/
def silRows9 : List (List Bool) :=
  ((censusClass8.map (fun g => projRow9 (censusRow8s2 g))).filter
    (fun r => !(r.getD 8 false))).eraseDups

/-- The OR-closure's levels (the 2-, 3-, 4-fold ORs of the silent rows). -/
def clo2 : List (List Bool) :=
  (silRows9.flatMap (fun a => silRows9.map (fun b => orRow a b))).eraseDups

def clo3 : List (List Bool) :=
  (clo2.flatMap (fun a => silRows9.map (fun b => orRow a b))).eraseDups

def clo4 : List (List Bool) :=
  (clo3.flatMap (fun a => silRows9.map (fun b => orRow a b))).eraseDups

/-- The lab pattern's 9-slot projection (the eight labels + the p8 OFF). -/
def labPat9 : List Bool := certLab8s3.take 8 ++ [false]

/-- The falsifier's test: the lab pattern is a 4-fold OR of silent rows. -/
def bad4 : Bool := clo4.contains labPat9

end B5Q
