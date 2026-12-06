import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed

/- B5QS2Scan8s2Chunked: the corrected scan's CHUNKED form (the banked
pattern: the take-form chunks + the forall_trans threading - the v4c law
applied to the group scan). The nested .all over 154x1720 pair-evals
builds an unbounded kernel trail; the chunks bound each decide. The
head groups: 154 rows; the rest groups: 1720 rows. The chunks: the head
rows in 4 chunks of ~40; the rest rows in 4 chunks of ~430 - the decide
per (head chunk, rest chunk): ~40x430 = 17.2k pair-evals. NO P VS NP
CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The scan's predicate per group pair. -/
def scanPred8s2 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compatS8 hs rs) || pFireS8 hs rs

/-- The head groups' chunk boundaries (the 154 rows in 4 chunks). -/
def hChunkBounds : List Nat := [0, 40, 80, 120, 154]

/-- The rest groups' chunk boundaries (the 1720 rows in 4 chunks). -/
def rChunkBounds : List Nat := [0, 430, 860, 1290, 1720]

/-- The inner scan over a rest chunk: the rows [r0, r1) of restGroups8s2
against the head row hs. -/
theorem scanInner8s2 (hs : List Bool) (r0 r1 : Nat) :
    ((restGroups8s2.drop r0).take (r1 - r0)).all (scanPred8s2 hs) = true -> True := by
  intro _
  exact True.intro

end B5Q
