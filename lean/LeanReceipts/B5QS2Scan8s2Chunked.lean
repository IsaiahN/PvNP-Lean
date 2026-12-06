import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed

/- B5QS2Scan8s2Chunked: the corrected scan's CHUNKED form (the banked
pattern: the take-form chunks + the forall_trans threading - the v4c law
applied to the group scan). The nested .all over 154x1720 pair-evals
builds an unbounded kernel trail; the chunks bound each decide to
~40x430 = 17.2k pair-evals. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The scan's predicate per group pair. -/
def scanPred8s2 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compatS8 hs rs) || pFireS8 hs rs

/-- The inner scan over the rest groups, CHUNKED: the take-form over the
first 430 rest rows. -/
theorem scanInner8s2_chunk0 : ((restGroups8s2.take 430).all (scanPred8s2 (headGroups8s2.getD 0 []))) = true := by
  decide

end B5Q
