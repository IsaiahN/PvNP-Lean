import LeanReceipts.B5QS2Datum8s2Base

/- Scratch8s2Probe5: the second per-head decide (timing isolation). NO P
VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem scanInner8s2p_per_1 : (restGroups8s2.all (scanPred8s2p (headGroups8s2.getD 1 []))) = true := by
  decide

end B5Q
