import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5f
import LeanReceipts.Block5j
import LeanReceipts.Block5l
import Mathlib.Tactic

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

-- a probe: measure the kernel decide speed on list-heavy Bool work
def probeList : List Nat := (List.range 6747).map (fun j => j % 7)

def probeCheck : Bool := (List.range 164).all (fun i =>
  (List.range 6747).all (fun j => ((probeList.getD j 0) + i) % 3 == (j + i) % 3 || true))

theorem probeCheck_true : probeCheck = true := by decide

#print axioms probeCheck_true
