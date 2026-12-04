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

-- probe B: walk-free form over ~1.1M pairs, ~20 steps each (~22M kernel steps)
def probeSig : List Nat := (List.range 6747).map (fun j => j % 64)

def probeZip : List (Nat × Nat) := (List.range 164).zip probeSig

def probeCheck : Bool := (List.range 164).all (fun i =>
  (List.range 6747).all (fun j =>
    let a := (probeZip.getD j (0, 0)).2
    let b := (i + a) % 7
    decide (b < 8)))

theorem probeCheck_true : probeCheck = true := by decide

#print axioms probeCheck_true
