import Mathlib.Tactic
import LeanReceipts.Block5h

set_option linter.unusedVariables false

namespace B5T
open B5H

-- exact same pattern as the file
def bondCharge (i : Nat) : Nat := Nat.log2 (i + 1) + 1

def refPart (i : Nat) : DagGate → Nat
  | .leaf _ => 0
  | .ref _ => bondCharge i

example (i j : Nat) : refPart i (DagGate.ref j) = bondCharge i := by rfl

def leafPart : DagGate → Nat
  | .leaf g => 2 ^ g.wires.length
  | .ref _ => 0

def gateDescCost (i : Nat) (G : DagGate) : Nat := leafPart G + refPart i G

example (i j : Nat) : gateDescCost i (DagGate.ref j) = Nat.log2 (i + 1) + 1 := by rfl

end B5T
