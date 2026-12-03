import LeanReceipts.Block2
import Mathlib.Tactic

open Dual

namespace Dual

/-- The adjustOne/adjustOneNat body-identity (the same construction). -/
theorem adjustOne_eq_adjustOneNat (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    adjustOne demote promote x = adjustOneNat demote promote x := rfl

theorem adjustOne_point (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : (adjustOne demote promote x).1 = x.1 := by
  unfold adjustOne
  split
  · rfl
  · cases h : promote.lookup x.1 with
    | none => rfl
    | some dp => rfl

end Dual
