import LeanReceipts.Block2
import Mathlib.Tactic

open Dual

-- probe 1: does omega abstract opaque products as atoms?
example (a b : Nat) (h : a * b = 5) : a * b + 0 = 5 := by omega

-- probe 2: product of a variable and an opaque term
example (a : Nat) (f : Nat) (h1 : a * f + d = a * f + p) (h2 : a * f + u ≤ a * f) :
    p + u ≤ d := by omega

-- probe 3: rfl-bridges for the Nat parts
example (demote : List (List Bool)) (wps : List (List Bool × Nat)) :
    demotedPartNat demote wps = wps.foldl (fun acc x => acc + demotedPartAt demote x) 0 := rfl

example (promote : List (List Bool × Nat)) (wps : List (List Bool × Nat)) :
    promotedPartNat promote wps = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 := rfl

#check @Dual.ceZ1
#check @Dual.termSat_off_false
