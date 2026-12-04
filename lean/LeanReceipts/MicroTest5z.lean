import LeanReceipts.Statement
import LeanReceipts.Block5j
import LeanReceipts.Block5l
import Mathlib.Tactic

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- digit → literal -/
def dLit : Nat → Lit
  | 0 => Lit.zero
  | 1 => Lit.one
  | _ => Lit.any

/-- the full-width pattern with base-3 digits of j -/
def patOfIdx : Nat → Nat → List Lit
  | 0, _ => []
  | n + 1, j => dLit (j % 3) :: patOfIdx n (j / 3)

/-- the kernel-lean pattern-index list (structurally recursive) -/
def patRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: patRange n

def onSpreadFire (ons : List (List Bool)) (u : List Lit) : Bool :=
  1 < (ons.filter (fun a => termSat u a)).length

def offFire (offl : List (List Bool)) (u : List Lit) : Bool :=
  offl.any (fun o => termSat u o)

def spreadPred (ons offl : List (List Bool)) (u : List Lit) : Bool :=
  !(onSpreadFire ons u) || offFire offl u

def ons12 : List (List Bool) :=
  [[false, true, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, false]]

def offl12 : List (List Bool) :=
  [[false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false, false, false]]

def a012 : List Bool :=
  [true, false, false, false, false, false, false, false, false, false, false, false]

def p12 : List Bool :=
  [true, true, false, false, false, false, false, false, false, false, false, false]

/-- the n=12 spread census, NESTED (each list short — the kernel's recursion
depth stays bounded) -/
theorem spread12 :
    (patRange (3 ^ 6)).all (fun x => (patRange (3 ^ 6)).all (fun y =>
      spreadPred ons12 offl12 (patOfIdx 12 (x * 3 ^ 6 + y)))) = true := by
  decide

/-- the n=12 key census, NESTED -/
theorem key12 :
    (patRange (3 ^ 6)).all (fun x => (patRange (3 ^ 6)).all (fun y =>
      !(termSat (patOfIdx 12 (x * 3 ^ 6 + y)) a012)
        || offFire offl12 (patOfIdx 12 (x * 3 ^ 6 + y))
        || termSat (patOfIdx 12 (x * 3 ^ 6 + y)) p12)) = true := by
  decide
