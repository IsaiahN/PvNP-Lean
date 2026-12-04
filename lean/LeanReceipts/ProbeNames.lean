import LeanReceipts.Block5w
import Mathlib.Tactic

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option profiler true

namespace B5ZP
open B5C B5J B5L B5W

def dLit : Nat → Lit
  | 0 => Lit.zero
  | 1 => Lit.one
  | _ => Lit.any

def patOfIdx : Nat → Nat → List Lit
  | 0, _ => []
  | n + 1, j => dLit (j % 3) :: patOfIdx n (j / 3)

def patRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: patRange n

def offFire (offl : List (List Bool)) (u : List Lit) : Bool :=
  offl.any (fun o => termSat u o)

def spreadPred (b1 b2 : List Bool) (offl : List (List Bool)) (u : List Lit) : Bool :=
  !(termSat u b1 && termSat u b2) || offFire offl u

def offSepB (a b : List Bool) : Bool :=
  (List.range (a.length + b.length + 1)).any (fun i => !(a[i]? == b[i]?))

def mutSepB (cert : List (List Bool)) : Bool :=
  cert.all fun a => cert.all fun b => a = b || offSepB a b

-- the (8,2) isolates
def onA0 : List Bool := [false, true, false, false, false, false, false, false]
def onA1 : List Bool := [true, false, false, false, false, false, false, false]
def offl8 : List (List Bool) :=
  [[false, false, false, false, false, false, false, false],
   [true, false, true, false, false, false, false, false]]
def A8 : List (List Bool) :=
  cert8_2 ++ [[true, false, true, false, false, true, false, false]]

theorem test1 : (patRange (3 ^ 4)).all (fun x => (patRange (3 ^ 4)).all (fun y =>
    spreadPred onA0 onA1 offl8 (patOfIdx 8 (x * 3 ^ 4 + y)))) = true := by
  decide

theorem test2 : (A8.all (fun a => a.length == 8)) = true := by decide

theorem test3 : mutSepB A8 = true := by decide

theorem test4 : (heads8_2.all (fun t => termSat t p8_2)) = true := by decide

theorem test5 : p8_2 ∉ A8 := by decide

end B5ZP
