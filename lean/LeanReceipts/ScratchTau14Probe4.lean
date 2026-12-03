import LeanReceipts.Statement
import LeanReceipts.WeakDual
import Mathlib.Tactic

def toyCore : List (List Bool) :=
  [ [true, false, false],
    [false, true, false] ]

#eval satOfBits [true, false, false]
#eval satOfBits [false, true, false]
#eval toyCore.all (fun x => satOfBits x)
#check @List.all
