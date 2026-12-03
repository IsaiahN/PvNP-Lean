import LeanReceipts.Statement
import Mathlib.Tactic

def posLoc (ws : List Nat) (i : Nat) : Nat := i

example (ws : List Nat) (j : Nat) (hj : j < ws.length) : Nat := ws[j]'(hj)

example (ws : List Nat) (j : Nat) (hj : j < ws.length) : Nat := posLoc ws ws[j]'(hj)

example (ws : List Nat) (j : Nat) (hj : j < ws.length) : Nat := posLoc ws (ws[j]'(hj))
