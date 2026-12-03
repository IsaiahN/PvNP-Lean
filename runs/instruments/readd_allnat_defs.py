import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block1b.lean")
s = p.read_text(encoding="utf-8")

anchor = "theorem dualMass_map_lift"
i = s.find(anchor)
assert i >= 0, "the lift's anchor not found"

defs = '''/-- The demoted part, all-Nat. -/
def demotedPartNat (demote : List (List Bool)) (wps : List (List Bool × Nat)) :
    Nat :=
  wps.foldl (fun acc x => acc + (if demote.contains x.1 then x.snd else 0)) 0

/-- The promoted part, all-Nat. -/
def promotedPartNat (promote : List (List Bool × Nat)) (wps : List (List Bool × Nat)) :
    Nat :=
  wps.foldl (fun acc x =>
    acc + (match promote.lookup x.1 with | some dp => dp | none => 0)) 0

/-- The per-element at-forms. -/
def demotedPartAt (demote : List (List Bool)) (x : List Bool × Nat) : Nat :=
  if demote.contains x.1 then x.snd else 0

def promotedPartAt (promote : List (List Bool × Nat)) (x : List Bool × Nat) : Nat :=
  match promote.lookup x.1 with | some dp => dp | none => 0

/-- The adjusted pair, all-Nat. -/
def adjustOneNat (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : List Bool × Nat :=
  if demote.contains x.1 then (x.1, 0)
  else match promote.lookup x.1 with
    | some dp => (x.1, x.snd + dp)
    | none => x

'''
s = s[:i] + defs + s[i:]
p.write_text(s, encoding="utf-8")
print("the all-Nat defs re-inserted before the lift")
