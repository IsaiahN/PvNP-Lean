import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block1b.lean")
s = p.read_text(encoding="utf-8")

# THE ALL-NAT SECTION (run 367): the cast-pass's solution — the additive
# identity restated all-Nat (no Int, no casts): the demoted/promoted parts
# as NAT-folds with the positive deltas, the identities all-Nat-linear.
allnat = '''
/-!
## THE ALL-NAT SECTION (run 367): the cast-pass's solution
The additive identity restated all-Nat: the demoted/promoted parts as
NAT-folds with the positive deltas — no Int, no casts, the identities
all-Nat-linear (omega's native diet). The Int-section above is the
census's signed form; this section is the Lean-work's robust form.
-/

/-- The demoted part, all-Nat: the sum of the old weights of the wps
points that the demote-list names. -/
def demotedPartNat (demote : List (List Bool)) (wps : List (List Bool × Nat)) :
    Nat :=
  wps.foldl (fun acc x => acc + (if demote.contains x.1 then x.snd else 0)) 0

/-- The promoted part, all-Nat: the sum of the promotion deltas. -/
def promotedPartNat (promote : List (List Bool × Nat)) (wps : List (List Bool × Nat)) :
    Nat :=
  wps.foldl (fun acc x =>
    acc + (match promote.lookup x.1 with | some dp => dp | none => 0)) 0

/-- The adjusted pair, all-Nat. -/
def adjustOneNat (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : List Bool × Nat :=
  if demote.contains x.1 then (x.1, 0)
  else match promote.lookup x.1 with
    | some dp => (x.1, x.snd + dp)
    | none => x

/-- THE PER-ELEMENT ALL-NAT IDENTITY (the cast-free core):
(adjustOneNat's snd) + (the demoted part at x) = x.snd + (the promoted
part at x). All three cases check by the definitions. -/
theorem adjustOneNat_id (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    (adjustOneNat demote promote x).snd + demotedPartAt demote x
      = x.snd + promotedPartAt promote x := by
  unfold adjustOneNat demotedPartAt promotedPartAt
  by_cases hd : demote.contains x.1
  · simp only [hd, if_true]
    cases hlookup : promote.lookup x.1 with
    | none => simp [hlookup]
    | some dp => simp [hlookup]
  · simp only [hd, if_false]
    cases hlookup : promote.lookup x.1 with
    | none => simp [hlookup]
    | some dp => simp [hlookup]

/-- The per-element at-forms (the pointwise helpers). -/
def demotedPartAt (demote : List (List Bool)) (x : List Bool × Nat) : Nat :=
  if demote.contains x.1 then x.snd else 0

def promotedPartAt (promote : List (List Bool × Nat)) (x : List Bool × Nat) : Nat :=
  match promote.lookup x.1 with | some dp => dp | none => 0
'''

# insert before the totalDelta_split's block
anchor = "/-- THE TOTALDELTA'S SPLIT"
i = s.find(anchor)
assert i >= 0, "the split's anchor not found"
s = s[:i] + allnat + "\n" + s[i:]
p.write_text(s, encoding="utf-8")
print("the all-Nat section inserted (the defs + the per-element identity)")
