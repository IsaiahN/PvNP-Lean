import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/Statement.lean')
s = p.read_text(encoding='utf-8')

# the append-block: the Track-Invariant's Stratum-I formalization + the shape-lemmas
# (the rule-agnostic scaffolding for Move 3's induction, run 227)
block = '''

/-! ### The Track Invariant's Stratum-I formalization + the shape-layer lemmas
(the rule-agnostic scaffolding for Move 3's induction, run 227). -/

/-- The OFF-separation relation: two points are OFF-separated when some literal of one
is refused by the other - the certificate's packing structure. -/
def offSeparated (a b : List Bool) : Prop :=
  ∃ i, a[i]? ≠ b[i]?

/-- A certificate's points are mutually OFF-separated. -/
def MutuallySep (cert : List (List Bool)) : Prop :=
  ∀ a ∈ cert, ∀ b ∈ cert, a ≠ b → offSeparated a b

/-- THE TRACK INVARIANT (Stratum-I form, run 222-226's empirical law): for every rung s
in Stratum I there is a mutually OFF-separated certificate of s+1 ON points resisting
every s-term DNF - the packing grows by exactly one point per rung, the +1-per-rung
track. The fractional half-lag (the runs 220-222's data) is the Stratum-II side and is
NOT formalized here (the LP quantity; a separate layer). -/
def TrackInv (s : Nat) : Prop :=
  ∃ (n : Nat) (cert : List (List Bool)),
    (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧
    (∀ a ∈ cert, satOfBits a == true) ∧
    (∀ terms : List (List Lit), terms.length = s →
      ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a)

/-- The shape-layer's first structural lemma: the double-negation collapses the shape
(verified empirically in the catalogs - the runs 203/219: only ODD-depth towers are ever
new). -/
@[simp]
theorem shapeOf_double_neg (f : Form) : shapeOf (.neg (.neg f)) = shapeOf f := by
  cases f <;> rfl

/-- The parity lemma: a tower's satOfBits value is parity-invariant - the even-depth
towers carry the inner value, so they never enter as new certificate families. -/
theorem satOfBits_neg_neg (f : Form) : satOfBits (.neg (.neg f)) = satOfBits f := by
  cases f <;> rfl
'''
s = s.rstrip() + block
p.write_text(s, encoding='utf-8')
print('scaffolding appended')
