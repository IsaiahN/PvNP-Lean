import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/Statement.lean')
s = p.read_text(encoding='utf-8')

# 1. the offSeparated: the explicit get? (the a[i]? syntax left a GetElem? metavariable)
old1 = """def offSeparated (a b : List Bool) : Prop :=
  \u2203 i, a[i]? \u2260 b[i]?"""
new1 = """def offSeparated (a b : List Bool) : Prop :=
  \u2203 i : Nat, a.get? i \u2260 b.get? i"""
assert old1 in s, 'offSeparated anchor'
s = s.replace(old1, new1)

# 2. the shape-lemma: the double-negation does NOT collapse the shape - it wraps it;
#    the VALUE is what collapses (the empirical law: the even-depth towers carry the
#    inner value, so they never enter as new families)
old2 = """@[simp]
theorem shapeOf_double_neg (f : Form) : shapeOf (.neg (.neg f)) = shapeOf f := by
  cases f <;> rfl

/-- The parity lemma: a tower's satOfBits value is parity-invariant - the even-depth
towers carry the inner value, so they never enter as new certificate families. -/
theorem satOfBits_neg_neg (f : Form) : satOfBits (.neg (.neg f)) = satOfBits f := by
  cases f <;> rfl"""
new2 = """theorem shapeOf_double_neg (f : Form) :
    shapeOf (.neg (.neg f)) = .neg (.neg (shapeOf f)) := by
  cases f <;> rfl

/-- The parity lemma at the VALUE level: the double negation preserves satisfiability
(the even-depth towers carry the inner value, so they never enter as new certificate
families - the catalogs' empirical law, runs 203/219). -/
theorem satF_neg_neg (f : Form) : satF (.neg (.neg f)) = satF f := by
  cases f <;> simp [satF, evalF]"""
assert old2 in s, 'lemma block anchor'
s = s.replace(old2, new2)
p.write_text(s, encoding='utf-8')
print('scaffold fixes applied')
