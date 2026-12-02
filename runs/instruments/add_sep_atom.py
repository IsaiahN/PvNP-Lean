import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/Statement.lean')
s = p.read_text(encoding='utf-8')

# the strip any previously-appended sep-atom block (idempotent; none on first run)
i = s.find('/-- THE INDUCTION\'S ATOM')
if i != -1:
    s = s[:i].rstrip()

block = '''

/-- The OFF-separation is symmetric: differing positions differ both ways. -/
theorem offSeparated_symm {a b : List Bool} (h : offSeparated a b) : offSeparated b a := by
  obtain \u27e8i, hi\u27e9 := h
  exact \u27e8i, Ne.symm hi\u27e9

/-- THE INDUCTION'S ATOM (the mechanical core of step 2's separation-preservation,
rule-agnostic): adding one point that is OFF-separated from every existing point
preserves mutual separation. Every rung-extension in the construction-rule's induction
will invoke this joint - it is what makes the per-rung growth a one-line application. -/
theorem sep_extend (cert : List (List Bool)) (h : MutuallySep cert) (a : List Bool)
    (ha : \u2200 b \u2208 cert, offSeparated a b) : MutuallySep (a :: cert) := by
  intro x hx y hy hne
  simp only [List.mem_cons] at hx hy
  rcases hx with rfl | hxc
  \u00b7 rcases hy with rfl | hyc
    \u00b7 exact absurd rfl hne
    \u00b7 exact ha y hyc
  \u00b7 rcases hy with rfl | hyc
    \u00b7 exact offSeparated_symm (ha x hxc)
    \u00b7 exact h x hxc y hyc hne
'''
s = s.rstrip() + block
p.write_text(s, encoding='utf-8')
print('sep-atom rewritten cleanly')
