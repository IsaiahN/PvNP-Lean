from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/Statement.lean')
s = p.read_text(encoding='utf-8')
anchor = """      \u00ac \u2200 a \u2208 cert, dnfVal terms a == satOfBits a)"""
block = """

/-! ### The shape-family strata (the construction-rule's formal frame, run 203) -/

/-- The formula-shapes: the parse-tree structure with the leaves collapsed. The strata
hypothesis (run 203): each rung's new antichecker points are the next shape-family the
previous cover could not classify - the entry-order: the atoms, the negation towers
(odd depth only: the even towers collapse value-wise), the binary connectives, the failed
decodes. -/
inductive Shape
  | v          -- the variable atom
  | f          -- the false atom
  | fail       -- the unparsable encoding
  | neg (s : Shape)
  | and (a b : Shape)
  | or (a b : Shape)

/-- The shape of a toy formula: the structure with the atoms collapsed to their kinds. -/
def shapeOf : Form \u2192 Shape
  | .fls => .f
  | .va => .v
  | .vb => .v
  | .neg f => .neg (shapeOf f)
  | .conj f g => .and (shapeOf f) (shapeOf g)
  | .disj f g => .or (shapeOf f) (shapeOf g)

/-- The negation-depth of a shape. -/
def negDepth : Shape \u2192 Nat
  | .v => 0
  | .f => 0
  | .fail => 0
  | .neg s => 1 + negDepth s
  | .and a b => max (negDepth a) (negDepth b)
  | .or a b => max (negDepth a) (negDepth b)"""
i = s.find(anchor)
assert i != -1, 'anchor'
s = s[:i + len(anchor)] + block + s[i + len(anchor):]
p.write_text(s, encoding='utf-8')
print('Shape strata block inserted')
