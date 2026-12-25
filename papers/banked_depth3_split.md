# Banked finding: depth-3 CircuitSAT splits into traced (solved) and traceless (NOT solvable as far as anyone knows)

Status: banked as a **scoped classification with exact boundaries** (Python exact
computation + kernel certificates where marked). Not a proof that traceless
families are unsolvable. PIL (practitioner instruction): the right-hand side
is an open wall, not a solved side — do not read "solved" on either side of
this split other than the instruments named on the traced side.

## The split

**Traced families (instrument-readable; the algorithm exists):**
IRM-like (random-subset majority), block, nested, cyclic-Maj and low-rank
common-cause down-wirings. The depth-2 outputs carry a small bond (count
classes × low-dimensional labels); the counting recursion stays polynomial.
Solved by named instruments: macro-conditioning on |x| (dial_64, collapse
IRM), lattice proxy (dial_66, pays 6/7 families), tensor truncation at
constant bond (dial_68), cslib Peres/Berry-Esseen composition (mint_37/38/40).

**Traceless families (NOT solvable — banked finding):**
Flat-spectrum bottom layers (Hadamard/ORTH, Walsh, expander-weighted LTFs):
`W₁W₁ᵀ = nI`, every row weight `n/2`, maximally flat spectrum. See
`papers/banked_orth_traceless.md` for the full refuted-instrument ledger.
These families are **not solvable by any banked instrument**, and the
8-way quad-parity wall (dial_69) says the parity bond is not polynomial at
the next order either. **Correction to the naive reading of the split:**
"depth-3 CircuitSAT is equivalent to the traceless-family question" is true
only in the sense that *solving* traceless counting would solve depth-3 —
it is **not** a claim that traceless families are solvable. They are not
solvable by any current instrument, and may never be. The equivalence runs
from the wall to the verdict: if the traceless side ever fell, the Williams
transfer would settle P vs NP — but the traceless side has not fallen.

## What this means for CircuitSAT

- If your depth-3 circuits are traced, the algorithm exists (instruments named
  above).
- If they are traceless, no fast algorithm is known, and the bond structure
  measured (dial_68: rank 2^{n/2}; dial_69: 8-way split by 4-subset xor) is
  super-polynomial at the next order.
- The open object is exactly one: the reading-transform `T` (WATSON
  `watson_T_shape_derivation.md`): a discrete χ-class bond (count × parity
  classes) whose discarded remainder shrinks rather than grows. Everything
  else is banked.

## Practical instruction

Do not claim depth-3 solved/solvable from the traced side; do not re-dial
the banked instruments on traceless families (`banked_orth_traceless.md`).
