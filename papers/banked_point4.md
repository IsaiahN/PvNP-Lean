# Banked point 4: the existence of ORTH proves nothing about universal tracelessness

Status: banked as a **logical distinction** (not a probability statement, not
a hardness claim). No P=NP/P!=NP claim.

## The distinction

ORTH (flat-spectrum Hadamard layers) exists as a well-defined mathematical
object: weight `n/2`, `W₁W₁ᵀ = nI`, the dial_67 exact parity zeros, the
dial_68 rank `2^{n/2}`. **Its existence is proved.**

"ORTH's layer is traceless" (universal, all instrument classes including
future, uninvented ones) is a different statement about a different object.
It is not proved by ORTH's existence, and it cannot be proved by search,
because "all instrument classes" is an open set (the halting-problem shape).

What is banked is the class-delimited ledger: moments, marginals,
conditioning, distillation, RM correction, truncation, rank features —
each with its exact failing term (see `papers/banked_orth_traceless.md`).
The universal claim would settle the hardness of depth-3 CircuitSAT for
ORTH families; the ledger settles only this: the instruments we built fail.

## Why CircuitSAT is not discredited by point 4

CircuitSAT as a problem is _not_ reduced to traceless families:

1. Depth-3 CircuitSAT is a _class_ of circuits, not one family. The
   traced families (IRM-like, block, nested, cyclic-Maj) are circuits in
   the class, and the counters work on them (dial_64/66/68). Discrediting
   depth-3 CircuitSAT would require discrediting the traced side too;
   nothing in point 4 touches it.
2. Point-4's universal claim, if it were true, would give a _lower bound_
   witness for ORTH-like circuits (a family with provably no trace in any
   class). That would imply hardness of those circuits, which is a
   consequence *about* CircuitSAT, not about its validity: CircuitSAT
   exists, is NP-complete, and is the canonical anchor problem regardless
   of lower bounds against it.
3. A problem is "discredited" only if its standard formulation is shown
   to be misposed. Depth-3 CircuitSAT's formulation (a counting function
   over a circuit class) is untouched by any ORTH result: ORTH is a
   subfamily, CircuitSAT is the class. A hard subfamily strengthens the
   problem; it does not discredit it.

The tracelessness question therefore reaches only its own family, not
CircuitSAT.
