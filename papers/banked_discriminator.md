# Banked discriminator: what determines tracable vs traceless

Status: banked as a **per-instance measurable criterion** (verified against
dial_64/67/68 measurements). It is not a theorem about all circuits.

## The discriminator

The bottom matrix's **symmetry group vs. weight concentration**:

- **Traceless:** `W₁` orthogonal — the symmetry group is the full hypercube
  (all sign flips + permutations act, transitively). Weight perfectly spread
  (`‖W‖_F²/‖W‖_2² = n`). No additive summary survives; only parity relations
  survive (they are preserved by the group's action).
- **Traced:** the symmetry group is small — a block partition, nesting
  hierarchy, or a single shared direction (`|x|`). Weight concentrates on
  few directions (low stable rank, or block-localized mass). Additive
  summaries survive (count classes, block counts, conditioning).

Information-theoretic restatement: the layer's character/Fourier spread.
Traceless = maximally slow decay (full spread, Hadamard rows are characters of
the whole cube). Traced = fast decay (mass at level ≤ 1; Gotsman–Linial
`W^{≤1} ≥ 1/2` for LTFs).

## What this means for Circuit-3 work

Depth-3 CircuitSAT's difficulty **per circuit** is decided by which side its
bottom matrix falls on:
- A traced bottom wiring yields a closed algorithm (mint_45,
  `capp_approx_depth3_of_polyBond`, exact at cost ≤ 3·(n+1)^K).
- A traceless bottom wiring yields the ledger wall (banked in
  `papers/banked_orth_traceless.md` + `papers/banked_depth3_split.md`).
- The threshold between the two is measurable per-instance (stable rank) and
  is the certificate mint_45's `PolyBond` gate checks.

So "does depth-3 fall for this circuit?" is equivalent to "does its bottom
matrix's symmetry group mix transitively?" — the work is: exhibit the
certificate (traced) or prove the transitivity (traceless). The general
question is over all circuits, hence open.
