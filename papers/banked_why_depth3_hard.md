# Why depth-3 is hard (banked statement)

Status: banked as the **characterization the searches converged to**. It is a
statement about the measured structure of threshold circuits, not a proof
about P vs NP.

## The statement

Depth-3 threshold circuits have a middle layer whose output patterns are
stored as **parity relations, not as counts**. Every instrument that reads
weights, spectra, moments, marginals, or low-order statistics sees nothing —
the layer is flat-spectrum and maximally orthogonal (Hadamard/ORTH:
`W₁W₁ᵀ = nI`, every row weight `n/2`, `‖W‖_F²/‖W‖_2² = n`), so those
readings all come back flat. The count readout collapses patterns that
differ only by parity into the same state, but the next layer's threshold
distinguishes them, so the count is not a sufficient statistic. To count
exactly, any method must carry the parity classes — and at the next order the
parity structure itself splits (the 8-way wall, spread 1/8192 at k=3,
1/1048576 at k=4), so carrying it is exponential in the number of coordinates.

## Evidence trail (exact numbers, do not re-derive)

- OT (dial_67): off-class 4-way moments exactly 0; on-class values by equality
  pattern ((4,): 11/256, (2,2): 3/256, (1,1,1,1): -1/256 at k=3).
- Rank structure (dial_68): ORTH truncation needs rank `2^{n/2}` full.
- Residual by order (dial_69): 4-way is equality-priced (`n`-poly bond);
  8-way splits inside equality classes by 4-subset xor ((2,2,2,2): 5/131072
  vs 21/131072; distinct: -5/16777216 vs 11/16777216).
- Refuted instruments (banked ledger with failing terms, non-redial):
  `papers/banked_orth_traceless.md`.

## One-line version

The information the next layer needs is stored in a representation that no
count-based or low-order method can read, because the transformation that
created it deleted the count-level trace while leaving the parity-level
trace — and the parity-level trace doesn't compress.
