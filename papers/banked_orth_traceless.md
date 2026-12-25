# Banked finding: ORTH (flat-spectrum) layers are traceless by construction — DO NOT RE-DIAL

Status: banked as a **scoped negative with exact failing terms** (Python exact
computation + kernel certificates where marked). Not a universal impossibility
proof. PIL (practitioner instruction): this row exists so nobody re-dials the
instruments below on ORTH/Hadamard families.

## What "traceless by construction" means here

The Walsh–Hadamard bottom layer (`H_{2^k}` rows, ±1, `W₁W₁ᵀ = nI`, every row
weight `n/2`, maximally flat spectrum) carries its information **not in
weights, not in counts, not in singular directions, not in low-order jointly
computed statistics** — it is stored in parity relations between rows.
Every instrument that reads weights/spectrum/counts comes back flat:
the trace mechanism is absent *by construction*, the same way a lab-grown
diamond's isotope signature is absent by its growth process.

## Banked refutations (exact, do not re-run these instruments on ORTH)

| Instrument | Record | Exact failing term |
|---|---|---|
| Moments/cumulants/tails | dial_49 dichotomy, dial_65 F1 | `K = Θ(n)` needed on spread families; Sheppard `err 0.097→0.077` rebounds on H₁₆ |
| k-marginal LP (TD_k/SA_k) | dial_63 | half-width `Θ(1)` and growing on dense-overlap families |
| Macro-conditioning (`|x|`, top-r SVD of W) | dial_64 | r=1 collapses IRM (+0.42→0) but ORTH stably high-rank standing; `Indep_w` 8x–180x only on IRM |
| Six white-box families (Sheppard, TAP, GW angle, char. fn, polytope, split-cube) | dial_65 | Walls A–D: lattice gap / L2 closure gap / flat truncation / homotopy collapse |
| Distillation student | dial_66 | MLP anti-vanishing: test err grows n=12→14 on *every* family (CYC_MAJ 0.046→0.123) |
| RM(1,k) weight correction | dial_67 | off-class moments exactly 0; on-class spread by rank `3/64` (k=3) / `3/256` (k=4); correction resolves 1/22 (k=3), 1/46 (k=4) |
| Tensor-network truncation | dial_68 | ORTH needs rank `2^{n/2}` full (L1 4→16→32→64, rank 2^{n/2}); cost confirmed `2^{Θ(n)}` |
| Rank-feature / dual-code pricing | dial_69 | rank not a function (k=3: rank1→{3/256,11/256}); dual-code fits redescription (5 unknowns/3 equations); 8-way splits inside equality class by 4-subset xor pattern ((2,2,2,2): 5/131072 vs 21/131072) |

## What survives (the only two live leads)

1. **Count-compressed top + parity-character bond** — but dial_69 shows the
   8-way quad-parity spread (1/8192 at k=3, 1/1048576 at k=4) remains: each
   even order is bond-priced poly, the next order carries a new split. Open
   question: block-xor bond uniform-poly in order m (matroid types polynomial
   in |S|) or super-poly.
2. **WATSON reading-transform** (`watson_T_shape_derivation.md`, `f78dab51`):
   discrete χ-class bond (count × parity classes), priced-or-open. Has not
   been implemented as an estimator.

## Practical instruction to future loops

Do not re-dial moments, marginals, macro-conditioning, distillation, RM
correction, truncation, or rank features on ORTH/Hadamard families — the rows
above close each with exact numbers. Any new instrument must state *which
banked row it refutes* (the exact failing term), or it is a rename, not a
measurement.
