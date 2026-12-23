# Loop settlement_dial_22: subfunction (BDD-style) DP estimator — exact on symmetric/nested families, 2^t residuals on adversarial family

Scope: Tier C frontier link, manufacture round 22. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start of that round: dial_21 `7e8751dd`. (Record written in
dial_23 round; §28 Lean was appended and left uncommitted at
dial_22 close, built EXIT=0 jointly with §29 in dial_23 —
see dial_23 receipts.)

DECIDES: acceptance counting via DP over distinct residual
circuits under input restrictions (BDD-style), runtime =
(#distinct residuals)×transition cost; residual counts per
test family; general runtime verdict.
HOURS: exact brute-force residual counts (recomputed);
one kernel build (joint with §29, dial_23 receipts).

## Residual notion and correctness

Fix a variable order. After fixing a prefix, each gate
residual is a threshold gate on remaining variables with
adjusted threshold (fixed weighted sum folded in): canonical
residual circuit = gate-wise (subset, weights, adjusted
threshold) tuples. DP over the DAG of distinct residuals
with leaf weights 2^{remaining} counts assignments exactly
by conditioning on the next variable (candidate-internal
correctness, standard BDD counting; Lean §28 binds it as
`accurate_residualbounded` under the bounded-residual guard).

## Residual counts (exact, recomputed)

- F_repMaj^d: residual at level t determined by
  (remaining count, #ones fixed s): t+1 states/level,
  total (n+1)(n+2)/2 ≈ n²/2 nodes (5253 @n=101, 81003 @401)
  — poly ✓.
- Identity gates + top Maj: states per level = t+1 (ones
  count), total O(n²) ✓.
- F_nested: joint residual state = interval index of prefix
  weighted sum among m thresholds: m+1 states/level ✓
  (high-to-low order; comparison-state BDD).
- Random-subset adversarial (dial_13): residual threshold
  vectors (ones fixed per gate) injective in the prefix:
  brute-forced n=14,m=14: distinct vectors = 2^t at every
  t=4,7,10,14 (16/128/1024/16384) — total nodes 2^{n+1}−1,
  DP cost = brute force. FAIL general by exact term
  #residuals ≥ 2^{n/2} at level n/2 (w.h.p. injectivity at
  scale, exact at tested n).
General upper bound: #residuals ≤ Σ_t 2^t = 2^{n+1} trivially;
useful bounds are per-family (symmetry/nesting collapses).
Canonicalization cost (hashing residual circuits) is
poly(size) per node — never the failing term.

Disposition: survivor exactly on low-residual classes
(symmetric/nested), MILESTONE-ONLY (§28
`SubfunctionDPEstimatorHyp`); general FAIL
(`MissingLemma_SubfunctionDPGeneral_conditional` field
`total_bound` refused by adversarial 2^{n+1} node count).
No P=NP/P!=NP claim.
