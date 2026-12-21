# WATSON loop sqbound_01 - squared-clock empty bound: linear candidate refuted by wide query trees, corrected rank bound, persistence open

QUESTION: For the squared combined clocks kappa=(s+x+1)^2 and
kappa=(s+x)^2, prove or refute the combined room's conjectured
empty-oracle bound q <= s+x+2*floor(sqrt(x+1))+2 (checked there
for sizes <= 5 at fixed fuel 200), and derive from a corrected
bound whether gap points persist at K=k^2 for all k, or whether
the bound stops separating above a threshold (spectra coincide
above B0). Effect terms: a true empty bound of order o(gadget)
plus a growing oracle gadget family would prove gap persistence
at every k^2; refutation of the linear candidate removes that
route.

DOMAIN CENSUS (per object, never averaged):
- D1 conjectured-bound probes (compiled replica this loop,
  correct Lean pairing, validated against the combined room's
  kernel witnesses at K=9,16,25,36): actors all codes of exact
  sizes 1..6 at clock fuel (s+x+1)^2 and (s+x)^2, inputs
  x <= 200 (sizes <= 5) resp. x <= 200 (size 6): no violations.
  Wide-tree actors prec succ (queryTree n) (queryTree n =
  right-nested pair tree of n+1 query leaves, size 2n+3 for the
  prec code), inputs x = m^2 (pair 0 m), m <= 30, n <= 59:
  violations from (n,m) = (13,4) upward. Currency: empty query
  count q = m*(n+1) against bound 2n+3+x+2*floor(sqrt(x+1))+2.
- D2 corrected-bound proof: actors all codes, all fuels, all
  oracles (the proof never uses emptiness); currency query
  count q <= codeSize c * (F+1)^(rank c), rank = prec/rfind'
  nesting depth. Anchors `query_bound`, `tmCost_query_bound`
  (kernel, standard trio in #print axioms).
- D3 kernel counterexample: actor prec succ (queryTree 17)
  (size 37, rank 1) at input 16 = pair 0 4; currency empty
  q = 72 = 4*18 at fuel 2916 = 54^2 (clockSq1, s+x+1 = 54)
  and at fuel 2809 = 53^2 (clockSq0, s+x = 53), against
  conjectured bound 63 = 37+16+2*4+2. Anchors
  `wideTree_sq1_eval`, `wideTree_sq0_eval`,
  `conjBound_false_sq1`, `conjBound_false_sq0` (native).
- D4 finite gap points (Lean, native): generated tables
  codesUpTo 7 at clockSq1 K=64 excluding (64,22) and
  codesUpTo 4 at clockSq0 K=16 excluding (16,9), completeness
  lifts replayed from the combined room; threshold-oracle
  witnesses rfind' (comp right (rfind' query)) at input 2,
  threshold 17, attaining 22, and rfind' (prec query query)
  at input 0, threshold 1, attaining 9. Anchors `sq1K64_gap`,
  `sq0K16_gap`.
- D5 compiled replica probe (evidence grade only, this loop):
  exhaustive empty spectra at clockSq1 k=8 (union
  {0,1,2,3,4,5,8}), k=9 (union {0..8}), k=10 (max 21, missing
  15,17,19,20) and clockSq0 K=16 (union {0,1,2,3}); oracle
  gadget G2b = rfind' (comp left (rfind' query)) padded by
  pair-with-zero to representation size at input 0 or 1,
  threshold oracles optimised per k: attains 46 at k=10,
  121-137 at k=17..24, against wide-tree empty lower bounds
  4 at k=10 and 18 at k=24 (lower bounds only, not maxima).
  Wide-tree empty values at clock representations grow like
  max over 2L+m^2 approx k of m*(L+1), about 0.19*k^(3/2)
  (27 at k=29: L=8, m=3). PL replica only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in combinedclock_01. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_combinedclock_01.md` (read in full): gap points
  (9,2),(16,3),(25,4),(36,7),(49,7) at clockSq1, (4,2) at
  clockSq0, pump ranges, conjectured empty bound checked
  sizes <= 5 at fuel 200. Prediction: the fuel-200, size<=5
  check cannot see wide query trees (leaf count grows with
  size), and at clock fuel the wide prec family succeeds
  because its guard inputs stay below (s+x+1)^2. Corroborated
  by D1/D3.
- `lean/CombinedClockShadow.lean` (read, READ ONLY, replayed
  with attribution into the new file, not imported): codeSize,
  pumpCode, evalB/costB, codesUpTo completeness, clock
  definitions, table lifts. Prediction: completeness lifts
  finite tables at K=k^2 to all codes. Corroborated at K=64
  and K=16 (D4).
- `lean/SlotIIAtom.lean` section 11 (OEvalnQ definition, read):
  fuel decreases only on prec/rfind' recursion; pair/comp keep
  fuel; every node guards its input by fuel; Nat.pair is the
  max-block pairing (pair 0 m = m^2, pair a m >= max(a,m)^2).
  Prediction behind D2: a fuel induction interleaved with code
  induction bounds queries by size times (F+1)^rank; behind D1:
  top-level prec/rfind' iteration counts are at most about
  sqrt(x), so a wide cg tree multiplies queries by about
  sqrt(x) times its leaf count.
- Compiled probes this loop: python replica of OEvalnQ with
  the Lean max-block pairing (D1, D4-spectra, D5), validated
  against the combined room's four kernel oracle witnesses
  before use.
- Sources not opened this loop: sister-room files not present
  at HEAD adb72887 in this checkout (collapse and consumed
  rooms land separately); never ABSENT, only not opened here.

VERDICT (per squared clock):
- Conjectured bound q <= s+x+2*floor(sqrt(x+1))+2: REFUTED for
  both squared clocks at clock fuel, for all sufficiently wide
  query trees (D1/D3). Smallest violations found by replica:
  prec succ (queryTree 13) at x=16, q=56 > 55 (sq0) resp. 56 >
  55 at sq1 fuel 46^2; the Lean-witnessed instance is
  queryTree 17, q=72 > 63 (D3). Mechanism: prec iterates
  m = 4 times over input pair 0 4, and each iteration pays all
  18 query leaves, while the bound charges the tree only its
  size once. No violations at sizes <= 6, x <= 200 (D1), so
  the combined room's size<=5 probe was correct as far as it
  went.
- Corrected bound (proved, kernel): for every oracle O, fuel F,
  code c and successful evaluation with q queries,
  q <= codeSize c * (F+1)^(rank c) (`query_bound`), and the
  tmCost form (`tmCost_query_bound`). The same bound holds for
  empty and oracle (the proof never uses emptiness), so it
  cannot separate spectra: at clockSq1 representations
  s+x+1=k, F=k^2, its maximum over representations grows like
  k * (k^2+1)^(rank) with rank up to about k/3 for prec towers,
  faster than any fixed gadget family. A separating bound must
  exploit emptiness (query answers constant 0 collapse wide
  tree outputs to 0 and constrain prec/rfind' values), not
  only fuel and size.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN. New finite
  gap point PROVED (native, D4): (64,22); hence
  `clockSq1_not_attainable'`. PL replica (D5) supports gaps at
  k=9 (empty {0..8}, oracle attains 36 and 47) and growing
  nested-rfind values (137 at k=18..24) above wide-tree empty
  lower bounds (18 at k=24), but no proved empty upper bound
  below the gadget family exists: the conjectured linear bound
  is false (wide trees already reach about 0.19*k^(3/2) empty
  queries at clock representations), and the corrected rank
  bound is oracle-uniform and too weak. Exact missing step: an
  empty-specific bound q_empty(c,x) <= Phi(s,x) at fuel
  (s+x+1)^2 with max over s+x+1=k of Phi below the nested
  rfind' gadget values (about k^2 scale in D5, stepwise), or
  an empty spectrum characterisation at the gadget values.
  The wide-tree family shows Phi must be at least of order
  k^(3/2) (maximising m*(L+1) subject to 2L+3+m^2 approx k),
  so any Phi of order k^(3/2) with constant below the gadget
  constant would suffice and Phi of order k would not (false).
  Neither GAP-PERSISTS-PROVED nor DERIVED-ABOVE-B0 is earned:
  saturation above a bound would need the same empty bound
  from the other side (every gadget value empty-attained),
  also unproved.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same missing
  step. New finite gap point PROVED (native, D4): (16,9) at
  K=16 (combined room had (4,2) at K=4 in Lean and a PL gap at
  K=16); `clockSq0_not_attainable'`. Conjectured bound refuted
  at clockSq0 fuel by the same wide tree (D3). No sq0 gap at
  K=9 is claimed (PL spectra coincide there, combined room).
- Collapse implication (slots 4 vs 5): this loop gives no
  grounds to collapse the squared clocks into the linear
  family or to drop a squared slot from any minimum covering
  set. GAP-PERSISTS would have split squared from linear;
  DERIVED-ABOVE-B0 would have merged them above a bound. Both
  are unproved here, and the refuted linear bound removes the
  previously named candidate route to persistence. The
  squared-clock slot must therefore be retained as unresolved
  in the minimum-set question (not covered by the linear
  slot, and not proved distinct from it). The finite gaps
  (64,22) and (16,9) are bounded-violator compatible as finite
  points; they do not decide the slot.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx; native chunks itemized in the file header:
`wideTree_sq1_eval`, `wideTree_sq0_eval`, the two
`conjBound` inequalities in `conjBound_false_sq1/sq0`
(kernel decide stuck on Nat.sqrt), `sq1K64_table`,
`sq1K64_oracle`, `sq0K16_table`, `sq0K16_oracle` carry
Lean.ofReduceBool; `query_bound` and `tmCost_query_bound`
are kernel standard trio (see #print axioms).
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not
updated this loop.

Closures searched: conjectured bound over sizes <= 6, x <= 200
at both clock fuels (no violations) and wide-tree family
n <= 59, m <= 30 (violations from (13,4)); exhaustive empty
spectra clockSq1 k <= 10 and clockSq0 K=16 (PL replica);
nested-rfind gadget G2b padded, k <= 24 (PL replica);
Lean-native finite gaps at clockSq1 K=64 and clockSq0 K=16.
Not searched: Lean table at clockSq1 K=81 (codesUpTo 8 in
Lean; PL replica exhaustive only), any empty-specific
separating bound of order k^(3/2), sq0 gaps above K=16 in
Lean, gadget families beyond G2b at k > 24.
