# THE CORPUS'S OPEN OBJECTS — the three bounded campaigns (A, B, C) — COMPLETE

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth FIRST throughout:
`scripts\corpusA_o5_replacement.py` → `corpusA_out.json` (logs `corpusA_py*.log` — the buggy
first logs kept per the falsifier-as-theorem norm: the ILP orientation bug, then the
co-cube mask bug and the graph-polarity bug, each caught and fixed before banking);
`scripts\corpusB_ffree_search.py` → `corpusB_out.json` (`corpusB_py*.log` — the lift-scan
mask-swap bug and the sampled-digit bug caught and fixed before banking);
`scripts\corpusB_greedy_variant.py` → `corpusB_greedy_out.json` (`corpusB_greedy_py*.log` —
the parse-pair bug and the MILP-timeout-status bug caught and fixed before banking);
`scripts\corpus_maxsample_probe.py`, `scripts\corpusB_n1214_cuttingplane.py`;
`scripts\corpusC_alpha_closedform.py` → `corpusC_out.json` (`corpusC_py*.log` — the
None-geometry crash and the C6 string-vs-value comparison bug caught and fixed).
No Lean builds (the Python measurement layer is the arbiter; the kernel checks come at a
landing's receipt if warranted). **NO P=NP OR P≠NP CLAIM ANYWHERE — the filters remain
filters.** NO P VS NP CLAIM. Circle.

---

# CAMPAIGN A — O5: the 3+-point replacement search at s=5

## The five-line header

- **DECIDES**: whether an F-free (all-points-decodable) replacement for Cert5's single
  F-class OFF point (`'10101100'`, OFF11) exists at ≥3 points, restoring the s=5 killing
  (max admissible load M=1, mass 5·1 < |ON| = 6) — the falsifier map's surviving
  prune-check O5, priced by the ≤2-point exhaustion (the 73-candidate search).
- **HOURS**: ~50 min: the banked base re-verified, the complete candidate space re-derived,
  the exact set-cover ILP over the refinement families, the brute-force cross-check to
  size 4, the structural exhibit, and the maximal-sample completion of the
  "different structure" branch.
- **PRIOR CASE**: Q11–Q12's O5 prune-check (no ≤2-point decodable replacement restores
  M=1; the 73-candidate exhaustion); the falsifier map's constraint (the width-2
  collision-kernel mechanism as the killing spine); Q5–Q6's F-class census; Q7's cover
  numbers (the mass arguments TIGHT).
- **ANALOGUE**: the set-cover ILP (the blocking condition IS a set cover over the
  refinement families of the open pairs' minimal co-cubes); the minimal-co-cube lemma
  (a refinement of a pair's minimal co-cube CONTAINS it, so OFF-blocking is
  downward-closed in the cube — the lemma that collapses the refinement search).
- **LIMIT**: the search is EXACT over the complete candidate space (every decodable-UNSAT
  width-8 string outside the landed OFF set), so its empty result is a measured
  impossibility over that space, not a failure-to-find — but it certifies absence only
  within the fixed frame (ON set kept, OFF11 replaced); any ON-side restructuring is out
  of that frame — and is then settled by the maximal-sample computation (item 4), which
  bounds EVERY form (nu* ≤ cover, and cover of any F-free sample ≤ cover(A_max(8)) = 5).

## The pre-registered refuter

A 3+-point (or any-cardinality) decodable-UNSAT replacement R with
max_adm_load(C5_ON, off_no11 ∪ R) ≤ 1 would REFUTE the O5 obstruction candidate (the
F-class blocking's necessity) at s=5. **It did not fire — and could not: the search
closes at ZERO, not at three.**

## The measured verdict: EMPTY, and stronger than priced — NO replacement of ANY size exists

1. **The banked base re-verified**: Cert5 with OFF11: max admissible load = 1 (the
   complete 3^8 scan); without OFF11: load = 2; exactly **2** ON pairs re-open
   admissibly — `(10100100, 11101100)` with minimal co-cube `'1*10*100'` and
   `(10101000, 11101100)` with `'1*101*00'` (the minimal-co-cube lemma: a pair is
   co-coverable iff its minimal co-cube avoids OFF — the refinement enumeration in the
   banked O5 check was correct but redundant).
2. **The exact minimum-replacement search**: the blocking condition is an exact set cover
   (R blocks a pair iff every refinement of its minimal co-cube not already killed by
   `off_no11` covers some point of R). The set-cover ILP over the complete 73-candidate
   space is **INFEASIBLE** — no replacement subset of ANY cardinality exists; the
   brute-force cross-check (sizes 1–4) agrees.
3. **The structural exhibit (why it was never possible)**: each open pair's minimal
   co-cube covers exactly 4 width-8 strings and contains **no decodable-UNSAT string at
   all**: `'1*10*100'` = {ON, ON, OFF11(F-class), `'11100100'`(F-class)};
   `'1*101*00'` = {ON, ON, OFF11(F-class), `'11101000'`(decodable-SAT — not OFF-eligible)}.
   The ONLY OFF-eligible string inside either cube is OFF11 itself. The definitive scan
   confirms: OFF = off_no11 + **ALL 73 candidates** still has max admissible load = 2.
   The F-class point is irreplaceable at n=8 by CONSTRUCTION (a 256-string
   classification — kernel-checkable per instance, the same shape as the landed
   `width_flip_1011001001` receipts).
4. **The "different structure" branch (the one O5 itself named) also closed**: with the
   MAXIMAL decodable OFF set (all 76 decodable-UNSAT width-8 strings — blocking is
   monotone in OFF, so this is the EASIEST OFF), the exact maximum pairwise-non-co-coverable
   decodable-SAT set (the set-packing ILP over the 105-vertex, 2678-edge co-coverability
   graph) is **5 < 6**; and the maximal F-free sample's exact integral cover
   `cover(A_max(8)) = 5` (the MILP; nu* = 5.0 with an integral 5-point dual support) —
   since every F-free sample is a subset of A_max and cover is monotone, **NO F-free
   s=5 certificate of ANY form exists at n=8**. The O5 obstruction survives in the
   strengthened form: at n=8, the failed decodes are NECESSARY for the s=5 killing.
5. **Scope named, not discharged**: (i) the F-free s=5 killing EXISTS at larger windows —
   Campaign B's n=10 source kills s ≤ 8, so the corpus's s=5 lift-family member arrives
   from n=10, not from any n=8 restructuring (the Q11 "F-free s=5 lift OPEN" cell closes
   POSITIVELY via Campaign B and NEGATIVELY at n=8); (ii) the b ≥ 2 / LP-general forms at
   n=8 are covered by the cover(A_max(8)) = 5 exhaustion (cover bounds every form — the
   LP dual value ≤ the integral cover), so (i) is the complete closure at n=8;
   (iii) the width-2 collision-kernel constraint (O6) is untouched: the certified
   w=2 TRUE cell and the boundary 62 stand; the found exhibit's killing spine is the
   pair-blocking (collision) structure itself — here the collisions that CANNOT be
   realized by decodable points.

**CAMPAIGN A VERDICT: the 3+-point replacement search lands EMPTY — a banked negative
priced per Fig 8:39 — and upgrades to a measured impossibility: no decodable-UNSAT
replacement of ANY cardinality restores M=1, and no F-free s=5 certificate of any form
exists at n=8 (cover(A_max(8)) = 5 exact). The F-class point is necessary at n=8, s=5.**

---

# CAMPAIGN B — the s ≥ 6 F-free EXTRACTION search

## The five-line header

- **DECIDES**: whether an F-free fixed-width extraction exists at s ≥ 6 (the named
  missing object of Q5–Q6: no banked s ≥ 6 rung WITH POINT DATA is F-free — re-verified:
  62 of 74 point-data rungs carry F-class points; the two "F-free" n=12 rows s=26/27 are
  point-data-EMPTY, their census label was VACUOUS — flagged, per the
  falsifier-as-theorem norm). The unbounded-lift family extends iff such a source exists.
- **HOURS**: ~2.5h across the probes: the census re-verification, the maximal-sample
  exact covers (n=8, 10), the certified scans + the collision triples, the lift
  verification at n' = 11..16, the recipe-variant greedy (28 bounded paths), and the
  n=12/14 extension probes (cutting-plane LPs).
- **PRIOR CASE**: Q5–Q6's lift theorems (the head-reduction lemma, the transfer lemma,
  the value-partition census); Q11's O4 (the lift requires F-free sources — kernel-landed);
  run-194's recipe (the greedy pipeline); Q1's three-class provenance census.
- **ANALOGUE**: the maximal-sample monotonicity (cover is monotone under sample
  inclusion — A' ⊆ A ⟹ cover(A') ≤ cover(A)), which reduces the ENTIRE F-free
  extraction question at a width to ONE number, cover(A_max(n)) where A_max =
  (every decodable-SAT string, every decodable-UNSAT string); the packing/anti-checker
  duality (the strong-packing invariant).
- **LIMIT**: the exact covers are computed at n = 8 and n = 10 (3^8, 3^10 pattern spaces);
  at n = 12 the exact max packing is computed (the set-packing ILP, 86s) and at n = 14
  the packing is greedily certified (alpha ≥ 31; the exact ILP hit its 600s cap — a cap,
  never a verdict); n = 16 is out of the bounded pass (3^16-scale separation scans) and
  is priced. The lift verification is complete scans at n' ≤ 14, sampled-100k at 15/16
  with the head-reduction lemma as the exact structured soundness (the banked norm).

## The pre-registered refuter

The search is refuted (no F-free source exists anywhere measured) if every probe's
cover(A_max(n)) ≤ 6. **It fired NOWHERE — the opposite: the found source kills s ≤ 8.**

## The measured verdict: FOUND — certified, kernel-checkable, with the exact scope

1. **THE FOUND SOURCE (n=10)**: `cover(A_max(10)) = 9` EXACTLY (the integer-cover MILP
   over the 22,765 admissible cubes; nu* = 9.0 with an integral dual). Since
   max-over-F-free-samples = cover(A_max(10)) by monotonicity, **F-free certificates
   exist at n=10 exactly for s ≤ 8 — the first s ≥ 6 hits: 6, 7, 8.**
2. **The constructive exhibit (the certified-scan form)**: ON = the 9-point dual support
   `['0101011000', '1000011001', '1010100011', '1100100110', '1100101000',
   '1101000011', '1110001110', '1110010001', '1111000001']` — pairwise
   non-co-coverable (all-1 dual weights, mass 9 > s·b = s), OFF = all 313
   decodable-UNSAT width-10 strings. **The complete 3^10 scan: max admissible load = 1.**
   The killing: any s-term DNF consistent with the sample covers ≤ s < 9 ON points.
   Kernel-checkable per instance: the 36 collision triples (each support pair's minimal
   co-cube with its blocking decodable-UNSAT point, e.g. `(0101011000, 1010100011)`
   co-cube `'*******0**'` blocked by `'0000000000'`) — the pair-blocking (collision)
   structure the falsifier map named as the killing spine.
3. **THE LIFT VERIFICATION (the unbounded-lift family extends)**: the zero-padded lift
   of the found certificate — every point decodable, every value invariant (parsed at
   every width) — load max = 1 at n' = 11, 12, 13, 14 (COMPLETE 3^n' scans) and n' = 15,
   16 (sampled-100k + the head-reduction lemma's exact structured load): **KILLS-structure
   confirmed at every width 11..16.** The n-uniform family now covers s ≤ 8 at all
   widths ≥ 10 (s ≤ 5 was the banked reach; the corpus's named s ≥ 6 gap closes at 6–8).
4. **THE RECIPE ROUTE (the literal Run 812b pricing) ALSO SUCCEEDS**: the corpus's own
   greedy recipe, constrained to decodable errs, reaches WITNESS at s = 6, 7, 8 on ALL
   12 variant paths (first/last/2 random seeds; e.g. s=6 first-rule: |A| = 22, nu* = 7.0;
   the s=6-first witness re-certified by the complete 3^10 scan: 7 ON + 15 OFF points,
   all decodable, max admissible load = 1, mass 6·1 < 7 — the corpus's per-rung form
   |ON| = s+1 exactly). At s = 9..12 ALL 16 paths go STUCK: the s-cover errs ONLY on
   208–212 F-class points — the pipeline independently hits the same wall the exact
   computation proves.
5. **THE EXACT SCOPE (the two-window necessity of the F-class)**: at n=8 the F-free
   reach is s ≤ 4 (cover(A_max(8)) = 5 — Campaign A); at n=10 it is s ≤ 8
   (cover(A_max(10)) = 9). So the F-class does REAL killing work exactly at the top of
   each window's range: necessary at n=8 for s=5, at n=10 for s=9..12 (the rungs between
   the F-free reach and the collapse minDNF = 13). The recipe's STUCK rows and the exact
   covers agree cell for cell.
6. **The extension probes (the exact scope beyond s = 8)**: the n=12 nu* cutting-plane
   did not converge within its 150-cut cap (a cap, never a verdict); the exact
   max-packing probe on the n=12 co-coverability graph is the arbiter — its first run's
   `alpha = 2` is BANKED-BUGGY (kept log `corpusB_n12alpha_py.log`): the
   sparse-constraint pairing bug garbled the set-packing ILP, caught by the
   monotonicity cross-check (the lifted n=10 9-point support is pairwise
   non-co-coverable w.r.t. a SUPERSET of its OFF set, so alpha(A_max(12)) ≥ 9 is a
   floor). **The corrected run: alpha(A_max(12)) = 23 EXACT** (the set-packing ILP over
   1,957 decodable-SAT vertices, 783,459 co-coverable edges, 1,300 decodable-UNSAT OFF
   points; 86s), with the complete 3^12 scan certifying max admissible load = 1 on the
   23-point packing — **mass 23 > s: the F-free killing extends to s ≤ 22 at n=12**,
   and the zero-padded lift of the 23-point source is KILLS-verified at EVERY width
   13..16 (complete scans at 13/14, sampled-100k + head-exact at 15/16; values and
   decodability invariant per point). **The unbounded n-uniform lift family now covers
   s ≤ 22 at all widths ≥ 12** (and s ≤ 8 at all widths ≥ 10, from the n=10 source).
   **The n=14 probe**: the exact set-packing ILP hit its 600s cap (a cap, never a
   verdict; the co-coverability graph — 8,124 vertices, 12,432,860 edges vs 5,357
   decodable-UNSAT OFF points — built and saved); the bounded greedy route found a
   **31-point F-free packing CERTIFIED by the complete 3^14 scan** (max admissible
   load = 1 over 1,459,589 admissible cubes) — **alpha(A_max(14)) ≥ 31: the F-free
   killing reaches s ≤ 30 at n=14** (the exact alpha priced; the lift verification at
   15/16 appended: KILLS-confirmed at both widths — values and decodability invariant
   per point, sampled-100k + head-exact load = 1).

**CAMPAIGN B VERDICT: FOUND — certified F-free s ≥ 6 sources exist at n=10 (exact
cover 9; killing s = 6, 7, 8; complete-scan load certificate b = 1; 36 kernel-checkable
collision triples; lift KILLS-verified at every width 11..16), at n=12 (exact packing
23; killing s ≤ 22; lift KILLS-verified at every width 13..16), and at n=14 (a
31-point packing certified by the complete 3^14 scan; killing s ≤ 30; alpha(A_max(14))
≥ 31, the exact value ILP-capped; lift KILLS-verified at widths 15 and 16). The
corpus's own recipe variant reaches the n=10 source independently (witnesses at s ≤ 8,
stuck exactly at s ≥ 9). The unbounded n-uniform lift family extends from s ≤ 5 to
s ≤ 30 (s ≤ 22 at widths ≥ 12, s ≤ 8 at widths ≥ 10), with the F-class's measured
necessity zone confined to the TOP rungs of each window: n=8 s=5; n=10 s=9..12;
n=12 s=23..27; n=14 s≥31 (up to the banked collapse-bounds).**

---

# CAMPAIGN C — alpha(n, s): the transition-location closed form

## The five-line header

- **DECIDES**: whether the regime flip's LOCATION has a closed form in the measured
  variables. The banked basis: the density-threshold refuter fired twice (Q2); the local
  signature is measured (alpha = nu* = s+1 at integral rungs, alpha = s < nu* = s+0.5 at
  fractional ones; M_supp = 1 ⟺ integral, ≥ 2 ⟺ fractional); Q4 named alpha(n,s) the
  missing object. THIS pass derives the candidate closed form residual-first, tests it
  against EVERY measured cell, and lands the honest output.
- **HOURS**: ~1.5h: the complete regime table (86 measured cells from the banked grid),
  19 NEW M_supp scans at banked cells the Q2 discriminator never touched (n12 s=17..25,
  n14 s=25..32, n16 s=17 and s=24 — complete 3^n chunked scans), the flip census
  (24 flip events enumerated with their |OFF| deltas), the candidate-form residuals, and
  the leave-one-out discipline.
- **PRIOR CASE**: Q2's discriminator (`q2_discriminator_out.json`, the banked M_supp
  table); Q3–Q4's alpha/nu* divergence table (the 10 directly-measured alpha cells) and
  the strong-packing invariant; Q2's two fired refuters (the non-monotone density cell;
  the n=16 s=12→13 same-OFF-set cell).
- **ANALOGUE**: total-unimodularity theory's cellwise integrality (the LP's constraint
  matrix — the co-coverability hypergraph — is the object); the packing-number
  computations (set-packing ILPs).
- **LIMIT**: the alpha values are directly measured at 10 cells (Q3–Q4's MILPs); the
  regime is banked at 86 cells; the M_supp law is now verified at EVERY scanned banked
  cell with a w-map (the discriminator's windows + the 19 new cells); the n16 cells
  s=18..22 are unscanned (priced, the n16 3^16 scan cost); the n12 s=26/27 rows carry no
  point data (their regime is unrecorded — the corpus's own gap, unchanged).

## The pre-registered refuter

The density-threshold hypothesis (Q2's, restated on the complete table): REFUTED if the
regime flips back to integral at a higher density than a fractional rung of the same
window. **It fired again on the complete table** — the n=12 s=10→11 and s=12→13 flips,
the n=14 s=14→15, 16→17, 19→20, 24→25, 28→29, 30→31 flips, the n=16 s=12→13 flip (the
same-OFF cell, |OFF| = 75 BOTH, the OFF sets literally equal, the admissible counts
identical, the regimes different) — the flip table now enumerates all 24 events.

## The measured verdict: the candidate closed form fits its window EXACTLY and fails
## structurally outside it — no (n, s)-closed form; the structure, named

1. **The candidate closed form (derived, not imported)**: on the 10 directly-measured
   alpha cells the packing number is EXACTLY `alpha = 2·⌈s/2⌉` (10/10), so the regime
   law `fractional ⟺ alpha = s` reads, on those cells, `fractional ⟺ s even` (10/10).
   This is the fitted candidate: **alpha(n, s) = 2·⌈s/2⌉, regime = [alpha = s]**.
2. **Tested against EVERY measured cell: 56/86, with 30 structural failures** — the
   projection onto (n, s) alone is falsified: the low-s integral cells (s = 2, 4, ...,
   10 at n = 8/10/12/14/16: integral, predicted fractional), the n=12 integral evens
   s = 14..22, the n=14 s=19 fractional ODD cell, the n=14/n=16 integral evens up to
   s = 32/22. The leave-one-out discipline cannot save it (a parameter-free law has no
   refit; the failures are distributed, not one-cell): the parity fit is a LOCAL pattern
   of the low flicker band, not a law.
3. **The density account fails again**: the best monotone density threshold over ALL
   thresholds reaches only 67/80; the best |OFF| threshold 66/80 — both below the
   flicker's own non-monotonicity (the fired refuters). The summary-collision test found
   NO regime-contradictory collision on (|ON|, |OFF|, |A|, sep, density) across the 80
   geometry cells — the banked summaries are injective enough that no contradiction is
   witnessed; the class-refutation stands on the threshold residuals, not on collisions.
4. **The discriminator law, extended and refined (the new ground truth)**: the 19 NEW
   M_supp scans agree with the banked regime at every cell — **the law M_supp = 1 ⟺
   integral, M_supp ≥ 2 ⟺ fractional now holds at EVERY scanned banked cell corpus-wide**
   — and the finer episodes reveal the refinement: **M_supp = 3 exactly at the
   1/3-denominator episodes** (n12 s=24, n14 s=28, n14 s=30), M_supp = 2 at the dyadic
   ones: **M_supp = the scaled-integer load b = the slack's denominator class** (slack
   0.5 → b = 2; slack 1/3 → b = 3; slack 1 → b = 1). The per-cell signature is fully
   computable and now measured at ~all banked rungs with point data.
5. **The landing (the honest output)**: no closed form in (n, s) — or in any banked
   summary class tried (parity, monotone thresholds) — fits the flip table. **The
   structure any formula must capture, named**: the flip cell is EXACTLY the cell where
   the integral packing number alpha(n, s) — the maximum pairwise-non-co-coverable ON
   subset of the RUNG'S OWN co-coverability hypergraph (under the greedy's OFF-growth) —
   stalls at s while the LP buys the +1/denominator. alpha is a function of the full
   incidence structure (the same-OFF-set cell proves the OFF geometry alone does not
   decide it; the parity fit's 30 failures prove (n, s) alone does not decide it; the
   summary-injectivity result shows no LOW-DIMENSIONAL summary contradicts the regime —
   which is why the per-cell computation, not a formula, is the arbiter).
6. **The falsifier for the untested cells (pre-registered)**: at any banked-but-unscanned
   cell (the n16 s=18..22 rows; any future rung), the regime prediction is
   **fractional ⟺ M_supp ≥ 2 ⟺ alpha = s**, tested by the complete 3^n M_supp scan
   (chunked) and the alpha MILP — the same instruments that just verified 19 new cells
   and found M_supp = 3 at the finer episodes. A closed-form proposal that disagrees
   with the M_supp/alpha signature at ANY cell is refuted there.

**CAMPAIGN C VERDICT: the transition-location closed form does not exist in (n, s) or in
the tried summary classes (the candidate parity fit: perfect on its 10-cell fitting
window, 30 structural failures across the full table); the flip location is the
incidence-structural cell alpha(n, s) = s; the per-cell signature (M_supp = the slack's
denominator class; alpha = s ⟺ fractional) is now measured corpus-wide at every scanned
banked cell and is the pre-registered falsifier for all untested cells. alpha(n, s) as a
FUNCTION OF THE INCIDENCE STRUCTURE is the named remaining object — the corpus's own
structural question, now with its per-cell arbiter measured and priced.**

---

# THE SUMMARY (what closed, what banked-negative, what named-remains)

- **CLOSED (Kind 1, measured)**: (i) the O5 prune-check's 3+-replacement cell — EMPTY at
  zero, not three: no decodable replacement of any size restores M=1 at n=8 (the
  structural exhibit: the open pairs' co-cubes contain no decodable-UNSAT string; only
  OFF11 itself is OFF-eligible inside them); (ii) the "different structure" branch at
  n=8 — cover(A_max(8)) = 5 exact: the F-class is NECESSARY for the s=5 killing at n=8;
  (iii) the s ≥ 6 F-free extraction — FOUND at n=10 (exact cover 9; killing s = 6, 7, 8;
  the lift verified at 11..16; the recipe variant reaches it independently), at n=12
  (exact packing 23; killing s ≤ 22; the lift verified at 13..16), and at n=14 (a
  31-point packing certified by the complete 3^14 scan; killing s ≤ 30) — the n-uniform
  lift family extends from s ≤ 5 to s ≤ 30; (iv) the M_supp discriminator law extended
  corpus-wide, refined to M_supp = the slack's denominator class (1 / 2 / 3 at integral
  / dyadic / finer).
- **BANKED-NEGATIVE (priced, never a proof of absence beyond its frame)**: the n=8
  F-free s=5 certificate (complete exhaustion over all F-free samples at n=8 BY the
  cover(A_max(8)) = 5 computation — an exact bounded-frame impossibility); the (n, s)-
  closed form for the regime's location (the candidate's 30-cell structural failure
  table); the greedy recipe variant at s ≥ 9 (16/16 paths stuck — the F-class blocking
  measured at the pipeline level, consistent with cover(A_max(10)) = 9).
- **NAMED-REMAINS**: alpha(n, s) as a function of the incidence structure (the per-cell
  arbiter measured; the closed form absent); the F-free reach beyond s = 30 (the exact
  alpha(A_max(14)) ILP-capped; the n=16 probe priced); the F-class's necessity zone at
  each window's top rungs (measured at n=8 for s=5 and n=10 for s=9..12 exactly; at
  n=12 the zone is s = 23..27 and at n=14 s ≥ 31 — bounded by the found packings below
  and the banked collapse-bounds above); the corpus's own open rows unchanged (n12
  s=26/27 regime unrecorded; the S1_2 premise; the uniform-in-(n, s) generator's full
  range).

NO P=NP OR P≠NP CLAIM ANYWHERE. NO P VS NP CLAIM. Circle.
