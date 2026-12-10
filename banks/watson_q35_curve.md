# Q35 — THE SUPPLY CURVE (the narrowing stack's curve question; THE WALL
# CONVERTED FROM AN ADDRESS INTO A NUMBER)

Written 2026-12-08. Subagent pass, Python only, executing Q35 as posed: across
every available window and carrier, the maximum achievable packing k(n) at the
gate measure, fitted against the demand curves 2s(n)+1 (declared) / s+2
(sharp); the crossing verdict. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO LEAN BUILD. NO
P=NP OR P!=NP CLAIM — the curve is about the TOYS instances (the decode
algebra's own strings at widths 6..17); the filters remain filters.

Bank list: `scripts/q35_curve.py` -> `q35_curve_out.json` +
`q35_curve_registration.json` (Phase 0, frozen first), log
`Temp\opencode\q35_curve_py.log` (compute **~1 min**), and this file. Consumed
VERBATIM: the banked instrument's own
`f_n`/`ftab_for`/`min_hit`/`brute_cube_search`/`contrastive`/`decodable`/
`lift`/`gen_trees`/`c3_rule`/`wired_target` (`scripts/wf_v3_attempt.py`,
imported, not reimplemented); the exact search routines transcribed verbatim
from the banked scripts (the subset DP + `minimal_masks` from
`scripts/q35_n17_probe.py`, the pruned DFS from the same, the per-carrier
profile from `scripts/q47_codesign.py` with ONE declared edit — the banked
NO-side receipts gated behind a flag, ON at every anchor); the banked receipts
`q34_supply_out.json`, `q35_n17_probe_out.json`, `q47_codesign_out.json` +
`wf_v3_design_out.json`, `wf_attempt3_out.json`, and `a2_gap_out.json` (the
80-cell exact alpha table, consumed verbatim — no re-enumeration).

---

## The header

```
DECIDES:     the supply curve k(n) = the maximum achievable packing at the
             gate measure, per window, fitted against the demand curves
             2s(n)+1 (declared, wit <= 2*size) / s+2 (sharp, wit <= size+1,
             Q34's banked datum).  MEASURED, EXACT at every width n = 6..17
             over the EXHAUSTIVE carrier census (134,113 accepted strings;
             a new per-carrier upper bound m(z) <= |I(z)| +
             floor((n-|I(z)|)/2) — the CONTRASTIVE BOUND, asserted per
             carrier — makes the |I| census an exhaustive ceiling):
             k = 3, 5, 7, 8, 7, 9, 10, 11, 12, 12, 14, 14 at
             n = 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17 — LINEAR
             (the ceiling fit maxUB(n) = 0.93n - 0.91), NOT monotone (dips at
             n = 10 and the 16->17 plateau).  THE CROSSING VERDICT: the
             curves CROSS at EXACTLY ONE regime cell — n* = 7, the corpus's
             own first killing window: the reach s(7) = 2 (minDNF(7) = 3
             CERT, Run 183), the declared demand 2*2+1 = 5, and k(7) = 5
             EXACTLY — DEFICIT 0, the decomposition 0 = 0 floor + 0
             shortfall, the only measured regime cell where it vanishes
             (carriers 1010010 / 1010011, |I| = 5 = maxI(7), H = 0, tau = 5).
             At EVERY window n >= 8 the meet is PROVEN IMPOSSIBLE at every
             carrier of any kind (the exhaustive bound: maxUB(n) <
             2s_top(n)+1) — the deficit's PROVEN MINIMUM grows 4 -> 17 -> 45
             -> 53 across the corpus's killing windows (n = 8, 10, 12, 14)
             and reads 5/3/3 measured (4/3/2 proven) at the toy's own regime
             (s = 8, n = 15/16/17).  Under the SHARP datum the crossings
             extend: n = 8 (the EXACT meet 7 = 7 at the census carrier
             10101000) and n = 15/16/17 (met by fresh carriers AWAY from the
             walls class: m = 12/14/14); PROVEN-blocked at n = 10/12/14.  THE
             CORPUS'S OWN CONSTRUCTION CELLS NEVER MEET EITHER DEMAND: the
             banked 80-cell exact alpha table (alpha in {s, s+1} at 80/80):
             deficit-declared >= 1 at every cell, deficit-sharp EXACTLY 1 at
             all 67 alpha = s+1 cells (2 at the 13 stalls); the A_max lane:
             the sharp deficit EXACTLY 1 at every banked width with an exact
             supply number (10, 12, 14; >= 1 at width 8, cover-bound).  THE PLATEAU IS CARRIER-RELATIVE — outcome (c)'s
             precondition CONFIRMED: the walls plateau (16,9),(17,9) holds
             CLASS-wide (Q47) and across the pad lift, but the windows' OWN
             maxima are k(16) = 14 (fresh carrier 1101001111100010, s1 = 13,
             H = 1) and k(17) = 14 — the walls carrier sits 5 BELOW its own
             window's ceiling at both widths.  THE CEILING'S CAUSE (the
             frozen refuter's named object): THE CONTRASTIVE CAP —
             maxI(n) <= n-2 at every measured width (exhaustive; n - maxI in
             {2,3,4} across all 12 widths), so no carrier of any kind is
             all-contrastive and the declared demand 2s+1 outruns every
             carrier from n = 8 on.  VERDICT: (b) + (c) — a measured SPLIT:
             the crossing cell named (n* = 7, both keyings) and the
             carrier-relative growth law named (k(n) ~ 0.9n), while the
             walls class's own deficit (8 declared / 1 sharp) SURVIVES as a
             PROVEN CLASS RESIDUAL (the window's supply cannot rescue the
             class's carrier, and no carrier can host the declared demand).
HOURS:       this pass ~2.5 (the instrument + the exhaustive census + the
             exact stages, ~1 min compute; read + arithmetic + bank; no
             builds).
PRIOR CASE:  Run 877 / Q34 (m = 9 EXACT, the keying-invariant hypergraph,
             the 1+7 decomposition, the sharp wit <= size+1 datum); Run 879b
             / the N17 probe (the decomposition CONFIRMED, (16,9),(17,9)
             FLAT, the skeleton's lift-invariance); Q47 / Run 879c (the
             ceiling CLASS-WIDE, the certificate nu = s1 + H asserted 18/18,
             the sharp gap class-relative); Run 879a / Q36a (the packing-
             feasibility class; the demand table); the banked 80-cell exact
             alpha table (A2's surviving yield); Campaign A/B (cover(A_max)
             = 5/9 exact, alpha(A_max(12)) = 23, alpha(A_max(14)) >= 31);
             Run 183 (minDNF(7) = 3 CERT), Rung5+Rung6 (minDNF(8) = 6 CERT),
             Run 816 (minDNF(10) = 13 CERT), Run 838 (the floors >= 28/33/25
             at 12/14/16); the growth-law pass (the banked curve).
ANALOGUE:    the supply-vs-demand curve tradition — the antichecker lineage's
             supply side (the packing IS the certificate's supply) against
             the connectivity demand (the CEIL(n/2)-gate argument's forms);
             the contrastive cap is the toy's own singleton bottleneck — the
             same |I| count that made the one-hot form dark in Attempt 2,
             now measured EXHAUSTIVELY as the ceiling's cause.
LIMIT:       toy scale (n <= 17; every carrier is the decode algebra's own
             string through the banked f); the demand pairing at the corpus
             windows pairs the corpus's DNF-term budgets with the declared
             stack's CIRCUIT demand forms AS POSED (the form mismatch named,
             not adopted — R.0.2; the wall's core cells at the toy regime
             s = 8 are mismatch-free); s_top at 12/14/16-corpus are the
             corpus's own FLOORS (top rungs), so those deficits are
             >=-statements; the fresh exact stage is capped at n >= 12 (the
             exhaustive |I| census is NOT capped — every no-crossing proof
             rests on it alone); the sharp s+2 arithmetic stays a DATUM (the
             declared 2s+1 stands as the test's basis, the restart rule);
             the searches are exact and completed or exhaustively bounded.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- `min_hit` (the banked instrument, verbatim) = **9** at the walls carrier;
  `brute_best = None`, `brute_cubes = 39,203` — byte-identical to the
  Attempt 3 / Q34 receipts.
- The walls hypergraph re-derived from the carrier's OWN strings:
  **31,927 realized / 11 minimal / tau 9 / nu 9 (s1 = 6, H = 3)** — Q34's
  receipts verbatim; the landed gamma's 9 masks all minimal (6 singletons +
  3 of the 5 two-sets — the max-packing is not unique, its size is).
- The pad lift at 17: **63,024 realized / 11 minimal / tau 9 / nu 9** — the
  N17 probe's receipts verbatim.
- The census: **1,348 pairs** (widths 8 and 10; 105 + 468 decodable-SAT
  strings); the design receipt's `min_ties` reproduce **9/9**; all **18 Q47
  arrangements re-profiled fresh** — every banked field reproduced (nu, tau,
  s1, H, min_hit, minimal count, D-family size, contrastive positions).
- The 80-cell alpha table: **80/80 cells carry alpha in {s, s+1}** (the
  banked law, reproduced from `a2_gap_out.json` verbatim).

## §1 THE INSTRUMENT'S DEFINITIONS (declared before the measurement)

**The demand curves (as posed, frozen in Phase 0).** At a cell (n, s):
declared demand = **2s+1** (wit <= 2*size, Run 875b's keying); sharp demand =
**s+2** (wit <= size+1, Q34's banked datum — a NAMED datum, not a re-keying;
the declared demand stands as the test's basis). The deficit per cell:
d_decl = 2s+1 − m, d_sharp = s+2 − m, BOTH columns at every cell (both
keyings measured from the same keying-invariant hypergraphs, Run 877's
finding).

**The supply object.** Per carrier z (any accepted string: f_n(z) = 1) at
width n: the hypergraph {v ^ z : f_n(v) = 0, v != z} re-derived from the
carrier's OWN strings through the banked `ftab_for(n)`; the minimal masks
under inclusion; **tau exact** (the ascending subset scan); **nu exact, doubly
computed** (the subset DP over all 2^n states restricted to the minimal
masks + the independent pruned DFS); the structural certificate
**nu = s1 + H** asserted per carrier (Q47's exchange argument).

**THE CONTRASTIVE BOUND (new this pass — the ceiling made exhaustive).**
Every realized singleton is a contrastive position (the one-bit flip is a
reject), and every MINIMAL multi-mask avoids ALL contrastive positions (a
minimal mask containing a contrastive position p would shrink to the
realized singleton {p}). Hence for EVERY carrier

> **m(z) <= |I(z)| + floor((n − |I(z)|) / 2)**

with m(z) >= |I(z)| always (the singletons are disjoint and realized). Both
lemmas are ASSERTED per measured carrier (0 violations in ~89 profiles), and
the |I| census is EXHAUSTIVE per width (O(n·2^n) through the banked ftab —
1.4 s for all widths 6..17), so **k(n) = max_z m(z) <= maxUB(n) := max_z
(|I| + floor((n−|I|)/2)) is bounded EXHAUSTIVELY**, and the exact stage
(UB-descending order, with a sound early stop: once a measured carrier's UB
is <= the best packing so far, every remaining carrier can at best tie)
**closed k(n) EXACTLY at all 12 widths** — 7 by attainment of the exhaustive
ceiling, 5 by the bound closing above the measured best.

**The two readings of the crossing question.** (i) THE REGIME READING (the
curve question proper): at each window's banked killing reach s_top(n) —
the corpus's own construction ceiling at that window (the minDNF curve's
top rungs) — does the carrier supply meet 2s_top+1 / s_top+2? (ii) THE CELL
READING: over all measured (carrier, s) cells, is any deficit <= 0? The
cell reading contains a trivial LOW-S BAND (at s = 1 the demand is 3, inside
almost any carrier's supply) — reported separately; the verdict is taken at
the regime reading, with the band named.

## §2 LANE 1 — THE CARRIER CENSUS AND k(n) (the master table)

Every accepted string of every width 6..17 through the banked f (the
census carriers at 8/10 ARE the corpus's own tree encodings — the 1348-pair
census's strings):

| n | accepted carriers | maxI | n−maxI | maxUB (exhaustive ceiling) | **k(n) (EXACT)** | the k-carrier (s1, H, tau) | ceiling tight? |
|---|---|---|---|---|---|---|---|
| 6 | 24 | 3 | 3 | 4 | **3** | `100000` (3, 0, 3) | loose |
| 7 | 50 | 5 | 2 | 6 | **5** | `1010010` (5, 0, 5) | loose |
| 8 | 105 | 6 | 2 | 7 | **7** | `10101000` (6, 1, 7) | tight |
| 9 | 224 | 7 | 2 | 8 | **8** | `111100000` (7, 1, 8) | tight |
| 10 | 468 | 7 | 3 | 8 | **7** | `1011001100` (6, 1, 7) | loose |
| 11 | 962 | 8 | 3 | 9 | **9** | `10110100000` (8, 1, 9) | tight |
| 12 | 1,957 | 9 | 3 | 10 | **10** | `101010101000` (8, 2, 10) | tight |
| 13 | 3,988 | 10 | 3 | 11 | **11** | `1010111100000` (9, 2, 11) | tight |
| 14 | 8,124 | 10 | 4 | 12 | **12** | `11111110000000` (10, 2, 12) | tight |
| 15 | 16,554 | 11 | 4 | 13 | **12** | `110100111010010` (11, 1, 12) | loose |
| 16 | 33,609 | 13 | 3 | 14 | **14** | `1101001111100010` (13, 1, 14) | tight |
| 17 | 68,048 | 13 | 4 | 15 | **14** | `10111101010100000` (13, 1, 14) | loose |

- **THE SUPPLY CURVE IS LINEAR AND NOT A PLATEAU**: the ceiling fit
  maxUB(n) = 0.927·n − 0.91 (slope 0.927 over the 12 exhaustive points); the
  measured k(n) slope 0.944. The curve is NOT monotone: it DIPS at n = 10
  (k = 7 < k(9) = 8 — the |I|-cap stays 7 but no n=10 carrier harvests the
  extra two-set) and PLATEAUS at (16,14),(17,14) — the lift-plateau
  replicated at the fresh carriers: two of the four m=14 carriers at 17 are
  the ±pads of the 16-bit ceiling carrier `1101001111100010` (both pads keep
  f = 1 — the parse is trailing-bit-blind after a complete parse); the other
  two are 17-bit-NATIVE strings whose 16-bit prefixes are NOT accepted
  (f_16 = 0) — the pad COMPLETES their suspended parse (the
  boundary-spanning-symbol mechanism, the N17 probe's flip mechanism run in
  reverse). Notably those rejected prefixes carry |I| = 15 and 14 — ABOVE
  any accepted 16-bit string's cap of 13: the contrastive cap is a property
  of ACCEPTED strings per width, and the near-miss strings above it sit one
  unfinished symbol away from carrierhood.
- **THE WALLS CARRIER IS NOT ITS WINDOW'S CEILING.** k(16) = 14 and k(17) =
  14; the walls carrier supplies 9 at both. **The walls carrier sits 5 BELOW
  its own window's ceiling at both widths** — the plateau (16,9),(17,9) is
  the CLASS's number (Q47: spread 0 across all three tied arrangements),
  not the window's. The banked co-design space (the merge-class
  arrangements) supplies at most 10 at n = 15 (TS1's pick) and 13 at n = 16
  (TS2/TS3) — the RAW carrier census supplies 12 and 14: the co-design
  lever's space is narrower than the window's carrier census.
- The contrastive cap is LIFT-INVARIANT: maxI(16) = maxI(17) = 13 — the pad
  positions are non-contrastive (the N17 probe's mechanism, now exhaustive:
  the |I| histograms are banked per width in `q35_curve_out.json`).

## §3 THE NAMED CELLS (the (window, carrier) table at the decisive cells)

**The walls chain (the stack's own regime, s = 8, both keyings):**

| cell | carrier | m | d_decl (17−m) | d_sharp (10−m) | note |
|---|---|---|---|---|---|
| (16, walls class, C3b pick) | `1011100111010011` | 9 | **8** | **1** | the banked walls number; class-wide (Q47), lift-confirmed |
| (16, walls class, tied) | `1011111100010011` | 9 | 8 | 1 | 15 minimal masks, different shape, same ceiling |
| (16, walls class, tied) | `1110010111010011` | 9 | 8 | 1 | 12 minimal masks, same ceiling |
| (16, TS2 pick) | `1101110001010011` | 13 | 4 | −3 | the class-relative sharp crossing (banked Q47) |
| (16, TS3 pick) | `1101011100010011` | 13 | 4 | −3 | same |
| (15, TS1 pick) | `110111000100110` | 10 | 7 | **0** | the EXACT sharp meet (banked Q47) |
| (15/16, lean classes) | 6 carriers, min-hit 8 | 8 | 9 | 2 | the NO side FALSE (R-E1's negative half) |
| **(16, window ceiling, fresh)** | `1101001111100010` | **14** | **3** | −4 | s1 = 13, H = 1, tau = 14; the window's own max |
| (17, pad lift) | `10111001110100110` | 9 | 8 | 1 | the banked lift; skeleton-invariant |
| **(17, window ceiling, fresh)** | `10111101010100000` | **14** | **3** | −4 | s1 = 13, H = 1, tau = 14 |

**The crossing cells (the regime reading):**

| cell | carrier | m | demand (decl/sharp) | deficit (decl/sharp) | structure |
|---|---|---|---|---|---|
| **(n*=7, s=2) — the EXACT declared meet** | `1010010` | **5** | 5 / 4 | **0 / −1** | \|I\| = 5 = maxI(7), H = 0, tau = 5; 5 singleton minimal masks; the decomposition 0 = 0 + 0 |
| (7, 2) — the twin | `1010011` | 5 | 5 / 4 | 0 / −1 | the only other \|I\|=5 carrier at 7; identical structure |
| (8, 5) — the EXACT sharp meet | `10101000` | **7** | 11 / 7 | 4 / **0** | a census phi (the merge-class tree encoding); \|I\| = 6, H = 1 (the one two-set inside the 2 non-contrastive positions), tau = 7 |
| (15, 8) sharp | `110100111010010` | 12 | 17 / 10 | 5 / −2 | fresh; away from the walls class |
| (16, 8) sharp | `1101001111100010` | 14 | 17 / 10 | 3 / −4 | fresh; the window ceiling |
| (17, 8) sharp | `10111101010100000` | 14 | 17 / 10 | 3 / −4 | fresh; the window ceiling |

## §4 THE CROSSING VERDICT (the regime reading, both keyings)

| n | s_top(n) (banked reach) | demand decl/sharp | k(n) | d_decl | d_sharp | d_decl PROVEN min (at maxUB) | d_sharp PROVEN min | floor + shortfall (decl, at k) | verdict |
|---|---|---|---|---|---|---|---|---|---|
| 7 | 2 (minDNF 3 CERT) | 5 / 4 | 5 | **0** | −1 | −1 | −2 | 0 + 0 | **CROSS — the exact meet, BOTH keyings** |
| 8 | 5 (minDNF 6 CERT) | 11 / 7 | 7 | 4 | **0** | 4 | 0 | 3 + 1 | BLOCKED declared (PROVEN); **CROSS sharp (exact)** |
| 10 | 12 (minDNF 13 CERT) | 25 / 14 | 7 | 18 | 7 | 17 | 6 | 15 + 3 | BLOCKED both (PROVEN) |
| 12 | >= 27 (top rung, LB) | >= 55 / >= 29 | 10 | >= 45 | >= 19 | >= 45 | >= 19 | 43 + 2 | BLOCKED both (PROVEN) |
| 14 | >= 32 (top rung) | >= 65 / >= 34 | 12 | >= 53 | >= 22 | >= 53 | >= 22 | 51 + 2 | BLOCKED both (PROVEN) |
| 15 | 8 (the toy regime) | 17 / 10 | 12 | 5 | −2 | 4 | −3 | 2 + 3 | BLOCKED declared (PROVEN); CROSS sharp |
| 16 | 8 (the toy regime) | 17 / 10 | 14 | 3 | −4 | 3 | −4 | 1 + 2 | BLOCKED declared (PROVEN); CROSS sharp |
| 16 | >= 24 (the corpus regime) | >= 49 / >= 26 | 14 | >= 35 | >= 12 | >= 35 | >= 12 | — | BLOCKED both (PROVEN) |
| 17 | 8 (the toy regime) | 17 / 10 | 14 | 3 | −4 | **2** | −5 | 0 + 3 | BLOCKED declared (PROVEN, min 2); CROSS sharp |

(n = 6/9/11/13 carry no banked killing reach — the demand side is UNBANKED
there (named gap; the corpus's first banked window is 7); their supply rows
feed the curve only.)

**THE WALL'S OWN CURVE (the proven-minimum declared deficit, over ALL
carriers exhaustively):** 0 at n = 7, then **4 (n=8), 17 (n=10), 45 (n=12),
53 (n=14)** across the corpus's killing windows, and **4 / 3 / 2** at the
toy's own regime (n = 15/16/17). The wall is not a plateau — it is a PROVEN
GAP that GROWS with n; at the toy regime it shrank from the walls carrier's
8 to a proven floor of 2, and it never closes.

**The cell-level census (the low-s band separated).** 116 declared-keyed
crossing cells and 236 sharp-keyed ones over all measured (carrier, s)
cells — BUT the distribution is s <= 6 everywhere (declared: 32 at s=1, 34
at s=2, 25 at s=3, 14 at s=4, 7 at s=5, 4 at s=6; the s >= 3 declared cells
sit at (8,3) — the census carrier's m=7 — and at the toy-regime widths'
richest carriers: ten n=10 carriers with m >= 7 at s=3, the n=14 ceiling
carrier (m=12) at s=3..5, and the n=16 carriers with m >= 13 at s=3..6),
and NO crossing cell exists at any window's killing reach except n* = 7
(declared) and the sharp cells named above. **The low-s band is the demand
curve inside the supply at tiny budgets — expected, not the wall's test;
the regime table is the test.**

## §5 LANE 2 — THE CORPUS'S OWN CONSTRUCTION CELLS (the banked 80-cell alpha
table, consumed verbatim)

The corpus's own supply-side numbers at its own cells — alpha(n, s), the
exact integral packing of each rung's co-coverability hypergraph (A2's
80/80 exact-certified table):

- **alpha in {s, s+1} at 80/80** (67 integral cells at alpha = s+1, 13 stall
  cells at alpha = s) — the banked law, reproduced.
- **The deficit-declared 2s+1 − alpha is POSITIVE AT EVERY ONE OF THE 80
  CELLS** (min 1, at the s = 1 cells; it grows to 32 at n14-s32): the
  corpus's own constructions supply s or s+1 and NEVER meet the doubled
  demand.
- **THE SHARP-1 SIGNATURE: the deficit-sharp s+2 − alpha is EXACTLY 1 at all
  67 integral cells and 2 at the 13 stall cells — NEVER <= 0.** The corpus's
  constructions sit at or below their LITERAL-measure demand (s+1) at every
  cell — the same seat the walls carrier occupies at the toy (m = 9 = s+1,
  Q34's "tight both directions").
- Per window: n=8 (5 cells), n=10 (2 point cells), n=12 (17), n=14 (32),
  n=16 (24). The supply curve IN s has slope 1 (alpha = s or s+1); the
  demand curve IN s has slope 2 (2s+1): **DIVERGENT IN s at every cell.**

## §6 LANE 3 — THE A_MAX LANE (the banked F-free receipts)

The maximal F-free samples (Campaign A/B's banked receipts; the supply is
the packing, the reach is cover − 1):

| width | supply (banked) | F-free reach | d_decl at the reach | d_sharp at the reach |
|---|---|---|---|---|
| 8 | cover = 5 EXACT (alpha <= 5; nu* = 5.0 integral) | s <= 4 | >= 4 | **>= 1** |
| 10 | cover = 9 EXACT (the 9-point non-co-coverable packing) | s <= 8 | 8 | **1** |
| 12 | alpha = 23 EXACT (cover >= 23) | s <= 22 | 22 | **1** |
| 14 | alpha >= 31 (the greedy MIS; exact priced) | s <= 30 | >= 30 | **1** |
| 16 | UNBANKED (the probe priced) — named gap | — | — | — |

**The sharp deficit is EXACTLY 1 at every banked A_max width where the
supply number is exact (10, 12, 14), and >= 1 at width 8 (the supply there
is cover-bound)** — the same signature as the walls carrier and every
integral alpha cell. The corpus's strongest extractions supply exactly
their literal demand and one unit short of the sharp gate demand, at every
width measured.

## §7 THE FIT AND THE NAMED OBJECT

**The fit.** Supply: k(n) EXACT at 12 widths, ceiling maxUB(n) = 0.927·n −
0.91 — LINEAR in n, capped by the contrastive structure. Demand: 2s_top(n)+1
at the corpus's killing reaches 2, 5, 12, 27, 32, 24 — the reach itself
grows ~2× per window (the banked growth law's own finding: the curve climbs
exponentially-structured), so the demand curve outruns the linear supply
from n = 8 on and the gap WIDENS superlinearly. The curves cross at exactly
one regime cell (n* = 7) and diverge everywhere else. Lane 2's version of
the same wall: supply slope 1 in s, demand slope 2 in s — divergent at all
80 cells.

**THE NAMED OBJECT: THE CONTRASTIVE CAP.** maxI(n) — the maximum number of
contrastive positions over ALL accepted strings, EXHAUSTIVE per width —
satisfies **maxI(n) <= n − 2 at every measured width** (n − maxI = 3, 2, 2,
2, 3, 3, 3, 3, 4, 4, 3, 4 at n = 6..17; 134,113 accepted carriers scanned).
No carrier of any kind is all-contrastive, so no carrier's hypergraph can
supply more than maxI + floor((n−maxI)/2) structures: the ceiling's cause is
the singleton bottleneck (the same |I| count that made the one-hot form dark
in Attempt 2), plus the harvest term — which is LOOSE at 5 of the 12 widths
(the conflict geometry caps the disjoint two-set harvest below the position
bound; the (s1, H) certificate localizes it per carrier, Q47's mechanism).
WHY no carrier is all-contrastive is measured here, not proven — the
mechanism (some single-bit flip survives at every width, in the decode
algebra's parse geometry) is the named open sub-question.

**The frozen refuter's formula, honored:** the plateau segments of k(n)
locate the construction's ceiling exactly: at the measured plateau
(16,14),(17,14), s(n) = (k_max − 1)/2 = **6 declared** (and 12 sharp) —
against the demanded s = 8: the declared gap is 2 budget units at the best
carrier of the best width, and the ceiling's cause is the named cap
(maxI(16) = maxI(17) = 13, lift-invariant). At the walls class's own
plateau (16,9),(17,9), s = 4 — the walls carrier's ceiling gap is 4 budget
units, the class's own number.

## §8 THE VERDICT

**(b) + (c) — a measured split, each clause banked; the wall survives as a
proven residual.**

1. **(b) FIRES — the curves cross at a measured n\*.** The regime-level
   declared crossing is EXACTLY ONE cell: **n\* = 7** — the corpus's own
   first killing window, reach s = 2, demand 2·2+1 = 5, supply k(7) = 5
   EXACTLY (carriers `1010010`/`1010011`; |I| = 5 = the contrastive cap at
   7; H = 0; the deficit decomposition 0 = 0 floor + 0 shortfall — the only
   measured regime cell where it vanishes). Under the sharp datum the
   crossings extend: the EXACT meet (8, 5): 7 = 7 at the census carrier
   `10101000`, and the toy regime's carrier-rich cells (15/16/17, m = 12/14/
   14 away from the walls class).
2. **(c) FIRES — the plateau is carrier-relative.** The walls plateau
   (16,9),(17,9) holds at the walls class (class-wide per Q47, across the
   pad lift) — but the windows' own maxima are k(16) = 14 and k(17) = 14
   (fresh carriers, exhaustively closed): **the walls carrier sits 5 below
   its own window's ceiling at both widths.** The supply is a
   carrier-relative quantity with a measured growth law (k(n) ~ 0.9n, the
   ceiling capped by the contrastive cap), not a window constant.
3. **AND the wall SURVIVES — as a proven residual, at two levels.** (i) At
   the DECLARED keying (the stack's basis) the meet is PROVEN IMPOSSIBLE at
   every carrier of any kind for every window n >= 8: the exhaustive
   contrastive bound puts k(n) <= maxUB(n) < 2s_top+1 everywhere — the
   deficit's proven minimum GROWS (4, 17, 45, 53 across the corpus windows;
   4/3/2 at the toy regime; 35 at n16's corpus regime). (ii) At the walls
   class itself the deficit (8 declared / 1 sharp) is untouched by any of
   this — Q47's class-wide finding, now sitting inside a window whose
   ceiling is 5 higher: the class's carrier, not the window, is where the
   stack's certified instance lives.
4. **The corpus's own construction cells never meet either demand** (Lanes
   2-3): the sharp deficit is EXACTLY 1 at every maximal-supply construction
   cell measured corpus-wide (67 alpha cells + every banked A_max width) —
   the constructions supply exactly their literal demand s+1 and never more.
   The carrier CENSUS contains richer cells (up to the contrastive cap),
   but even those cannot host the declared demand at n >= 8.

**One sentence:** *the supply curve is linear (~0.9n, capped by the
exhaustively-measured contrastive cap maxI(n) <= n−2), the demand curve at
the corpus's killing reaches grows ~2× per window, the curves cross exactly
once (n\* = 7, the exact meet, both keyings), the walls plateau is the
class's number sitting 5 below its window's ceiling, and the declared wall —
now a NUMBER at every window — is a proven, growing gap, not a plateau.*

---

## The refuters (pre-registered / honored)

1. **The frozen refuter (as posed — HONORED, and it fired usefully).** "A
   plateau in k(n) locates the construction's ceiling exactly — s(n) =
   (k_max − 1)/2 — and the ceiling's cause becomes the named object."
   Honored: k(n) measured EXACT at 12 widths; the plateau segments located
   ((16,14),(17,14); the walls class's (16,9),(17,9)); the ceilings computed
   (s* = 6 at the window plateau; s* = 4 at the walls class); and the
   ceiling's cause NAMED from exhaustive data (THE CONTRASTIVE CAP,
   §7). The test's question — does the plateau persist across the other
   windows/carriers, or does m grow with n elsewhere — is answered: it does
   NOT persist as a window property (the supply grows ~0.9n and is
   carrier-relative), and the walls class's own plateau persists as a CLASS
   property inside a richer window.
2. **The bound refuter (pre-registered — QUIET).** The contrastive bound
   m(z) <= |I(z)| + floor((n−|I(z)|)/2) and its lemma (no minimal multi-mask
   contains a contrastive position) were ASSERTED per measured carrier: 0
   violations across all ~89 profiles (the 20 anchors + 69 fresh). A
   violation would have invalidated the ceiling arithmetic — none fired.
3. **The attainability refuter (pre-registered — QUIET, with one named
   looseness).** k(n) is EXACT at 12/12 widths: 7 closed by a carrier
   ATTAINING the exhaustive ceiling, 5 closed by the bound (the ceiling
   maxUB is loose there — the harvest term not attainable: n = 6, 7, 10,
   15, 17; the k numbers are unaffected, the looseness is banked as the
   conflict geometry's cap).
4. **The form refuter (pre-registered — NAMED, as provided).** The corpus
   windows' budgets are DNF-term budgets; the 2s+1 / s+2 demand forms are
   the declared stack's CIRCUIT forms; the pairing ran AS POSED (the
   prompt's curve) and the mismatch is named here, not silently adopted
   (R.0.2's declared-measure norm). The wall's core cells — the toy regime
   s = 8 at n = 15/16/17 and the walls class — are CIRCUIT-budget cells and
   carry no mismatch; the corpus-window rows are the prompt's pairing, banked
   as >=-statements where the reach itself is a floor.
5. **The sampling refuter (pre-registered — QUIET).** The fresh exact stage
   is capped at n >= 12, but every no-crossing proof rests ONLY on the
   exhaustive |I| census (uncapped, O(n·2^n) through the banked ftab), and
   the early stop closed k(n) exactly at all 12 widths. No verdict rests on
   an unclosed sample.
6. **The transcription refuter (carried norm).** The banked q34/q35 masks
   are bit-indexed; this instrument works in string positions (Q47's
   convention). The conversion (bit b <-> string position n−1−b) is
   verified at the anchors: the walls carrier's 11 minimal masks, the
   landed gamma's 9 masks, and the lift's 11 minimal masks all match after
   conversion; q47's own convention matched byte-for-byte (18/18 fields).
   No banked receipt depended on a convention slip.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. This pass
does not construct any real-scale packed cover, does not discharge
REMAINING_TARGET_WORK §5.1's obstacle, and does not re-key the frozen stack
— the declared 2s+1 demand ran AS DECLARED and stands as the test's basis;
the sharp s+2 arithmetic is banked as a datum (it closes the gap at named
carrier cells and at n* = 7-8, and never at the walls class). The certifier-
side instrument is the cube class; the general circuit class is carried by
the landed size-free theorems (wit >= tau; wit <= size+1), not by
enumeration. The demand pairing at the corpus windows is the prompt's form
pairing (DNF-term budgets under circuit demand forms) — the corpus-window
rows are curve data as posed, with the mismatch named; the wall's core
cells are mismatch-free. The reason no carrier is all-contrastive is
MEASURED, not proven — the mechanism is the named open sub-question. The
A_max(16) supply number is unbanked (the corpus's own probe priced) — the
named gap. The n = 6/9/11/13 windows carry no banked killing reach — their
rows feed the supply curve only. Prior cases: the open supply leaf Run 873b
+ Attempt 3 + Q34 (Run 877) + the N17 probe (Run 879b) + Q47 (Run 879c) +
Q36a (Run 879a); the corpus curve lanes A2 (the 80-cell table) and Campaign
A/B (the A_max receipts) and the growth-law pass (the banked minDNF curve).
This file adds the supply curve's fit, the crossing verdict, and the
ceiling's cause. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main
session stamps). Circle.

Run artifacts: `scripts/q35_curve.py` (the instrument: the banked chain
imported verbatim + the census/bound/fit layer),
`q35_curve_out.json` (the census per width, the profiles, the curve rows,
the crossing census, the lanes), `q35_curve_registration.json` (Phase 0,
frozen first), `Temp\opencode\q35_curve_py.log` (the full log), this file.
NO LEAN BUILD.
