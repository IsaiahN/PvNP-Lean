# Q-DOWNCROSS (#2 of the four) — THE DOWN-CROSSING'S SIZE LAW: the
# certificate compression measured across the SCALED cells (Run 912's five +
# Run 917's six killed candidates + the two merged lift cells), landing
# BEFORE Q69 builds — the compression law is the verifier design's ground

Written 2026-12-08. Subagent pass, Python only, over the staged instances'
banked data + the banked instruments verbatim (`k_check` transcribed
VERBATIM from `scripts/q_cocert.py`; `fast_profile`'s minimal scan +
`mult_pack` transcribed VERBATIM from `scripts/q71_scaled.py`; the banked
`f` through `wf_v3_attempt.ftab_for` is the ONLY predicate oracle; the
f-evaluations are COUNTED per cell). NO LEAN BUILD (the crash guard: the
strict lean queue holds — the split -> Q71's certifications -> the
isomorphism landing). NO P=NP OR P!=NP CLAIM — the size law is about the
TOYS' certificates; the filters remain filters. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

Bank list: `scripts/q_downcross.py` -> `q_downcross_out.json`, log
`Temp\opencode\downcross_20261208_162758.log` (compute **152 s** — one
ftab at a time per the memory discipline, n = 16..24 through the banked
ftab, ~2^24 values scanned at the widest), and this file. Consumed
VERBATIM: `scripts/q_cocert_out.json` (the K-pair instrument + the walls
receipt + the 12 toys window carriers), `q71_scaled_out.json` (Run 912's
five killed candidates + the two merged w-diverse lift cells, their tau
witnesses and nu banked), `q71b_ladder_out.json` (Run 917's six killed
candidates, tau witnesses banked via the nine-way-anchored tau_split).

---

## The header

```
DECIDES:      THE CERTIFICATE COMPRESSION'S GROWTH LAW IS BANKED, and the
              answer to the posed question is: the K-pair's size is LINEAR
              in n and in k (~7 bits/width) — which is EXPONENTIALLY
              SUB-LINEAR in the verification cost it replaces — and the
              compression ratio GROWS as ~2^(0.89n).  (1) THE K-PAIR
              CONSTRUCTED PER SCALED CARRIER AND CHECKED FOR REAL: 13
              scaled cells (Run 912's five killed candidates + Run 917's
              six + the two merged lift cells), tau = nu at 13/13 (Run
              896's law carried — the K-pair is PRESENT at every scaled
              cell); the K-check RUN with real f-evaluations through the
              banked ftab at EVERY cell, ALL PASSED, and the measured cost
              == m + 2^(n−m) − 1 at 13/13 (the law is EXACT, the sub-cube
              form HOLDS at scale — at n = 21, k = 19: 22 calls = 19
              P-side + 3 T-side, the posed arithmetic confirmed).  The
              walls anchor re-checked byte-equal (136 f-calls, 77 bits,
              x1,252).  (2) THE SIZE LAW: cert_bits = 7.05·n − 18.9
              (R² = 0.9900) over the FULL span n = 6..24 (25 carriers);
              bits = 7.91·m − 10.9 (R² = 0.9926) in the supply number
              itself; bits-per-replaced-call falls 4.5e-4 (walls) ->
              4.3e-6 (n = 24) — ~100x across the scaled span; the
              compression's own law log2(compression) = 0.891·n − 1.40
              (R² = 0.9982): x1,252 (walls) -> x12,483 (n = 17 ceiling)
              -> x98,379 (n = 20) -> x1,243,788 (n = 24 ceiling carrier)
              — the ratio grows ~x1.86/width, NEVER shrinking.  (3) THE
              DOWN-CROSSING'S IDENTITY: the compressed certificate IS the
              pairing — the packing P plus a same-size transversal T,
              equal sizes pinning m from both sides (m >= |P| by
              realization+disjointness, m <= tau <= |T| by the
              distinct-position lemma) — and the SAME FORM holds at every
              scale: at the walls, 77 bits (~10 bytes); at the scaled
              cells, 125–153 bits (16–20 bytes), check 22–48 f-calls —
              A HUMAN HOLDS THE SAME OBJECT at every measured scale (at
              n = 24: the carrier + 21 atoms + one 24-bit transversal
              mask 0xFFFF79, ~20 bytes, checked in 28 predicate calls).
              (4) THE CHECK-COST LAW'S SHAPE: cost = m + 2^g − 1 with
              g = n − m = (n − s1) − H — the harvest shortfall against
              the singleton complement, Run 896's named parameter; the
              2^g term's share of the check is 14–65% at the scaled
              cells (g = 2..5) vs 93% at the walls (g = 7); it is
              CHEAPEST at full attainment (g = 0: cost = m, not yet
              measured — the closest is g = 2 at n = 21) and DOUBLES per
              width of shortfall; at the maxima the toy's own growth law
              k ~ 0.94n (Q35, extended 6..24) is WHY g stays 2–5 and the
              term never bites.  (5) THE Q69 FEED: the tau-side compact
              verifier inherits (i) THE CHECK FORM — pin-by-pairing, the
              S-side universe replaced by a certificate + a sub-cube
              check, exactly the shape of the packing side's own
              down-crossing and of Run 917's anchored tau_split = s1 +
              tau_comp (the tau verifier's universe shrinks from 2^n to
              2^c <= 16, c in {2,3,4} at 19/19 widths — Run 909's
              measured tau-lane bite at (17, 8) is the 2^n-universe
              decide, which a certificate-carrying design never builds);
              (ii) THE SIZE BUDGET — ~7 bits/width, <= 20 bytes at
              n = 24, the same envelope the Q54 staged instances already
              carry at text scale; (iii) THE HUMAN-HOLDABLE CLAIM — the
              published article's checkability claims are backed at
              scale: the verifier holds ~7n bits and its check's
              exponential term is the GAP g, not n.
HOURS:        one session, Python only (~152 s compute — the ftab builds
              dominate; the checks themselves run in < 0.001 s each; no
              builds, the crash guard honored).
PRIOR CASE:   Run 896/Q-COCERT (the K-pair object + the implemented check
              + the walls receipt this pass extends and re-anchors);
              Run 912/Q71 (the scaled carriers' data, the staged
              instances, the declared equivalents); Run 917/Q71B (the
              ladder's carriers, tau_split anchored nine ways); Run
              909 (the kernel-cost law: the tau lane capped at (17, 8)
              measured — the bite this pass's feed answers); Run 883/Q35
              (the growth law k ~ 0.9n — the reason the gap stays small
              at the maxima); Run 887/Q39 (the certificate-readable law,
              the honest note Run 896 reversed).
ANALOGUE:     the compression laws of verification itself — a
              certificate's size is the price of the RECEIVER's
              attention, and the measured law says the price stays
              linear while the thing certified grows exponentially; the
              K-pair is the record's own nu = tau pairing (observed at
              Q47, made into an object at Run 896) now MEASURED AS A
              SCALING LAW — the down-crossing used all week and never
              named, named here and given its curve.
LIMIT:        toy scale (n <= 24; every cell the decode algebra's own
              strings through the banked f); the certificate must be
              FOUND once — the exact stage's 170,275..34.8M-call model is
              AMORTIZED, not eliminated, and the window-level |I| census
              (O(n·2^n)) is untouched by any per-carrier certificate;
              the 2^g term doubles per width of harvest shortfall — at
              the walls-class carriers (g = 7) it is already 93% of the
              check, and a carrier class whose gap grew LINEARLY in n
              would push the check exponential (the growth law k ~ 0.94n
              is what prevents this at the maxima — it is a measured
              regularity, not a theorem); the lift cells' packing was
              computed FRESH (their own minimal lists are not in the
              banked JSON) through the banked instrument with the banked
              nu/s1/H asserted — the assert held; the n = 22 first-
              measured attainer certifies k = 18 per the declared
              manifest rule (Run 912's), the nu = 19 receipts banked; NO
              P=NP OR P!=NP CLAIM anywhere — the size law prices the
              TOYS' certificates, the filters remain filters.
```

---

# PART I — THE K-PAIR PER SCALED CELL (constructed and CHECKED FOR REAL)

The object per Run 896: P = the max packing (the s1 realized singletons +
the harvest family, pairwise disjoint, |P| = m = nu); T = the banked tau
witness (|T| = tau = nu at every scaled cell — Run 896's law carried). The
check is `k_check` VERBATIM from `q_cocert.py`, run with real f-evaluations
through the banked ftab: (i) every atom realized — m f-evals; (ii) pairwise
disjoint — arithmetic; (iii) |P| = |T| — arithmetic; (iv) T a transversal —
every nonempty mask in the sub-cube AVOIDING T checked not-realized,
2^(n−|T|) − 1 f-evals. The sub-cube form HOLDS at scale — measured, not
assumed.

| cell | n | m (s1+H) | tau | gap g | check (f-calls, MEASURED) | P-side | T-side | cert bits | stage model | compression |
|---|---|---|---|---|---|---|---|---|---|---|
| the walls carrier (Run 896, re-checked byte-equal) | 16 | 9 (6+3) | 9 | 7 | **136** | 9 | 127 | 77 (~10 B) | 170,275 | x1,252 |
| 912-1 `11010011101011100010` (n = 20, THE FIRST SCALED CARRIER) | 20 | 17 (15+2) | 17 | 3 | **24** | 17 | 7 | 125 (16 B) | 2,361,102 | x98,379 |
| 912-2 `110111111001001100010` (n = 21, the ceiling TIGHT) | 21 | 19 (18+1) | 19 | 2 | **22** | 19 | 3 | 137 (18 B) | 4,596,234 | x208,920 |
| 912-3 `1011110111111000110000` (n = 22) | 22 | 18 (18+0) | 18 | 4 | **33** | 18 | 15 | 134 (17 B) | 8,988,978 | x272,393 |
| 912-4 `1101011101101111100010` (n = 22) | 22 | 19 (18+1) | 19 | 3 | **26** | 19 | 7 | 139 (18 B) | 8,988,978 | x345,730 |
| 912-5 `1101111110010011000100` (n = 22) | 22 | 19 (18+1) | 19 | 3 | **26** | 19 | 7 | 139 (18 B) | 8,988,978 | x345,730 |
| 917-1 `10111011101110011100010` (n = 23) | 23 | 20 (20+0) | 20 | 3 | **27** | 20 | 7 | 146 (19 B) | 17,658,186 | x654,007 |
| 917-2 `10111011101110011101000` (n = 23) | 23 | 19 (19+0) | 19 | 4 | **34** | 19 | 15 | 141 (18 B) | 17,658,186 | x519,358 |
| 917-3 `10111011101111110000010` (n = 23) | 23 | 19 (19+0) | 19 | 4 | **34** | 19 | 15 | 141 (18 B) | 17,658,186 | x519,358 |
| 917-4 `101110111011100111000100` (n = 24, the 23-ceiling's lift) | 24 | 20 (20+0) | 20 | 4 | **35** | 20 | 15 | 148 (19 B) | 34,826,058 | x995,030 |
| 917-5 `101110111011100111000101` (n = 24) | 24 | 20 (20+0) | 20 | 4 | **35** | 20 | 15 | 148 (19 B) | 34,826,058 | x995,030 |
| 917-6 `110101110111100111000010` (n = 24 CEILING) | 24 | 21 (20+1) | 21 | 3 | **28** | 21 | 7 | 153 (20 B) | 34,826,058 | x1,243,788 |
| 912-lift1 (the n = 20 candidate's zero-pad at 21) | 21 | 17 (15+2) | 17 | 4 | **32** | 17 | 15 | 127 (16 B) | 4,596,234 | x143,632 |
| 912-lift2 (the n = 20 candidate's zero-pad at 22) | 22 | 17 (13+4) | 17 | 5 | **48** | 17 | 31 | 129 (17 B) | 8,988,978 | x187,270 |

- **Every check PASSED** (real f-evals through the banked ftab; any failed
  assert would have fired — none did: the banked tau witnesses are genuine
  transversals at every scaled cell).
- **The measured cost == m + 2^(n−m) − 1 at 13/13** — the Run 896 recipe's
  law is EXACT at scale, asserted per cell.
- **The posed arithmetic CONFIRMED**: at n = 21, k = 19 the check is
  19 + 4 − 1 = 22 calls (T-side 2^2 − 1 = 3) — the sub-cube form held.
- **The lift cells' packing computed FRESH** through the banked instrument
  (their own minimal-mask lists are not in the banked JSON): s1 + H = nu
  matched the banked values EXACTLY at both (15+2 = 17 at 21; 13+4 = 17 at
  22) — the assert held, and the checks then passed with real f-evals.
- **The stage model** per the banked Run 896 formula: 2·2^n (the 2^n
  realized-mask scan + the 2^n-state packing DP) + the banked tau subset
  scan (263,950 / 401,930 / 600,370 / 880,970 / 1,271,626 cubes at
  20/21/22/23/24 — carrier-independent). The walls number 170,275
  reproduced byte-equal.

# PART II — THE SIZE LAW (the answer to the posed question)

Over the FULL span n = 6..24 (25 carriers: the 12 toys window carriers +
the 13 scaled cells):

1. **The certificate's size is LINEAR in n**: cert_bits = **7.05·n − 18.9**
   (R² = 0.9900; the encoding is the banked Run 896 formula: two n-bit
   masks + the atom partition, |P| entries of ceil(log2 n) bits each —
   2n + |P|·ceil(log2 n)). From 77 bits at the walls to 153 bits at
   n = 24: the certificate grew **2x** while the width grew 1.5x and the
   stage it replaces grew **204x**.
2. **The certificate's size is LINEAR in the supply number itself**:
   cert_bits = **7.91·m − 10.9** (R² = 0.9926) — ~8 bits per unit of
   supply certified, constant across the whole span.
3. **SUB-LINEARITY, stated honestly and in the right variable**: the
   K-pair's size is LINEAR in (n, k) — but it is EXPONENTIALLY SUB-LINEAR
   in the verification cost it replaces: bits-per-replaced-call falls
   **4.5e-4 (walls) -> 4.3e-6 (n = 24)**, ~100x across the scaled span.
   The compressed certificate is ~6 nats of data proving a claim whose
   direct verification costs 2^n-scale predicate calls.
4. **The compression ratio GROWS** — its own law: log2(compression) =
   **0.891·n − 1.40** (R² = 0.9982), i.e. the ratio multiplies ~x1.86 per
   width: x1,252 (walls) -> x12,483 (n = 17 window ceiling) -> x98,379
   (n = 20) -> x208,920 (n = 21) -> x345,730 (n = 22 attainers) ->
   x654,007 (n = 23) -> **x1,243,788 (n = 24 ceiling carrier)**. The
   posed trend question ("x12,483 at the walls carrier -> what at
   n = 24?") — ANSWERED: x1.24 MILLION at the n = 24 ceiling carrier,
   two-and-a-half orders of magnitude ABOVE the n = 17 number, monotone
   with n, no bend through the measured span.
5. **Within each width the ordering is by the GAP, not the width**: the
   H = 0 rich carriers (g = 3..4) and the tight ceiling carriers (g = 2
   at 21) compress most; the lift cells (g = 4..5, lower s1) compress
   least at their widths — the check-cost parameter (Part IV) is the
   within-width ordering principle, the width is the across-width one.

# PART III — THE DOWN-CROSSING'S IDENTITY (what the human holds)

**The compressed certificate IS the pairing.** At the walls carrier the
~77-bit object contains: the carrier `1011100111010011`, the packing
P = the 6 singletons {0},{1},{5},{6},{10},{13} + the 3 two-sets
[3,4],[8,9],[11,12], and the transversal T = {0,1,3,5,6,8,10,11,13} —
encoded as two n-bit masks + the atom split = **77 bits ≈ 10 bytes**. It
CERTIFIES the supply number m = 9 from BOTH sides at once: m >= |P| = 9
(a realized, pairwise-disjoint family — each atom checked by ONE f-eval)
and m <= tau <= |T| = 9 (a transversal meets each member of a disjoint
family in a DISTINCT position — pure arithmetic), so m = 9 EXACTLY. What
a human holds is: *the packing and its transversal, the same size — the
pairing pins the number*.

**At the scaled cells the SAME FORM holds, and a human still holds it:**

- n = 21 (912-2): P = the 18 singles {3..20} + [0,1]; T = the 21-bit mask
  0x1FFFF9 (the 18 singles + position 0) — **137 bits ≈ 18 bytes**,
  checked in **22 f-calls**.
- n = 24 ceiling (917-6): P = the 20 singles {3..6, 8..23} + [0,1];
  T = the 24-bit mask 0xFFFF79 — **153 bits ≈ 20 bytes**, checked in
  **28 f-calls**.
- The object never left the human's hand: at every measured scale it is
  **<= 20 bytes** (the carrier line + the atom list + one hex mask), and
  its check is **22–48 predicate calls** — a human with the oracle f can
  verify the supply number at n = 24 in fewer calls than at the walls
  carrier needed at n = 16 (136). **The check got CHEAPER as the object
  got BIGGER** — the down-crossing's signature: the certificate's size
  pays the finder's cost; the check's cost is the gap g, and the gap
  shrank.

# PART IV — THE CHECK-COST LAW'S SHAPE (where the 2^(n−m) term bites)

The cost is **m + 2^g − 1 f-calls, g = n − m = (n − s1) − H** — Run 896's
named parameter: the harvest's shortfall against covering the singleton
complement. Measured shape across the banked span:

- **The T-side share of the check**: 93% at the walls (g = 7: 127 of 136
  calls); **14–65% at the scaled cells** (g = 2..5); 14% at the tightest
  (n = 21, g = 2), 65% at the loosest scaled cell (lift2, g = 5: 31 of
  48 calls).
- **Cheapest at full attainment**: g = 0 gives cost = m + 2^0 − 1 = m —
  the T-side vanishes (compT empty, nothing to check). NOT YET MEASURED
  at any cell: the closest is g = 2 (n = 21, the only full-maxUB-
  attainment width — maxUB headroom 0 there is a DIFFERENT headroom from
  the gap; at n = 21 k = 19 = maxUB yet g = 2 remains). The posed
  "if the headroom shrinks to 0 ... the check cost is m: CHEAPEST" holds
  for the GAP g = n − m; the attainment headroom (maxUB − k) is the
  harvest-looseness quantity and does not enter the check cost.
- **It bites where the harvest falls short**: the walls class (s1 = 6 at
  n = 16, H = 3 -> g = 7) and its kin; at scale the drift direction is
  visible in the lift cells (low-contrastive carriers: s1 = 13 at
  n = 22 -> n − s1 = 9, H = 4 -> g = 5 — the largest scaled gap).
- **Why it never bites at the maxima**: the toy's own growth law
  k ~ 0.94n (Q35, extended to 19 widths through n = 24) keeps
  g = n − k at 2–5 at the ceiling carriers — the cells the supply curve
  cares about are exactly the cells where the check is near-poly (Run
  896's reading, now carried through n = 24). This is a measured
  regularity, not a theorem: a carrier class whose gap grew linearly in
  n would push the check exponential, and the honest ledger names that
  as the boundary.

# PART V — THE Q69 FEED (what the tau-side's compact verifier inherits)

The tau-side compact-verifier question is the same problem the
compression law describes for the packing side — the other form. The
measured law hands Q69's design three inheritances:

1. **THE CHECK FORM — pin-by-pairing, not scan.** The packing side's
   down-crossing replaced a 2^n-scale scan with a certificate + a
   sub-cube check (the T-side touches only the 2^(n−m) subset avoiding
   T, not the 2^n cube). The tau side's own anchored equivalent is
   ALREADY this shape: tau_split = s1 + tau_comp (Run 917, anchored nine
   ways) — the hitting-set universe shrinks from 2^n to the comp
   sub-cube, |comp| = c(n) ∈ {2,3,4} at **19/19 measured widths**, so
   tau_comp scans <= 16 subsets. Run 909's measured tau-lane bite at
   (17, 8) is the 2^n-UNIVERSE decide (131,072 subsets, the cumulative
   allocation over the 2^n S-side); a certificate-carrying tau verifier
   NEVER BUILDS THAT UNIVERSE — the same move that keeps the packing
   lane's kernel decide count at 2k² + kn + 2k with no 2^n S-side
   (Run 917's §6: the packing lane's cap is unreachable) is available to
   the tau lane as a SPLIT, and the compression law says the split's
   certificate side is CHEAP (~7 bits/width).
2. **THE SIZE BUDGET — ~7 bits per width of n, <= 20 bytes at n = 24.**
   The K-pair's measured envelope (125–153 bits at the scaled cells) is
   the budget a tau-side certificate of the same family must meet: the
   witness as one n-bit mask + the s1/H split is well inside it. The
   staged Q54 instances (N20..N24) already carry exactly this data at
   text scale (the carrier bits, the k masks, the tight witnesses) —
   the verifier's inline certificate fits the same envelope the
   emitter already emits.
3. **THE HUMAN-HOLDABLE CLAIM — checkability at scale is a MEASURED
   property, not an aspiration.** At every scaled cell the human holds
   <= 20 bytes and the check is 22–48 predicate calls — the published
   article's checkability claims are backed at n = 24 with a SMALLER
   check than the walls carrier's. The design inheritance: the
   verifier's exponential term is the GAP g (the harvest shortfall),
   not n — so the verifier's compactness tracks the same structural
   parameter Run 896 named, and Q69's compact-verifier question for the
   tau side should be posed AGAINST g = (n − s1) − H, with the
   tau_split split as the certificate form and the {2,3,4} comp band as
   the reason the split stays inside the kernel's reach.

# PART VI — THE VERDICT

**The certificate compression's growth law is banked: the K-pair's size
is LINEAR in (n, k) at ~7 bits/width (77 bits at the walls -> 153 bits
at n = 24) — exponentially sub-linear in the 2^n-scale verification cost
it replaces — and the compression ratio GROWS as ~2^(0.89n): x1,252 at
the walls -> x1,243,788 at the n = 24 ceiling carrier. The down-crossing
is the pairing itself: the packing plus its same-size transversal, the
equal sizes pinning m from both sides, the same <= 20-byte object in a
human's hand at every measured scale, checked in 22–48 predicate calls
— fewer at n = 24 than the walls carrier needed at n = 16.** The
sub-linear claim that reaches furthest: A SUPER-POLYNOMIAL-SIZED
CLAIM'S certificate (in the toy's own terms — the supply number read
out of a 2^n-scale object) stays HUMAN-HOLDABLE across the measured
ladder, and the scaling law behind the checkability claims is now a
MEASURED CURVE, not a held number.

---

## The refuters (carried + this pass's own)

1. **The implementation refuter (Run 896's R1, carried — HONORED).** The
   K-check is `k_check` transcribed VERBATIM from `q_cocert.py` and RUN
   with real f-evaluations through the banked ftab at EVERY scaled cell
   (13/13 passed; the walls anchor re-checked byte-equal at 136). A
   claimed-without-running check would have been the refuter firing.
2. **The law refuter (new, this pass).** The claim "measured cost ==
   m + 2^(n−m) − 1" is ASSERTED per cell in the instrument — a
   transcription slip or a convention error (the position-mask ->
   flip-integer conversion, q47 lines 200-201 verbatim) would have
   failed the assert at 13 cells; it never fired.
3. **The lift refuter (new, this pass).** The lift cells' own
   minimal-mask lists are NOT in the banked JSON; their packing was
   computed FRESH through the banked instrument (Run 912's
   declared-equivalent scan + DP, transcribed verbatim) with the BANKED
   nu/s1/H asserted — the assert held at both (15+2 = 17; 13+4 = 17);
   the tau witnesses used are the BANKED ones. Stated, not papered over.
4. **The size-encoding refuter (small, named).** cert_bits uses the
   BANKED Run 896 encoding formula (2n + |P|·ceil(log2 n)) so the walls
   number 77 is comparable across instruments; alternative encodings
   shift the constant, not the linearity — the law's shape (linear in
   n, linear in m) is encoding-robust to within the formula family.
5. **The demand-side refuter (carried, enforced).** No P=NP or P!=NP
   claim anywhere; the size law prices the TOYS' certificates; the
   filters remain filters; s = 8 is a constant.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. Toy scale:
measured n <= 24; the curve beyond 24 is priced by the fits (the
compression's ~x1.86/width law), not closed. The certificate must be
FOUND once — the exact stage's 170,275..34,826,058-call model is
amortized, not eliminated; the window-level |I| census (O(n·2^n)) is
untouched by any per-carrier certificate (Run 896's residual, carried).
The check's 2^g term doubles per width of harvest shortfall — at the
walls class it is already 93% of the check, and the k ~ 0.94n growth law
that keeps g at 2–5 at the maxima is a measured regularity, not a
theorem. The n = 22 first-measured attainer's receipts (912-3, k = 18)
follow the declared manifest rule; the nu = 19 receipts are banked and
checked here too (912-4/912-5). The Lean certification of the scaled
instances is STAGED, not green (Runs 912/917's guard) — this pass adds
Python-checked K-pairs, not kernel checks. Prior cases: Run 896, Run 912,
Run 917, Run 909, Run 883, Run 887. This file adds: the K-pair
constructed AND checked for real at 13 scaled cells (the check law
m + 2^(n−m) − 1 EXACT at 13/13, the sub-cube form measured at scale),
the size law (7.05·n − 18.9 bits, R² = 0.990; 7.91·m − 10.9 bits,
R² = 0.993; bits-per-replaced-call 4.5e-4 -> 4.3e-6), the compression's
own law (log2 x = 0.891·n − 1.40, R² = 0.998; x1,252 -> x1,243,788), the
down-crossing's identity stated at every scale, the check-cost law's
shape with the T-side shares measured, and THE Q69 FEED (the check form,
the size budget, the human-holdable claim — each inherited from a
measured number). TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main
session stamps). Circle.

---

## THE SUMMARY (the deliverables)

- **THE K-PAIR PER SCALED CELL, MEASURED**: 13 cells, tau = nu at 13/13,
  all checks passed with real f-evals; checks 22–48 f-calls
  (== m + 2^(n−m) − 1 EXACTLY at 13/13); cert 125–153 bits (16–20 B);
  compression x98,379 .. x1,243,788; the walls anchor byte-equal
  (136 calls, 77 bits, x1,252).
- **THE SIZE LAW**: cert_bits = 7.05·n − 18.9 (R² = 0.9900) over
  n = 6..24 — LINEAR in n and in m (7.91·m − 10.9, R² = 0.9926);
  EXPONENTIALLY sub-linear in the replaced cost (bits-per-replaced-call
  4.5e-4 -> 4.3e-6). The compression ratio GROWS: log2 x = 0.891·n − 1.40
  (R² = 0.9982), ~x1.86/width, x1.24M at n = 24 — the posed "what at
  n = 24?" answered at 1,243,788.
- **THE DOWN-CROSSING'S IDENTITY**: the pairing (P, T) — the packing plus
  its same-size transversal pinning m from both sides; <= 20 bytes held
  at every scale, check 22–48 calls (cheaper at n = 24 than the walls at
  n = 16).
- **THE CHECK-COST LAW'S SHAPE**: cost = m + 2^g − 1, g = (n − s1) − H
  (the harvest shortfall); T-side share 14–65% at scale vs 93% at the
  walls; cheapest at g = 0 (cost = m, unmeasured — closest g = 2 at
  n = 21); it bites where the harvest falls short; the k ~ 0.94n growth
  law is why it never bites at the maxima.
- **THE Q69 FEED**: the tau-side compact verifier inherits (i) the
  pin-by-pairing check form (the universe 2^n -> 2^c <= 16, the
  tau_split shape — Run 909's measured (17, 8) bite is the universe
  decide a certificate-carrying design never builds); (ii) the ~7
  bits/width, <= 20-byte size budget; (iii) the human-holdable claim
  MEASURED at scale — the verifier's exponential term is the gap g, not
  n.

Run artifacts: `scripts/q_downcross.py` (the instrument: the banked
checker + the fresh lift profiles + the fits),
`q_downcross_out.json` (all 14 cell records: sizes, check costs,
cert_bits, compression, the held renderings, the fits),
`Temp\opencode\downcross_20261208_162758.log` (the full log, 152 s).
NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the filters remain filters; the
circle turns.
