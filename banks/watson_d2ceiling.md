# RUN 932 #1 — THE DEPTH-2-AT-CEILING EXISTENCE: THE GAP-CLOSER

Written 2026-12-08. Subagent pass, Python only, over the banked data with
the banked instruments verbatim. NO LEAN BUILD (the crash guard). NO P=NP
OR P!=NP CLAIM — the check is about the TOYS' geometry (the decode
algebra's own strings through the banked f); the filters remain filters.
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps). Circle.

Bank list: `scripts/d2ceiling_measure.py` + `scripts/d2ceiling_verify2.py`
+ `scripts/d2ceiling_measure_helpers.py` -> the logs
`Temp\opencode\d2ceiling_measure_py.log` (Test A/B/C, ~186 s) and
`Temp\opencode\d2ceiling_verify2_py.log` (the second-route verification,
~23 s). Consumed VERBATIM: `q67_band_out_full_census_5to19.json` (the
census: 7,297 band cells + the joint tables + the verdicts),
`q67_depth2_receipts.json` (the 174 deep cells' independent
re-verification, failures 0), `q71_scaled_out.json` + `q71b_ladder_out.json`
(the banked k ladder at 20-24, the 19 scaled attainers),
`q64_autopsy_out.json` (the seam-class census: the complete tau > nu lists
at 16/17/18, `partial: False` at all three), the banked instrument
`scripts/wf_v3_attempt.py` (`ftab_for`, imported, never reimplemented),
and the banked routines copied verbatim with provenance comments:
`dfs_max_packing` (q35_curve lines 205-220), `tau_multi_exact2`
(q67_band_census), `minimal_family_bigint`/`sos_for` (the census core),
`mult_pack`/`tau_exact` (q71_scaled lines 278-332), the census-core
routines as transcribed in `scripts/q67_depth2_receipts.py`.

THE QUESTION (Run 932's schedule, the concrete tier-anchored form): DOES
ANY CARRIER IN THE BANKED WORLD HAVE BOTH CEILING-TIGHT PACKING
(nu >= k(n)) AND DEEP SURPLUS (tau - nu >= 2)?

---

## THE FIVE-LINE HEADER

```
DECIDES:      NO — THE COMPOSITION DOES NOT EXIST IN THE BANKED WORLD, AND
              THE WALL GAINS ITS CLAUSE.  THE FREE CHECK: 0 of the census's
              7,297 band cells (widths 6..19, the FULL-EXACT census) satisfy
              BOTH conditions; 0 of the 19 scaled attainers (20..24,
              measured fresh through the banked machinery, slims asserted
              byte-equal to the banked slims) satisfy both; the CEILING
              TIER ITSELF (nu = k(n)) carries surplus 0 at EVERY census
              width 6..19 (tau = nu = k EXACTLY at every one of the 1-16
              ceiling attainers per width) and depth 0 at every scaled
              attainer (tau = nu = 17..21 via the banked tau_split,
              re-confirmed here by the exact memoized recursion AND the
              banked ascending scan).  THE DEEP SIDE: 174 deep cells
              (depth 2: 20 at 17, 44 at 18, 110 at 19 — the receipts' own
              counts) live at nu 7..12 vs k = 14/15/16 — the gap k(n) - nu
              is 7, 6, 4 at the three widths; the deepest deep cell
              (n = 19 `1111010101110001000`, nu 12, tau 14) sits 4 packing
              units BELOW the ceiling.  THE LIFT CHANNEL CANNOT CLOSE THE
              GAP — stated exactly: the banked k ladder is NONDECREASING
              for n >= 11 (9,10,11,12,12,14,14,15,16,17,19,19,20,21 at
              n = 11..24), pads preserve DEPTH exactly but NEVER RAISED nu
              in any of the 16 measured pad lifts (14 exact preserves,
              2 one-unit DROPS — this pass's fresh lifts of the deepest
              deep cell: nu 12 -> 11 -> 11 while k climbs 16 -> 17 -> 19,
              the gap 4 -> 6 -> 8, ~+0.94/width by the 17-point fit
              k ~ 0.9363n - 1.4608); no lift of any banked deep cell is
              ceiling-tight at any width.  THE SEAM CHANNEL IS MID-TIER:
              all 146 seam-class tau > nu carriers (18/16/112 at 16/17/18,
              complete lists, partial: False) carry depth EXACTLY 1, and
              their nu tops out at 12/13/14 = k(n)-1 — the recipe buys
              depth by staying one unit below the ceiling, never depth 2,
              never nu >= k.  THE WIDTH-INVARIANCE VERDICT: YES — the
              depth-vs-nu profile is the SAME at every banked width: depth
              0 at the ceiling, depth exactly 1 at nu = k-1 (measured at
              15/17/18), depth 2 confined to nu <= k(n)-4.  THE TRADE-OFF
              CLAUSE (the wall's new clause, banked below with the
              bridge-set spec's first row): the two supplies TRADE OFF
              STRUCTURALLY in the banked world — a carrier reaches the
              ceiling only König-satisfied, and carries depth only mid-
              tier; the census's own joint verdict (COMPOSITION, at the
              k-1 tier with depth 1) is SHARPENED, not contradicted: the
              tier-anchored question (nu >= k AND depth >= 2) answers
              ABSENT.  One REFUTER FIRING banked: the pad rule's
              nu-preservation is NOT universal (the first measured lift
              that changes nu — Q64 §4's scope corrected: pads preserve
              DEPTH, not nu).  NO P=NP OR P!=NP CLAIM anywhere.
HOURS:        ~2 agent-hours (the context read + the census/receipt/attainer
              consumption + ~3.5 min compute across the two instruments +
              the bank; no builds).
PRIOR CASE:   Run 932 (this schedule: the tier-anchored form + the pre-named
              branches); Run 930 (the (P, C) certificate, the depth law,
              the composition channels, the pad rule as then measured, the
              seam class at 146 carriers); Run 924 (the full census
              5..19 + the 174 deep cells' independent re-verification);
              Run 917/912 (the ceiling attainers at 20..24, the lift
              lineages); Run 916 (the joint-distribution amendment — the
              census's COMPOSITION verdict this pass sharpens); Run 907/904
              (the seam class, the cap); Run 899 (k(18)/k(19) EXACT, the
              sound early stop); Run 898/896 (the 3 named cells, the
              K-pair equivalence).
ANALOGUE:     the duality gap's LOCALITY in matching theory — the Gallai-
              Edmonds/Factor-critical structure: a graph's deficiency
              (the unmatched-vertex surplus) lives on its factor-critical
              pieces in the middle of the vertex set, never on the
              perfect-matching tier; the toys' version: the odd cycle's
              unpaid cover unit (the (P, C) witness) can be carried only
              by carriers whose packing has room to spare — at the
              ceiling-tight tier the pairing consumes the whole contrast
              (tau = nu exactly), and the census now shows this TIER
              LOCALITY at every measured width, both supply channels
              confined to their own tier.
LIMIT:        toy scale (n <= 24); the 6..19 side is the FULL-EXACT census
              (every accepted carrier measured, no sampling), the 20..24
              side is ATTAINER-LEVEL (the banked k closures + the 19
              attainers' fresh profiles — the full per-carrier tau/nu
              joint census there is pass-infeasible, ~14 h/2.1 d/9.5 d per
              the banked pricing, and NOT run); the pad rule is MEASURED
              (16 lifts, zero-pads at this pass, +2 widths at Q64), not
              proven — its non-universality is now a measured fact, and
              its never-raises clause is measured, not proven; the seam
              census is 16..18 only (the banked residual lists); the
              absence verdict is a CENSUS verdict over the banked world +
              two channel arithmetic pieces — it is NOT a theorem over all
              conceivable transforms (that completion is Q72's design
              space, and the design spec below is its first row); NO
              P=NP OR P!=NP CLAIM anywhere; the filters remain filters.
```

---

## §1 THE FREE CHECK (Test A) — the verdict: ABSENT

Over `q67_band_out_full_census_5to19.json` (every accepted carrier at every
width 6..19 measured through the banked ftab; the banked verdicts: band
GROWING, joint COMPOSITION, depth hist {1: 7123, 2: 174}):

| n | k(n) | band cells | deep (depth 2) | deep nu range | k - max deep nu | ceiling-tight band cells | BOTH |
|---|------|-----------|----------------|----------------|------------------|--------------------------|------|
| 13 | 11 | 2 | 0 | — | — | 0 | 0 |
| 14 | 12 | 18 | 0 | — | — | 0 | 0 |
| 15 | 12 | 76 | 0 | — | — | 0 | 0 |
| 16 | 14 | 279 | 0 | — | — | 0 | 0 |
| 17 | 14 | 688 | 20 | 7 only | 7 | 0 | **0** |
| 18 | 15 | 1,814 | 44 | 7, 9 | 6 | 0 | **0** |
| 19 | 16 | 4,420 | 110 | 7..12 | 4 | 0 | **0** |

(7,297 band cells total; 2+18+76+279 = 375 at 13..16, all depth exactly 1;
174 deep cells = the receipts' own per-width counts 20/44/110.)  **0 cells
satisfy BOTH.**  The stronger form, read off the census's joint tiers: at
EVERY width 6..19 the ceiling tier nu = k(n) exists (1..16 carriers) and
carries surplus 0 — tau = nu = k(n) EXACTLY at every ceiling attainer; the
near-ceiling tier nu = k-1 carries the band's best-placed cells and their
depth is EXACTLY 1 (one at n = 15, one at n = 17, two at n = 18; e.g. the
census's "composing" carrier `110100111100101000` at n = 18: nu 14 = k-1,
tau 15, depth 1).  There is no tier between: the census's depth histogram
is {1: 7123, 2: 174}, and every one of the 174 sits at nu <= k(n) - 4.

**The scaled widths (Test B)**: the banked k ladder continues 17, 19, 19,
20, 21 at 20..24 (q71_scaled/q71b, k_exact, closed by the sound early
stop).  All 19 banked attainers were re-measured fresh here through the
banked machinery (the minimal family from the banked ftab; nu by the
banked pruned DFS; tau by the exact memoized recursion AND the banked
ascending scan — every slim field asserted byte-equal to the banked
`slim`): **all 19 are depth 0** (tau = nu = 17..21), and 10 of them are
ceiling-tight (nu = k exactly: one each at 20 and 21, four at 22, three at
23, one at 24).  The ceiling tier at the scaled widths is König-satisfied
to the unit, exactly as at 6..19.  Honest scope: the full per-carrier
joint census at 20..24 is not banked (pass-infeasible; the closures are
the banked verdicts there), so the scaled-side check covers the ceiling
tier (the attainers) and not the band's interior — the census side (5..19)
is the one with the complete joint table.

**VERDICT (Test A+B): ABSENT — no banked carrier has ceiling-tight packing
AND deep surplus.  Sharper: no banked carrier has ANY surplus at the
ceiling (the ceiling tier is tau = nu exactly, at every width where it is
measured).**

## §2 THE LIFT TEST (Test C) — the arithmetic, stated exactly, plus a
### refuter firing

The composition channel 1 (the pads) decides the question only if some
lift of a deep cell reaches a width where nu >= k(n').  The arithmetic:

- **The banked k ladder is NONDECREASING for n >= 11**: 9, 10, 11, 12, 12,
  14, 14, 15, 16, 17, 19, 19, 20, 21 at n = 11..24 (the census width_rows
  + the q71/q71b k_exact values; the only inversions on the ladder are at
  9->10 and the 12-tie at 14/15, all below 11).  So for any lift to
  n' >= n >= 11, k(n') >= k(n).
- **A deep cell fails at its own width**: max deep nu = 12 < k(19) = 16
  (gap 4); at 17 and 18 the gaps are 7 and 6.
- **The measured lift behavior** (16 banked lifts total: Q64 §4's nine
  +0/+1/00 lifts, the walls pad, Q71's three merged-cell zero-pad lifts,
  and this pass's three fresh zero-pad lifts of deep cells): nu was
  preserved EXACTLY in 14 and DROPPED by one in 2 — **the two drops are
  this pass's fresh lifts of the deepest deep cell**, verified by three
  exact routes each (nu: the banked pruned DFS == the banked mult_pack
  subset DP; tau: the exact memoized recursion == the banked ascending
  subset scan; the base cell's nu 12/tau 14 reproduces the census and the
  receipts):

| carrier | n | nu (s1 + H) | tau | depth | k(n) | gap k - nu |
|---|---|---|---|---|---|---|
| `1111010101110001000` | 19 | 12 (7 + 5) | 14 | 2 | 16 | 4 |
| `11110101011100010000` | 20 | 11 (6 + 5) | 13 | 2 | 17 | **6** |
| `111101010111000100000` | 21 | 11 (4 + 7) | 13 | 2 | 19 | **8** |

  (The control lift — a depth-1 band cell `10101010100100000` at 17 to 19
  — preserved nu exactly, 8 -> 8, reproducing Q64's pad behavior on that
  carrier class.)

- **THE REFUTER FIRING (declared, banked)**: Q64 §4's pad rule ("pads
  preserve tau AND nu exactly") is NOT universal.  At the census's deepest
  deep cell the zero-pad lift LOWERS nu by one unit (12 -> 11) while
  preserving depth exactly (2 -> 2 -> 2) — the pad reshuffles the split
  (s1 7 + H 5 -> 6 + 5 -> 4 + 7) and nets one packing unit DOWN.  The
  rule's corrected scope: **pads preserve DEPTH; they hold or LOWER
  capacity — they never raised nu in any of the 16 measured lifts.**

- **The exact statement of the channel's impossibility (as measured +
  arithmetic, the absence germ's first half)**: a lift of a banked deep
  cell to n' is ceiling-tight only if k(n') <= nu_lift.  On the banked
  ladder k(n') >= k(n) for n' >= n >= 11, and no measured lift ever raised
  nu, so the gap k(n') - nu is NONDECREASING under lifts — measured 4 ->
  6 -> 8 at the deepest deep cell — and by the banked 17-point fit
  k ~ 0.9363n - 1.4608 it GROWS ~0.94 per width.  The lift channel cannot
  close the gap.  (The never-raises clause is measured on 16 lifts, not
  proven — the honest fence; a proven pad-monotonicity lemma would close
  the channel entirely and is named for Q72's toolkit.)

## §3 THE SEAM-CHANNEL TEST — the recipe is mid-tier

The composition channel 2 (the seam class, Run 907/904's exact-fit
residual, Q64 §5's census): the complete tau > nu lists at 16/17/18
(`q64_autopsy_out.json`, `partial: False` at all three widths; 18/16/112
carriers = the banked 146):

| n | k(n) | seam tau > nu | their nu range | k - max nu | depth histogram |
|---|------|---------------|----------------|------------|-----------------|
| 16 | 14 | 18 | 8..12 | 2 | {1: 18} |
| 17 | 14 | 16 | 9..13 | 1 | {1: 16} |
| 18 | 15 | 112 | 8..14 | 1 | {1: 112} |

**All 146 seam-class carriers carry depth EXACTLY 1** — the recipe
instantiates at mid-tier and at best one unit below the ceiling; the seam
channel produces neither depth 2 nor nu >= k(n) at any measured width.
(Disjointness confirmed: the census's 174 deep cells at 17/18 are not seam
members — the seam lists hold zero depth-2 carriers.)

## §4 THE WIDTH-INVARIANCE VERDICT — YES

The depth-vs-nu profile is the same SHAPE at every banked width where it
is measured:

- **depth 0 at the ceiling**: nu = k(n) => tau = nu, at all 14 census
  widths 6..19 (every ceiling tier) and at all 10 ceiling-tight scaled
  attainers.
- **depth exactly 1 at nu = k-1**: measured at 15, 17, 18 (the
  near-ceiling tiers' surplus cells); the seam class's best carriers live
  here.
- **depth 2 confined to nu <= k(n) - 4**: the 174 deep cells' nu
  histograms (17: {7: 20}; 18: {7: 40, 9: 4}; 19: {7: 82, 8: 8, 9: 12,
  10: 5, 11: 2, 12: 1}) against k = 14/15/16.

The empirical ground of the trade-off is banked ACROSS EVERY BANKED
WIDTH — no width breaks the pattern, and the pattern's three bands are
mutually exclusive at every one of them.

## §5 THE BRANCH DOCUMENT (the absence branch, per the pre-named
### consequences): THE TRADE-OFF CLAUSE + THE BRIDGE-SET SPEC'S FIRST ROW

**THE TRADE-OFF CLAUSE (the wall's new clause):**

> In the banked world, the packing supply and the deep-surplus supply
> trade off structurally: a carrier reaches the packing ceiling k(n) only
> König-satisfied (tau = nu exactly, at every measured width and every
> ceiling attainer), and a carrier carries deep surplus (tau - nu >= 2)
> only mid-tier (nu <= k(n) - 4, at every width where deep cells exist);
> the depth-1 band fills the single intervening tier (nu = k-1 carries
> depth exactly 1, never 2).  No composition channel banked — pads or
> seam — moves a carrier across: pads hold depth while the ceiling climbs
> away (the gap grows ~0.94/width), and the seam buys its depth by
> staying one unit below the ceiling.

Scope: a census verdict over the banked world (the full-exact census at
6..19, the ceiling tier + attainers at 20..24) plus the pad channel's
arithmetic — NOT a theorem over all transforms; its completion is the
design space below.

**THE BRIDGE-SET SPEC'S FIRST ROW (the mints' design spec, sharpened per
the schedule — the absence proof and the design spec are the same
document):**

> **Row 1 — A TRANSFORM THAT DECOUPLES CAPACITY FROM BRIDGING.**  The
> object to design is a composition move that RAISES a carrier's packing
> capacity (nu) toward the ceiling WITHOUT paying the realized-2-mask odd
> cycle's second cover unit — producing at width n a carrier with
> nu >= k(n) whose hypergraph still carries the (P, C) shape (an odd
> cycle C with r = c packing atoms on it, the unpaid unit intact).  The
> test instance: the deepest deep cell's family
> (`1111010101110001000`, n = 19, nu 12, tau 14, depth 2, gap 4) — the
> transform must add ~4 packing units to this carrier (or its width-mates)
> at fixed depth; the falsifier of the whole clause: ANY single carrier
> with nu >= k(n) and tau - nu >= 2.  Neither banked channel does this:
> pads hold depth and lose or hold capacity while the ceiling climbs; the
> seam's yield lives at nu <= k-1 and depth exactly 1.

**The successors, named (the absent branch's pre-named consequences, now
armed)**: the double-objects growth law at the ceiling tier remains the
SATISFIED side's object (k(n)'s ladder banked exact through 24; the
attainers' certification staged at Q71/Q71b); the DEEP side's law is the
width-invariance banked here (§4), and its certification target is the
clause's completion (a transform-level proof, Q72's row 1).

## §6 WHAT IT HANDS THE WRAP AND Q72

- **To the wrap**: the wall's residue row gains the clause verbatim (§5).
  The joint-distribution verdict is sharpened with the tier anchor: the
  census's COMPOSITION (Run 916's output 3) was a k-1-tier, depth-1
  object (`110100111100101000`, nu 14 = k(18)-1); at the CEILING tier
  with DEPTH >= 2 the answer is ABSENT — the two supplies trade off
  structurally, and the wall's "the supply side must CHOOSE" reading is
  now measured per tier at every banked width.
- **To Q72 (the mint's design pass)**: the bridge-set spec's first row
  (§5) with its test instance and falsifier; the toolkit datum that the
  pad rule is depth-preserving but not nu-preserving (the composition
  chapter's rule scope corrected); the named open instrument (a proven
  pad-capacity-monotonicity lemma — one line of arithmetic if true, and
  it would close the pad channel entirely); and the width-invariant
  profile as the design's calibration surface.
- **To the transfer operator (Run 911's lane)**: the tier locality is a
  prediction the operator can price — at the ceiling the composition
  moves pay the cycle; at mid-tier they leave it unpaid; the 146 seam
  carriers + the 174 deep cells are the labeled corpus, now tier-tagged.

---

## The refuters (frozen / honored / fired)

1. **THE FROZEN REFUTER (honored).**  Every depth/nu/tau value quoted is
   either (i) a banked census/receipt value
   (`q67_band_out_full_census_5to19.json`, verified at 174/174 deep cells
   by the receipts' independent routes with failures 0), or (ii) re-derived
   here through the banked machinery — the 19 scaled attainers through the
   banked ftab (slims asserted byte-equal), the deepest deep cell and its
   lifts through THREE exact routes each (the banked pruned DFS == the
   banked mult_pack subset DP for nu; the exact memoized recursion == the
   banked ascending subset scan for tau), the ceiling tiers read off the
   census's own joint tables.  No depth-or-nu value in this file is a
   sketch.
2. **The ceiling-tight definition (honored).**  nu >= k(n) uses the BANKED
   k ladder only: the census's width_rows k column (6..19, = max nu per
   width, the packing supply curve) + the q71_scaled/q71b k_exact values
   (17/19/19/20/21 at 20..24, the sound-early-stop closures).
3. **THE REFUTER FIRING (declared, banked — §2).**  The pad rule's
   nu-preservation is NOT universal: the first measured pad lift that
   changes nu (12 -> 11, depth preserved 2 -> 2).  Q64 §4's measured rule
   is scope-corrected in this file; the composition chapter's rule row
   should read "pads preserve depth; capacity held or lowered (16
   measured lifts, never raised)".
4. **The transcription discipline (carried — one incident DISCLOSED).**
   All banked routines are verbatim copies with provenance comments; the
   two declared non-edits: the census core is used exactly as
   `q67_depth2_receipts.py` transcribes it, and `mult_pack`/`tau_exact` as
   `q71_scaled.py` defines them.  INCIDENT: a first draft of the
   second-route check imported `scripts/q71_scaled.py` directly; the
   module has no `__main__` guard, so the import RE-EXECUTED its main
   pass, re-writing `q71_scaled_out.json`, `q71_scaled_registration.json`,
   and the log `Temp\opencode\q71_scaled_20261208_191512.log` (kept per
   the no-erase discipline).  The recomputation is deterministic and
   reproduced every banked number identically (k_exact 17/19/19,
   n_attainers 8, the census rows, the killing receipts); only `elapsed_s`
   moved (138.3 s).  The final instruments use verbatim COPIES, not the
   import, and no banked receipt was altered in substance.
5. **The demand-side refuter (carried, enforced).**  No P=NP or P!=NP
   claim anywhere; every object here is a census, an arithmetic piece, a
   clause, or a spec row about the decode algebra's own strings at
   n <= 24 through the banked f; the filters remain filters.

## The honest boundary

No Lean build (the crash guard; Python only, end to end).  Toy scale:
the full joint census is banked at 6..19 (every accepted carrier); at
20..24 the check covers the ceiling tier (the k-closures + the 19
attainers) — the band's interior at those widths is not censused (the
banked pricing ~14 h/2.1 d/9.5 d/… per width; not run, not claimed).  The
pad channel's impossibility is arithmetic ON the measured lift behavior
(16 lifts) + the banked ladder's monotonic segment (n >= 11) — the
never-raises clause is measured, not proven, and a pad-1 lift of a deep
cell is untested this pass (the fresh lifts are zero-pads).  The seam
channel's mid-tier confinement is measured at 16..18 (the banked
residual lists' span).  The trade-off clause is a banked-world verdict,
not a transform-space theorem — its completion is exactly the design
spec's row 1, and that is Q72's lane.  Named open objects carried: (i)
the pad-capacity-monotonicity lemma; (ii) the full joint census at
20..24; (iii) the seam census at 19..24; (iv) the transform itself.
Prior cases: Runs 932, 930, 924, 917, 916, 912, 907, 904, 899, 898, 896.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

Run artifacts: `scripts/d2ceiling_measure.py`,
`scripts/d2ceiling_verify2.py`, `scripts/d2ceiling_measure_helpers.py`,
the logs `Temp\opencode\d2ceiling_measure_py.log` +
`Temp\opencode\d2ceiling_verify2_py.log`.  NO LEAN BUILD.
