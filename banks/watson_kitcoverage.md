# THE KIT-COVERAGE CHECK ACROSS ALL CEILING CARRIERS — the coverage LAW
# (directive 3: Q74's positive face extended from a sample to a law)

Written 2026-12-08. Subagent pass, Python only over the EXISTING census
data — NO new enumeration (every population is a banked set lookup; the
only computation is the banked `parse_prefix` classification of the named
ceiling carriers). NO LEAN BUILD (the crash guard). NO P=NP OR P!=NP
CLAIM — s = 8 is a CONSTANT; the filters remain filters. This file does
NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

Bank list: `scripts/kitcoverage_check.py` -> `kitcoverage_out.json` (the
full classification, 117 ceiling-carrier rows + the width map), log
`Temp\opencode\kitcoverage_20261208_163430.log` (compute **0.1 s** — a
classification pass, not a census), and this file. Consumed VERBATIM: the
banked instrument's `parse_prefix` (`scripts/wf_v3_attempt.py`,
imported); the q74 classification machinery (`clauses` / `seam_status`,
transcribed verbatim from `scripts/q74_ceilingmaker.py`, anchored);
Run 904's coverage law and residual sets (`q61_cap_out.json` mechanism,
1,837 residual carriers); Run 907's seam-ceiling-maker overlaps
(`q65_seams_out.json`); the scaled-census attainers (`q71_scaled_out.json`,
`q71b_ladder_out.json`); the exact-stage k-carriers (`q35_curve_out.json`
lane1, `q62_beyond_out.json` exactm); the q74 sweep rows + the banked
q74 log's maxI row.

---

## The header

```
DECIDES:     whether the PROVABLE-EXTREME ALIGNMENT holds as a LAW: is
             every ceiling-tight carrier at every banked width KIT-
             COVERED (Run 904's exact coverage law), i.e. do the provable
             classes and the supply-bearing classes coincide across the
             whole ladder?  THE VERDICT: (c) MIXED — the alignment is a
             WIDTH-DEPENDENT MAP, stated exactly.  (a) FULL ALIGNMENT is
             FALSE: the |I|-ceiling attainers are seam-class (NOT
             kit-covered) at 9, 11, 13, 14, 17, 18 (Run 907's 6/8,
             reproduced), plus 20 and 23 through the fresh predicate —
             the supply's |I|-extremes sit exactly where the kit does NOT
             reach, the dual of Run 907.  BUT Q74's positive face
             SURVIVES AS A LAW ON ITS OWN TERRITORY: every k(n)-ceiling
             attainer at the scaled regime 20/21/22 AND at 24 is
             kit-covered (11 of 11 named carriers; the flip Run 912
             found at 21 begins at 20) — the scaled extremes ARE
             provable-by-the-record's-own-machinery — while the k-ceiling
             at 9, 11, 13, 14, 17, 18, 19, 23 is seam-carried (8 of 19
             measured k-widths, n = 23 partially: 1 seam member + 2
             kit-covered of 3).  The seam ceiling-makers form ONE family:
             exact fit, root in {or, not}, vars in {0, 2} (never the lone
             var leaf) — the F-composite/¬-composite sub-family of Run
             904's residual, the class the kit's case table cannot close.
             THE PRINT-CHAIN ROW: the lemma layer covers the scaled
             supply's extremes (k-attainers at 20/21/22/24) and the |I|-
             ceiling attainers at 5, 6, 7, 8, 10, 12, 15, 16, 21, 22, 24
             (+ every seam-LIFT lineage carrier); it does NOT cover the
             seam ceiling-makers — the gap is exactly Q61 §7's named Lean
             seam (the coverage case analysis + the propagation layer
             P-or/P-not/idempotence + the 693 root-level shifts).
HOURS:       ~1 (the context read + the population extraction from the
             banked JSONs + the classification instrument + the check run
             + the bank; compute 0.1 s; no builds, no enumeration).
PRIOR CASE:  Run 904 / Q61 (the 8-lemma kit, the coverage law EXACT at
             271,653 carriers, 0 mismatches, the residual 1,837 + the
             propagation layer 1,144 + the shifts 693); Run 907 / Q65
             (the seam IS the census ceiling-maker at 6/8 residual-band
             widths); Run 920 / Q74 (the five scaled candidates
             kit-covered, the exhaustive counters 138/1,475/8,922);
             Run 917 / Q71b (the ceiling carriers at 23/24 named); Run
             912 / Q71 (the scaled candidates); Run 883 / Q35 (the exact
             k-stage, the k ladder 3..21 at 6..24).
ANALOGUE:    the two-class reading of the supply: the kit's provable
             slack (U1 trailing, U2s renaming, U3/U4/U6/U8/U10 root
             re-entries, U5chain phase) versus the seam's measured slack
             (propagation + shifts).  The ceiling attainers split
             between the two classes width-by-width; the split point
             moves at 20 (the scaled regime) where the and-rooted
             kit-covered shapes take the ceiling from the F-composite
             seam shapes.
LIMIT:       toy scale (n <= 24 through the banked f); the k-attainer
             POPULATIONS are fully banked only at 18..24 — at 6..17 the
             exact stage's NAMED carriers are classified (the full
             attainer sets at 6..17 are not carried per-carrier in the
             banked JSONs; the k ladder VALUES are banked at all of
             6..24); the 19..24 classifications run the fresh predicate
             (the same formula Run 904 verified exactly at 5..18 — its
             application at 19..24 is machine-checked here per carrier
             and, at 20..22, against Run 920's exhaustive sweep of all
             10,535 eligible carriers); n = 3, 4 sit OUTSIDE the kit
             law's domain (n >= 5) and are reported as boundary
             witnesses only.  NO P=NP OR P!=NP CLAIM anywhere.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

1. Run 904's residual: **1,837** carriers at widths 9, 11, 13, 14, 15,
   16, 17, 18 (`q61_cap_out.json` mechanism, byte-equal to
   `q65_seams_out.json`'s `total_residual`).
2. The kit's 8 lemmas: **359,363 fires, 0 exceptions** (q61 kit block).
3. The cap: **0 violations** at 5..18, 271,653 carriers
   (`cap_violating_carriers` empty).
4. Run 907's seam-ceiling-maker overlaps: recomputed from the banked
   parse and asserted EQUAL to `q65`'s
   `maxI_carriers_residual_overlap` at all eight residual-band widths
   (9: `111100000`; 11: `10110100000`; 13: `1011101110010`,
   `1011110100000`; 14: `11111110000000`; 17: `10111101010100000`;
   18: `101110111011100010`; empty at 15, 16) — 0 mismatches.
5. Run 920's sweep statuses at 20..22: re-asserted on the 12 ceiling
   carriers present in `q74_ceilingmaker_out.json`'s attainer rows —
   0 mismatches; the n=20 maxI carrier's identity, status (`member`)
   and nu (= 16) taken from the BANKED q74 log's maxI row.
6. The banked residual-set lookups at L <= 18 agree with the fresh
   predicate on every classified carrier (asserted two-sided, 0
   mismatches).

## §1 THE CEILING-TIGHT POPULATIONS (both ceilings, named per width)

### §1.1 The |I|-ceiling attainers (the maxI carriers)

Source: `q61_cap_out.json` census `maxI_carriers` at 3..18; the banked
q74 sweep + log at 20..22; `q71b_ladder_out.json` attainers with
s1 = maxI at 23..24 (counts asserted against the census |I| histograms:
hist[20] = 1 at 23, hist[20] = 3 at 24 — exact).

| n | maxI | attainers |
|---|------|-----------|
| 3 | 2 | `010`, `011` (the bare var leaf — the n=3 falsifier's carriers) |
| 4 | 4 | `1000` (the unique all-contrastive carrier, the n=4 falsifier's) |
| 5 | 3 | `10000`, `10001`, `10010`, `10011` |
| 6 | 3 | `100000`, `100001`, `100010`, `100011`, `100100`, `100101`, `100110`, `100111` |
| 7 | 5 | `1010010`, `1010011` |
| 8 | 6 | `10101000`, `11100010`, `11100011`, `11101100` |
| 9 | 7 | `111100000` |
| 10 | 7 | `1011101100` |
| 11 | 8 | `10110100000`, `11010001000`, `11010010011`, `11010011010` |
| 12 | 9 | `101011101100` |
| 13 | 10 | `1011101110010`, `1011110100000`, `1111110001100`, `1111110110000` |
| 14 | 10 | `10111011100100`, `10111011100101`, `11111110000000` |
| 15 | 11 | `110100111010010`, `110111000101000`, `110111000111000`, `110111001000010`, `110111001000011` |
| 16 | 13 | `1101001111100010` |
| 17 | 13 | `10101111110001100`, `10101111110110000`, `10111101010100000`, `10111101110110000`, `11010011111000100`, `11010011111000101`, `11010111011011010`, `11011010010011011` |
| 18 | 15 | `101110111011100010` |
| 20 | 16 | `10111101110111001100` (nu = 16, the q74 log's maxI row) |
| 21 | 18 | `110111111001001100010` |
| 22 | 18 | `1011110111111000110000`, `1101011101101111100010`, `1101111110010011000100`, `1101111110010011000101`, `1101111110010011001000` |
| 23 | 20 | `10111011101110011100010` (Run 917's pure-singleton ceiling-maker) |
| 24 | 20 | `101110111011100111000100`, `101110111011100111000101`, `110101110111100111000010` |

(19 is not an |I|-census width in the banked set; 5..18 + 20..24 are the
banked windows.)

### §1.2 The k(n)-ceiling attainers (nu = k_exact)

The banked k ladder (`q71b_ladder_out.json` `range_rows`, exact at every
measured width): k = 3, 5, 7, 8, 7, 9, 10, 11, 12, 12, 14, 14, 15, 16,
17, 19, 19, 20, 21 at n = 6..24. Source: `q35_curve_out.json` lane1
exact-stage profiles at 6..17 (the NAMED carriers; the full attainer
populations at 6..17 are not carried per-carrier in the banked JSONs —
stated, not papered over), `q62_beyond_out.json` exactm at 18/19 (the
closed populations: 6 attainers at k(18) = 15, 1 at k(19) = 16), and
the q71/q71b attainer lists at 20..24 (complete: 1/1/4/3/1).

| n | k | attainers (nu = k) |
|---|---|--------------------|
| 6 | 3 | the 8 maxI carriers (`100000`..`100111`) |
| 7 | 5 | `1010010`, `1010011` |
| 8 | 7 | `10101000` |
| 9 | 8 | `111100000` |
| 10 | 7 | 10 carriers: `1011001100`, `1011101000`, `1011101100`, `1100101000`, `1100111000`, `1101000010`, `1101000011`, `1110111000`, `1111000001`, `1111001100` |
| 11 | 9 | `10110100000` |
| 12 | 10 | `101010101000` |
| 13 | 11 | `1010111100000` |
| 14 | 12 | `11111110000000` |
| 15 | 12 | the 5 maxI carriers |
| 16 | 14 | `1101001111100010` |
| 17 | 14 | `10111101010100000`, `11010011111000100`, `11010011111000101`, `11010111011011010`, `11011010010011011`, `10101010111100000` |
| 18 | 15 | `101110111011100010`, `101111011110000000`, `110101100101000011`, `110101101000001000`, `110110100100111000`, `110110100101000011` |
| 19 | 16 | `1111111111000000000` |
| 20 | 17 | `11010011101011100010` (cand 1) |
| 21 | 19 | `110111111001001100010` (cand 2) |
| 22 | 19 | `1101011101101111100010` (cand 4), `1101111110010011000100` (cand 5), `1101111110010011000101`, `1101111110010011001000` |
| 23 | 20 | `10111011101110011100010`, `11010111011110001000010`, `11010111110100000001000` |
| 24 | 21 | `110101110111100111000010` (Run 917's first-measured lift) |

## §2 THE KIT CLASSIFICATION PER CEILING CARRIER

The verdict predicate is Run 904's coverage law at the carrier's OWN
width: **kit-covered iff NOT {T = 0 AND root ∈ {or, not} AND var-count ≠ 1
AND NOT an odd ¬-chain over F}** (exact at 271,653 carriers, 0
mismatches). Computed through the banked `parse_prefix`; at L <= 18
cross-checked against the banked residual-set lookups; at 19..24 the
fresh predicate (the same formula), additionally anchored at 20..22
against Run 920's exhaustive sweep statuses. The full 117-row table is
in `kitcoverage_out.json`; the seam rows are:

**The |I|-ceiling seam rows (RESIDUAL = not kit-covered), in-domain:**

| n | carrier | shape | why residual |
|---|---------|-------|--------------|
| 9 | `111100000` | `O(-F,F)` | exact fit, or-root, vars 0 |
| 11 | `10110100000` | `-A(-F,F)` | exact fit, not-root, vars 0 |
| 13 | `1011101110010` | `-O(V1,-V0)` | exact fit, not-root, vars 2 |
| 13 | `1011110100000` | `-O(--F,F)` | exact fit, not-root, vars 0 |
| 14 | `11111110000000` | `O(O(-F,F),F)` | exact fit, or-root, vars 0 |
| 17 | `10111101010100000` | `-O(----F,F)` | exact fit, not-root, vars 0 |
| 18 | `101110111011100010` | `-O(V1,-O(F,V0))` | exact fit, not-root, vars 2 |
| 20 | `10111101110111001100` | `-O(-O(V1,-V1),F)` | exact fit, not-root, vars 2 (fresh predicate; banked member in the q74 log) |
| 23 | `10111011101110011100010` | `-O(V1,-O(F,O(F,V0)))` | exact fit, not-root, vars 2 (fresh predicate) |

Boundary witness outside the law's domain: n = 4 `1000` (`-F`, exact
fit, not-root, vars 0 — the predicate's shape, at the width where the
kit's pad-coalesce has no pad to use; Q61 §2's banked refuted
unconditioned form).

**The k-ceiling seam rows (in-domain):** 9 `111100000`; 11
`10110100000`; 13 `1010111100000` (`--O(-F,F)`, vars 0); 14
`11111110000000`; 17 `10111101010100000` AND `10101010111100000`
(`----O(-F,F)`, vars 0); 18 `101110111011100010` AND
`101111011110000000` (`-O(-O(-F,F),F)`, vars 0); 19
`1111111111000000000` (`O(O(O(-F,F),F),F)`, vars 0); 23
`10111011101110011100010` (1 of 3 — the other two k-attainers at 23 are
and-rooted, kit-covered).

**The seam-LIFT lineage rows (kit-covered at their own width — T > 0,
U1-trailing covered — but pad-lifts of a residual parent):** 10 k
`1111000001` (lift of `111100000` at m=9); 14 maxI `10111011100100`,
`10111011100101` (lifts of `1011101110010` at m=13); 24 maxI
`101110111011100111000100`, `101110111011100111000101` (lifts of the
23 seam ceiling-maker at m=23). The seam's own pads sit INSIDE the
kit-covered side one width up.

## §3 THE CROSS-CHECKS (all asserted in the run, 0 mismatches)

1. Run 907's eight overlap lists == the computed residual members among
   the |I|-populations (byte-equal, all eight widths).
2. Run 920's sweep statuses == the computed statuses on the 12 ceiling
   carriers present in the q74 out rows.
3. The banked residual sets == the fresh predicate at L <= 18 (two-sided,
   every classified carrier).
4. Population-count assertions: the maxI attainer counts ==
   `n_at_maxI` (q61) and == hist[maxI] (q71/q71b); the k-attainer
   counts == the closed exactm/attainer-list populations; the n=20
   maxI carrier == the banked q74 log's maxI row.

## §4 THE COVERAGE LAW'S VERDICT — the width-dependent map, stated exactly

**(c) MIXED.** Neither (a) full alignment nor a blanket (b) seam
exception: the alignment is a map over widths, different on the two
ceilings.

**THE |I|-CEILING MAP** (in-domain widths 5..18, 20..24):
- SEAM ceiling-makers (the |I|-extreme NOT kit-covered):
  **9, 11, 13, 14, 17, 18, 20, 23** — Run 907's six reproduced + the two
  fresh-predicate widths. At every one of these widths the seam
  ceiling-maker is an EXACT-FIT or/not-rooted composite with vars ∈
  {0, 2} — the F-composite/¬-composite sub-family of Run 904's residual.
- KIT-ALIGNED widths (every |I|-attainer kit-covered):
  **5, 6, 7, 8, 10, 12, 15, 16, 21, 22, 24** (12 widths; n = 3, 4 are
  the outside-domain boundary witnesses — 3's bare-var attainers would
  be U2s-covered, 4's `1000` is residual-shaped where the kit has no
  pad to coalesce with).

**THE K-CEILING MAP** (measured k-widths 6..24):
- SEAM ceiling (the nu-extreme NOT kit-covered): **9, 11, 13, 14, 17,
  18, 19, 23** (8 of 19; 23 partially — 1 seam member + 2 kit-covered).
- KIT-ALIGNED: **6, 7, 8, 10, 12, 15, 16, 20, 21, 22, 24** (11 of 19;
  20/21/22/24 COMPLETELY: every named k-attainer kit-covered).

**THE FLIP AT 20, now a law.** Run 912/920's finding (the five scaled
candidates kit-covered, the seam NOT the scaled wellspring) is the
20..22 slice of a regular map: at the scaled regime the ceiling-makers
are AND-ROOTED (`A(-V1,--O(F,V0))`, `A(O(O(F,-V1),F),V0)`,
`A(-O(V1,V1),O(F,V0))`, ...) — the kit's U6+U10 pair's own territory —
while below 20 (and again at 23's maxI side) the ceiling-makers are the
F-composite seam shapes. The one within-width divergence: at 20 the
|I|-attainer (`10111101110111001100`, nu = 16 < 17) IS seam while the
k-attainer (`11010011101011100010`, nu = 17) is kit-covered — the two
ceilings separate at 20 exactly where the demand 17 first ceases to be
|I|-hostable.

**The dual of Run 907, stated:** the seam is not merely "often" the
ceiling-maker — the seam ceiling-makers at 9..23 are ONE lineage of
exact-fit or/not-rooted F-composites (`O(-F,F)` at 9 grows through
`O(O(-F,F),F)` at 14 to `O(O(O(-F,F),F),F)` at 19, beside the
`¬O(...)` variants), and the kit's coverage law provably excludes
exactly that family (vars ≠ 1 kills U2s; no and-root kills U6/U10; no
odd chain kills U5chain; exact fit kills U1). The supply's |I|-extremes
below 20 sit precisely where the record's own machinery cannot reach;
the scaled supply's extremes (20..22, 24) sit inside it.

## §5 THE PRINT-CHAIN ROW (what the lemma layer covers, the gap named)

**Covered by the lemma layer (S1_2-provable: the kit lemmas + the
coverage law as machine-checked predicates):**
- EVERY k(n)-ceiling attainer at 20, 21, 22, 24 — the scaled supply's
  extremes, 11/11 named carriers (Q74's five + cand 3's kin + the
  24 lift) — each carries an explicit kit pair (and-root: U6 + U10, or
  exact-fit var-included: U2s/U3/U4 + the root re-entry).
- EVERY |I|-ceiling attainer at 5, 6, 7, 8, 10, 12, 15, 16, 21, 22, 24
  (36 carriers), with their mechanism pairs named per carrier in the
  out JSON (e.g. 5: {U8, U1} / {U4, U2s}; 8: {U5chain, U3} / {U6, U2s}).
- The seam-LIFT lineage carriers (5 rows: at 10 k, at 14 maxI ×2, at 24
  maxI ×2) — kit-covered at their own width by U1-trailing + the root
  kit; their seam ancestry is one width down.

**NOT covered (the print chain's next row — the gap, named):**
- The seam ceiling-makers at |I|: 9, 11, 13, 14, 17, 18, 20, 23 (9
  carriers) and at k: 9, 11, 13, 14, 17, 18, 19, 23 (10 carriers,
  overlapping sets) — the exact-fit or/not-rooted vars ∈ {0,2}
  F-composite family. For these the record's second-slack account is
  Run 904 §4's measured layer: the propagation lemmas P-or / P-not
  (dominated by IDEMPOTENCE) explaining 1,144 residual carriers + the
  693 root-level re-composition shifts, none uniform-lemma'd.
- The formalization consumes exactly Q61 §7's list: the grammar layer,
  the kit lemmas (one per mechanism), the coverage case analysis (the
  exact-fit × root-kind × var-count table), and the residual's uniform
  layer — the 693 shifts (or the strengthened structural induction with
  P-or/P-not/idempotence as step lemmas, base case `111100000` at 9).
  THAT is the row that closes the print chain: with it, the lemma layer
  covers the supply's extremes at EVERY banked width; without it, the
  coverage law's honest form is the width map of §4.

---

## The refuters (pre-registered / honored)

1. **The alignment refuter (HONORED — it fired).** "Full alignment" was
   the hoped-for law; it died at 9 (Run 907 already said so) and the
   check's job was to state what survives: the width map, and the
   k-side's clean 20..22/24 alignment.
2. **The population refuter (HONORED — quiet).** Every attainer count
   asserted against its banked census (`n_at_maxI`, hist[maxI], the
   closed exactm populations, the attainer lists); the n=20 maxI
   carrier taken from the banked q74 log line, not reconstructed.
3. **The predicate refuter (HONORED — quiet).** The fresh predicate at
   L <= 18 asserted equal to the banked residual-set lookups on every
   carrier, two-sided; the 19..24 applications anchored against Run
   920's exhaustive 10,535-carrier sweep statuses where the rows
   exist.
4. **The transcription refuter (HONORED — quiet).** The q74
   classification instruments transcribed verbatim (the one deviation:
   lineage lookups at the even widths 10/12 read the banked
   residual_count = 0 instead of a missing set — asserted, and it only
   touches lineage tagging, never the kit verdict).
5. **The over-claim refuter (self-imposed, honored).** No claim beyond
   the banked windows; the 6..17 k-attainer populations are honestly
   marked as the exact stage's NAMED carriers, not full populations; no
   P=NP / P!=NP claim anywhere; the filters remain filters.

## The honest boundary

Toy scale, n <= 24, through the banked f. The k-attainer populations at
6..17 are named-carrier populations (the ladder VALUES are exhaustive);
18..24 are complete. The classification at 19..24 runs the coverage
law's formula beyond its exhaustively-verified domain (5..18) — per
carrier machine-checked here and, at 20..22, backed by Run 920's
exhaustive sweep; a uniform re-verification at 19..24 is the formal
layer's work, not this pass's. NO LEAN BUILD. NO GIT. NO record
operations — TETHER_VPVNP_TRANSFER_RECORD.md NOT written. Unique log
`kitcoverage_20261208_163430.log`; data bank `kitcoverage_out.json`.
Circle.
