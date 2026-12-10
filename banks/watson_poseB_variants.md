# POSE B ON THE VARIANTS — THE V3/V4 SUPPLY CENSUS: THE CANDIDATE TRANSFORMS'
# CAPACITY CURVES AGAINST THE DEMAND
# (Run 982's cap-break finding's VERIFICATION half; the CENSUS half of the
# simulated-finding discipline — the two-column distinction enforced throughout)

Written 2026-12-08. Subagent ANALYSIS + COMPUTE pass (Run 983). Python over
the operator's forward engine + the banked instruments verbatim. NO LEAN
BUILDS (the crash guard). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO P=NP OR P≠NP
CLAIM anywhere — the census is about the TOYS variant grammars (the
operator's own variant engines, V3/V4 of Run 982's knobs table); the
filters remain filters; the kernel is the arbiter.

Bank list: `scripts/poseb_variants.py` -> `poseb_variants_out.json` +
`poseb_variants_registration.json` (Phase 0, frozen before any compute; the
sequencing rule REPRODUCTION BEFORE CENSUS enforced in code — the census
phase is gated on the reproduction flag). The banked instrument imported,
not reimplemented (`scripts/wf_v3_attempt.py`: `ftab_for`); the operator's
variant engine transcribed VERBATIM from `scripts/q73_operator.py`
(`parse_variant`/`f_variant`/`f_variant_exact`/`_attach`/`mult_pack`/
`comp_scan`/`tau_hitting`/`greedy_pack`/`greedy_hit`/`masks_to_positions`);
the killing machinery transcribed VERBATIM from `scripts/q71b_ladder.py`
(`pos_mask_of`/`flipbits_to_positions`/`tau_split`/`gate_instrument`/
`brute_minimal`, the constant S the declared one-parameter delta per
`pose1_tier.py`'s pattern); the banked census JSONs consumed verbatim
(q61 + q73_operator_out). Every number below is either a banked field or a
fresh exact computation asserted against one; nothing is minted beyond the
assembly. Log: `Temp\opencode\poseB_variants_20261208_232806.log` (25.0 s
compute; 0 tau budget-skips; the heavy packing path never fired).

---

## THE TWO-COLUMN DISCIPLINE (stated first — this run exists because of it)

Run 982's V3/V4 cap-breaks are **SIMULATED**: the variant grammars were
computed (the knobs table: accepted counts + margins), never censused — no
per-carrier nu, no capacity curve, no depth ledger existed. The frozen
refuter names the gap exactly: *a capacity claimed from the simulator's
cap-break ALONE (without the per-carrier nu census) is the SIMULATED GUESS,
not the measured capacity*. This run is the **CENSUS half**: the same
variant engines, run forward, with EVERY accepted carrier at EVERY width
5..14 profiled per carrier (the |I|, the minimal masks, the packing supply
nu, the tau, the depth ledger) — the Pose-B census shape applied to the
candidate transforms. The two columns:

| object | column | grade |
|---|---|---|
| V3/V4 accepted counts + margins at 6..14 (Run 982's knobs table) | SIMULATED (re-derived here byte-identically — the reproduction gate) | the engine's |
| maxI = n at 9/11/13/14 (V3) and 8/13 (V4) | SIMULATED in Run 982 → **CENSUSED here** (asserted from the carrier-level \|I\| census) | measured |
| k_V3(n), k_V4(n), the nu supply, the depth ledgers | **CENSUS** (this run; did not exist before) | measured, exact at 5..14 |

---

## The header

```
DECIDES:     THE VARIANT CARRIER CENSUS — the corridor-transform criterion's
             first real test, MEASURED not simulated. Six things banked:
             (1) THE REPRODUCTION GATE: the operator's variant engines
             re-derive the banked SIMULATED table byte-identically (the V3/V4
             accepted counts + margins at 6..14, ALL GREEN) and the CAP-BREAK
             VERIFICATION is read off the CARRIER-LEVEL |I| census — maxI = n
             at 9/11/13/14 (V3) and 8/13 (V4) now MEASURED per carrier (Run
             982's simulated finding, censused); (2) THE CAPACITY CURVES
             EXACT over the FULL accepted populations at 5..14: k_V3 = 4, —,
             6, 7, 9, 9, 11, 11, 13, 14 and k_V4 = 4, 4, 6, 8, 8, 8, 9, 11,
             13, 13 — capacity_V3 rides ONE UNIT ABOVE the parse grammar's
             measured range at every width 9..14 (+1, six consecutive widths)
             and ONE UNIT ABOVE THE PARSE GRAMMAR'S THEOREM CEILING
             (floor(n/2)−1) at the odd widths 9/11/13 — the cap-break's
             capacity consequence, MEASURED (the ceiling line's Step-1
             premise, the cap, is exactly what the variant broke, and the
             headroom is TAKEN, not merely permitted); V4 exceeds the parse
             range at 12/13/14 (+1); (3) THE TREND'S IMPLICATION: both curves
             are LINEAR at slope ≈ 1/2 (V3 +1.14 packing units/width, V4
             +1.00, the parse grammar +0.93 measured) — the cap-break bought
             a LEVEL lift (≤ +1), NOT a slope change; the corridor (C1/C2) is
             NOT opened; (4) THE SCORING against the demand at every banked
             window: capacity_V = 2/3/3/5/6 vs demand 5/11/25/≥55/≥65 at
             n = 7/8/10/12/14 — BOTH VARIANTS LOSE AT EVERY BANKED WINDOW
             (the deficits 3/8/21/≥50/≥59, each ≤ 1 smaller than the parse
             grammar's 3/8/22/≥51/≥60) — the mechanism-candidate verdict, NOT
             a win (Run 910's mint definition: loses less is not winning);
             (5) THE DEPTH COLUMN (the region-valued criterion's
             co-measured second column, the degenerate pair per §R3): V3's
             completion SPANS ITS UNITS — max depth 0 at 5..13, 1 at 14, the
             rung 2 NEVER held (the Run 905 refuter fires on the depth axis:
             V3 FAILED, the failure's location the exact-fit completion's
             forced resolution); V4's depth column: max depth exactly 2 at
             EVERY measured width 10..14 (onset n = 10 vs the parse grammar's
             17 — the rung held from onset, 32 depth-2 cells, 10 priced
             exactly at capacity 2 = depth, bridged 0 — Run 927's two
             conditions HOLD measured — and 22 with capacity ≥ 2 via the
             gap-2 component, the exact capacity unpriced, |multis| up to 37
             > 14, the skip REPORTED never guessed); Run 938's one-carrier
             survivor law does NOT transfer to V4 (10 of the 32 cells split
             the surplus across TWO components — the pair form's
             distribution-invariance, §R1.4's point 5, is what holds the
             rung), and Run 939's trade-off clause TRANSFERS (0 of the 32
             cells compose ceiling-tier nu with depth ≥ 2); (6) RUN 905
             RE-CHECKED: the zero-leak landing AT the variant's own cap at
             every width (childI_max == maxI, 0 leaks; the depth≤2 suspended
             enumeration at 14 lands exactly AT maxI(14) for both variants) —
             and the PAD-ROUTE finding: V3's pad route is DEAD (0
             pad-accepted carriers at every width — exact-fit kills trailing;
             the population IS the completion class, the collapse verified
             from the carrier side), V4's pad route is ALIVE (pads carry
             contrast to the cap tier: 2 of the 4 max-tier carriers at 14 are
             pads) — the coalescence/exchange structure is what sealed the
             pad route, measured.
HOURS:       ~2.5 (the context read; the census script written and run clean
             end to end after two anchor-caught transcription fixes — the
             realized_full definition and the killing receipt's
             minimal-diff shape, both caught by the byte-equal anchors
             BEFORE any census number; 25 s compute; the bank).
PRIOR CASE:  Run 982/Q73 (THE SIMULATORS FIRST LAW — the cap-breaks
             SIMULATED; the operator + the variant engines this run
             transcribes verbatim; the K0 anchor); Run 933 (Pose B's spec:
             the census shape, the refuter); Run 981/watson_poseC_criterion +
             watson_poseC_region (the scoring line: the pair clauses, the
             rung 2, the single-operation reduction §R3, the verdict
             grammar); Run 908/Q66 (the range theorem — the parse baseline
             R(n) and the ceiling the variants are measured against; the
             cross table's demand windows 5/11/25/≥55/≥65); Run 901 (the
             demand ACCELERATING-UNDER-PROJECTION — quoted as a projection,
             never a theorem); Run 905 (the zero-exceptions law — re-checked
             on the variant carriers); Run 938/937/927/939 (the depth ledger
             machinery: the survivor law, the component decomposition, the
             two checkable conditions, the trade-off clause); Run 940 (the
             entry-transient pattern — the shape of V4's oscillating break);
             Run 921 (the pure-singleton anomaly — the break carriers'
             shape); Run 910/910b (the mint definition: loses less is not
             winning); Run 882/877/912/917 (the killing receipt shape,
             anchored byte-equal at walls16 AND the n = 20 attainer BEFORE
             the variant receipts).
ANALOGUE:    A CENSUS TAKEN OF A PROTOTYPE'S FACTORY — the simulator's
             loss-rate readout (Run 982) was the factory's brochure; this
             pass walked the factory floor and counted every unit it
             actually ships: per carrier, at every width, the contrast
             profile, the packing supply, the depth ledger — and scored the
             shipped curve against the same finish line the parse grammar
             was photographed at (Pose C's criterion, unchanged). The
             brochure said the cap breaks; the census says by how much the
             RANGE moves (a level lift, not a slope change) and where the
             break's depth lives (V4: a width-invariant 2 from onset 10; V3:
             nowhere).
LIMIT:       SIMULATOR-SIDE (the validity chain stated in §8): the variant
             engines are the operator's own Part E engine + the variant
             rules — Run 982's reproduction validates the engine at the
             parse grammar, the K0 anchor re-asserted byte-exact at 5..14
             here, and the census instruments anchored byte-equal at the
             Run 982 anchor set + the Run 882/917 killing receipts BEFORE
             any census number; the kernel certification of variant
             carriers QUEUES behind the parse-form cascade (NO LEAN BUILD;
             no lean.exe co-residency). Widths 5..14 only (the simulator's
             validated range; the scaled widths are the queue's next leg).
             The demand side is a CLASSIFIED PROJECTION (floors at 12/14) —
             every corridor verdict PROJECTION-CONDITIONAL; the depth rung
             2 is the criterion's DEFINITION (never quoted as data). The 22
             depth-2 cells with |multis| > 14 have capacity ≥ 2 measured
             (the gap-2 component) with the exact capacity/bridged UNPRICED
             (the enumeration skip, reported, never guessed). The variant
             engines' conservation laws (the drop law, the enter law) were
             validated at the parse grammar (Run 982); their variant-side
             status is measured-adjacent only (the route decomposition) —
             the next validity leg. NO P=NP OR P≠NP CLAIM anywhere — the
             census is about the TOYS variant grammars; the filters remain
             filters; the kernel is the arbiter.
```

---

## §1 THE ENGINES + THE ANCHORS (the validity chain's first links, ALL asserted before any census number)

1. **The profile anchors (the Run 982 anchor set)**: walls16, lift17,
   k18att, k19att — realized / n_minimal / nu / s1 / H all **BYTE-EQUAL**
   through the banked f; `profile_fast` (the census's vectorized per-carrier
   workhorse) == `comp_scan` verbatim on all four. The six tau anchors
   (walls16 9, C16 9, A17 10, B17 10, k18att 15, k19att 16) — the min-hit
   B&B **BYTE-EQUAL**.
2. **The killing-instrument anchors (the Run 882/917 receipt shape)**:
   walls16 with S = 8: tau_split 9, min_hit 9, brute **None** over
   **39,203** cubes, gates **13 (wit 9) / 0 within 8** — BYTE-EQUAL to the
   banked Run 882/36a shape; the n = 20 attainer `11010011101011100010`:
   min_hit 9, brute None / **263,950**, gates **23 (wit 17) / 0** —
   BYTE-EQUAL to the banked Run 917 receipt. (Two transcription fixes were
   caught HERE, before any census number: the banked `realized` field is
   the FULL realized-mask count, and the killing receipts' minimal diffs
   include the contrastive singletons as position-mask ints — both now
   verbatim.)
3. **The K0 engine anchor at the census's own range**: V0-base reproduces
   the banked accepted counts, the |I| histograms AND the maxI at ALL TEN
   widths 5..14 byte-exactly (0 mismatches vs q61) — the operator's variant
   engine is the banked grammar, parameterized.

---

## §2 THE REPRODUCTION GATE (the simulated table re-derived; the cap-break verified at the carrier level)

The engines re-derive the banked SIMULATED table byte-identically at 6..14
(the knobs rows: accepted + margin) — **ALL GREEN** — and the census
extends the table one width down (n = 5, fresh, engine-anchored):

| n | V3 acc | V3 maxI (margin) | V4 acc | V4 maxI (margin) | gate |
|---|---|---|---|---|---|
| 5 | 2 | 4 (1) | 7 | 4 (1) | fresh (anchored) |
| 6 | 0 | — | 14 | 4 (2) | OK / OK |
| 7 | 2 | 6 (1) | 29 | 6 (1) | OK / OK |
| 8 | 5 | 7 (1) | 61 | **8 (0)** | OK / OK |
| 9 | 14 | **9 (0)** | 129 | 8 (1) | OK / OK |
| 10 | 20 | 9 (1) | 268 | 8 (2) | OK / OK |
| 11 | 26 | **11 (0)** | 545 | 8 (3) | OK / OK |
| 12 | 33 | 11 (1) | 1107 | 11 (1) | OK / OK |
| 13 | 74 | **13 (0)** | 2245 | **13 (0)** | OK / OK |
| 14 | 148 | **14 (0)** | 4558 | 13 (1) | OK / OK |

**THE CAP-BREAK VERIFICATION (measured, not simulated): maxI = n at
9/11/13/14 for V3 and at 8/13 for V4, asserted from the carrier-level |I|
census.** Run 982's SIMULATED finding is now CENSUSED. The |I| histograms
per width are banked field-for-field in `poseb_variants_out.json` (e.g.,
V3 at 14: {8: 4, 9: 8, 10: 33, 11: 69, 12: 28, 13: 5, 14: 1}; V4 at 14:
{2: 309, 3: 2560, 4: 842, 5: 138, 6: 290, 7: 182, 8: 126, 9: 44, 10: 34,
11: 22, 12: 7, 13: 4}).

**THE BREAK CARRIERS' KIND (the census's structural finding): every maxI =
n carrier at every break width is PURE-SINGLETON** — s1 = n, H = 0,
nu = n, the all-flips-reject carrier:

| variant | n | break carrier | profile |
|---|---|---|---|
| V3 | 9 | `111001000` | s1 9, H 0, nu 9 |
| V3 | 11 | `10110100000` | s1 11, H 0, nu 11 |
| V3 | 13 | `1010111001000` | s1 13, H 0, nu 13 |
| V3 | 14 | `11111100100000` | s1 14, H 0, nu 14 |
| V4 | 8 | `11100010` | s1 8, H 0, nu 8 |
| V4 | 13 | `1110011100010` | s1 13, H 0, nu 13 |

The echo of Run 921's pure-singleton anomaly (the parse grammar's
23-ceiling-maker): at the variants the anomaly is the BREAK's own shape —
the top of the |I| tier IS the k-tier, exactly one break carrier per
break width (the hist's top bin: 1 carrier at each of 9/11/13/14 for V3,
8/13 for V4).

---

## §3 THE CAPACITY CURVES (exact, over the FULL accepted populations; the nu supply per carrier)

The packing supply nu was computed **per carrier** at every width (the
K-pair machinery: DP = mult_pack's subset DP for H; min-hit = the budgeted
B&B for tau; DFS = the conflict-graph component decomposition for the
depth ledger) — every accepted carrier of every width, no early stop
needed at these populations; the vectorized profile cross-checked against
`comp_scan` VERBATIM on a per-width sample (all |I|-max carriers + every
23rd carrier; **0 mismatches at every width**; e.g., 203 samples at V4
n = 14). 0 tau budget-skips; the heavy packing path never fired.

| n | V3 pop | k_V3 | **cap_V3** | V4 pop | k_V4 | **cap_V4** | parse k | parse R | ceiling floor(n/2)−1 |
|---|---|---|---|---|---|---|---|---|---|
| 5 | 2 | 4 | **1** | 7 | 4 | **1** | — | — | 1 |
| 6 | 0 | 0 | — (no carriers) | 14 | 4 | **1** | 3 | 1 | 2 |
| 7 | 2 | 6 | **2** | 29 | 6 | **2** | 5 | 2 | 2 |
| 8 | 5 | 7 | **3** | 61 | 8 | **3** | 7 | 3 | 3 |
| 9 | 14 | 9 | **4** | 129 | 8 | **3** | 8 | 3 | 3 |
| 10 | 20 | 9 | **4** | 268 | 8 | **3** | 7 | 3 | 4 |
| 11 | 26 | 11 | **5** | 545 | 9 | **4** | 9 | 4 | 4 |
| 12 | 33 | 11 | **5** | 1107 | 11 | **5** | 10 | 4 | 5 |
| 13 | 74 | 13 | **6** | 2245 | 13 | **6** | 11 | 5 | 5 |
| 14 | 148 | 14 | **6** | 4558 | 13 | **6** | 12 | 5 | 6 |

(capacity_V(n) = floor((k_V(n)−1)/2) — the variant's certified-range
function, §1 of the criterion's definition, with the variant's own f as
the covering machinery's f-equivalent.)

**THE RANGE COMPARISON (the pose's scoring question: does the variant's
range exceed the parse grammar's? by how much?):**

- **V3 exceeds the parse grammar's measured range at every width 9..14
  (+1, six consecutive widths)**; matches at 7/8; its n = 6 row is the
  empty population (no carriers — the range undefined, honestly reported).
- **V3 exceeds the parse grammar's THEOREM CEILING (floor(n/2)−1) at the
  odd widths 9/11/13 (+1)** and is tight at 7/8/10/12/14. This is the
  cap-break's capacity consequence MEASURED: the ceiling line's Step-1
  premise (Run 904's cap, maxI ≤ n−2) is exactly what V3 broke, the
  ceiling does not bind the variant's class, and the headroom is TAKEN —
  k_V3 = n at the odd widths, carried by the pure-singleton break
  carriers. The first measured exceedances of that ceiling line anywhere
  in the program — INSIDE THE VARIANT'S OWN CLASS, not the parse
  grammar's.
- **V4 exceeds the parse range at 12/13/14 (+1)** and matches at 6..11;
  vs the ceiling: tight at 7/8/9/11/12/13/14, −1 at 6/10, +1 at 13.
- V4's n = 14 best carrier `11011100010010` (nu 13 = s1 12 + H 1) is
  **full-attainment at the keying**: 2s+1 = 13 = k_V — headroom 0 (the
  Run 917 k(21) echo, at the variant's widest measured width).

**THE TREND'S IMPLICATION (the scoring protocol's step 3): both curves are
LINEAR at slope ≈ 1/2.** V3's k rides +1.14 packing units/width (R +0.57),
V4's +1.00 (R +0.50 exactly), the parse grammar's +0.93 measured — the
same line family, lifted at most +1. **The cap-break bought a LEVEL lift,
not a slope change. The corridor (C1/C2) is NOT opened**: no
super-linearity anywhere in the measured window, and the demand's
schedule (the reach-riding projection) outruns a 1/2-slope line at every
banked window.

---

## §4 THE CONTRASTIVE-CAP ANALOG (does the variant have its own cap? the depth of the break)

- **V3: NO cap ≥ 2 anywhere in the measured window.** The margin
  (n − maxI) is 1 or 0 at every populated width from 7 on (1, 1, 0, 1, 0,
  1, 0, 0); the parse world's law maxI ≤ n−2 NEVER holds. The break
  (maxI = n) is **SUSTAINED**: first at 9, recurring at 11, 13, 14 —
  never returning to margin ≥ 2. Not an entry transient.
- **V4: the break is an OSCILLATING TRANSIENT (the Run 940 entry-transient
  pattern).** maxI = n at 8 and 13; between them the margin ≥ 2 band
  RE-ESTABLISHES (2 at 10, 3 at 11) before collapsing again (1 at 12, 0 at
  13, 1 at 14). V4 has no fixed-offset cap law in the measured window;
  its own cap would be maxI ≤ n−1, which holds at every populated width
  except the two break widths (8, 13).

---

## §5 RUN 905 RE-CHECKED ON THE VARIANT CARRIERS (the frozen refuter's content, re-keyed honestly)

1. **The zero-leak landing AT the variant's own cap**: childI_max == maxI
   at every width 6..14 for BOTH variants — 0 leaks past the variant's own
   census cap, at every width. The completion events land AT the cap,
   never past it (the Run 905 shape).
2. **The depth≤2 suspended enumeration at n = 14** (the Run 905
   pad-completion shape, variant-side): V3 — 839 suspended 12-bit
   prefixes, 3,356 events, **148 accepted completions** (= ALL of V3's
   n = 14 population: the collapse to the completion class verified from
   the carrier side), 0 beat the cap, the max landing |I| = 14 = maxI(14)
   — **LANDS AT THE CAP**; V4 — 651 suspended prefixes, 2,604 events, 130
   accepted completions, 0 beats, landing 13 = maxI(14).
3. **THE PAD-ROUTE FINDING (the load-bearing law re-measured)**: Run 982's
   verdict — the coalescence/exchange structure is LOAD-BEARING for Run
   905's zero-leak law — is now measured from the route side. **V3's pad
   route is DEAD**: 0 pad-accepted carriers at every width (exact-fit
   kills trailing: a pad child of an exact-fit parent completes at n−1
   < n and is never accepted); every |I| = n carrier is a COMPLETION.
   **V4's pad route is ALIVE**: pads carry contrast to the cap tier (2 of
   the 4 max-tier carriers at 14 are pads; pads reach |I| = 13 = maxI(14),
   vs the parse cap 12 at that width). The honest re-key: Run 905's law as
   banked (the parse world's pads never leak past n−2) does not carry
   verbatim to the variants — removing the exchange structure (V4)
   re-opens the route to the cap; removing trailing acceptance (V3) kills
   the route outright. The variants' OWN caps are the measured maxI
   profiles, and nothing leaks past THEM (§5.1) — the refuter's content,
   restated at the variant's own scope.

---

## §6 THE SCORING (Pose C's criterion, the region-valued form; the single-operation reduction per §R3)

V3/V4 are single-operation transforms (one grammar, one completion): per
the region appendix's §R3 the pair degenerates to one census with two
columns — the capacity column scored against the demand, the depth column
against the rung 2. No legality/settlement check applies (nothing is
split or nested — the rows are single-curve shape).

### 6.1 The cross table (the capacity column; the demand PROJECTION-QUOTED, floors at 12/14)

| window | s_top (status) | demand 2s_top+1 | cap_V3 | cap_V4 | parse R | verdict (both variants) |
|---|---|---|---|---|---|---|
| n* = 7 | 2 (CERT) | 5 | 2 | 2 | 2 | **LOSES** (deficit 3; the parse grammar TOUCHED here — the variants do not: 2 < 5) |
| n = 8 | 5 (CERT) | 11 | 3 | 3 | 3 | **LOSES** (deficit 8) |
| n = 10 | 12 (CERT) | 25 | 4 | 3 | 3 | **LOSES** (deficit 21; V3 one less than the parse grammar's 22) |
| n = 12 | ≥ 27 (FLOOR-LB) | ≥ 55 | 5 | 5 | 4 | **LOSES** (deficit ≥ 50; the parse grammar's ≥ 51) |
| n = 14 | ≥ 32 (FLOOR-LB) | ≥ 65 | 6 | 6 | 5 | **LOSES** (deficit ≥ 59; the parse grammar's ≥ 60) |

**Both variants LOSE at every banked demand window.** No N₀ exists on the
measured data; C1 fails at every window, C2 with it. **Neither V3 nor V4
is a corridor-transform — MEASURED at every banked window, the demand
side projection-conditional as always.**

**The verdict grammar applied (the distinction that matters):** both
variants **lose LESS than the parse grammar** — the measured capacity +1
at 9..14 (V3) and 12..14 (V4), the deficit ≤ 1 smaller at every banked
window. That is the **mechanism-candidate verdict, NOT a win** (Run 910's
mint definition; Pose C's verdict grammar: losing less is not winning).
The trend's linearity is the reason: a level lift on a 1/2-slope line
cannot hold an accelerating demand.

### 6.2 The depth column (the co-measured second column, vs the rung 2)

| n | V3 max depth | V3 depth≥2 cells | V4 max depth | V4 depth≥2 cells |
|---|---|---|---|---|
| 5..8 | 0 | 0 | 0 | 0 |
| 9 | 0 | 0 | 1 | 0 |
| 10 | 0 | 0 | **2** | **1** |
| 11 | 0 | 0 | **2** | **2** |
| 12 | 0 | 0 | **2** | **4** |
| 13 | 0 | 0 | **2** | **8** |
| 14 | 1 | 0 | **2** | **17** |

- **V3's completion SPANS ITS UNITS: the rung 2 NEVER held** — max depth 0
  through 13, 1 at 14, 0 depth-2 cells anywhere. The Run 905 refuter fires
  on the depth axis: **V3 FAILED**, and the failure's location is the
  finding — the exact-fit completion's forced resolution consumes the
  multi material into contrast (the truncation knob spent the depth on
  the cap: V3 bought +1 range with the depth column, and the ledger shows
  the price).
- **V4's rung 2 HELD from onset n = 10 at every measured width** (max
  depth exactly 2, width-invariant — the Run 938 depth-column pattern,
  onset 10 vs the parse grammar's 17: the single-var knob moved the
  depth onset DOWN seven widths). 32 depth-2 cells total. **Run 927's two
  checkable conditions HOLD, measured, on the 10 cells with |multis| ≤
  14**: capacity 2 = depth, bridged 0 — capacity ≥ 2 AND unbridged. The
  other 22 (|multis| up to 37) have **capacity ≥ 2 measured** (the
  gap-2 component is itself a sub-family with gap 2) with the exact
  capacity/bridged UNPRICED — the enumeration skip, REPORTED, never
  guessed.
- **Run 938's one-carrier survivor law does NOT transfer to V4**: 10 of
  the 32 depth-2 cells split the surplus across TWO components (the
  [1,1] shape) — on the parse grammar the law held 7,297/7,297. The
  criterion's pair form (depth ≥ 2) was chosen in §R1.4 precisely because
  it is invariant under the decomposition's distribution — the rung's
  holding does not depend on the one-carrier law, and here it is the
  pair form that carries the verdict (the equivalence reading would have
  mis-scored these cells).
- **Run 939's trade-off clause TRANSFERS to V4 (measured)**: 0 of the 32
  depth-2 cells sit at the ceiling (their nu 6..9 vs k_V 8..13) — no
  variant carrier composes ceiling-tier nu with depth ≥ 2, the same wall
  height as the parse grammar's 0-of-7,297.

**The depth verdicts:** V4 is the first measured object in the program
whose completion does not span its units at the rung — a
**depth-holding mechanism-candidate** (priced: measured 10..14 only,
doubly priced per §R0 — the depth side exact only at the census's
extent). V3 is a measured depth-side FAILURE. Neither is a
region-corridor-transform: the capacity clause fails at every banked
window, and C2's either-curve discipline decides the pair alone.

---

## §7 THE KILLING-EVIDENCE SPOT-CHECK (the Run 882/877 receipt shape at the best carrier of the widest measured width)

The receipts through each variant's OWN f, with the transcribed killing
machinery anchored byte-equal FIRST (§1.2); s = floor((k_V(14)−1)/2) = 6
for both; the brute family = sum C(14, k ≤ 6) = 6,476 cubes
(carrier-independent, the banked family shape):

| receipt | V3 `11111100100000` | V4 `11011100010010` |
|---|---|---|
| f (the variant's own) | 1 | 1 |
| profile | nu 14 = s1 14 + H 0 (pure singleton) | nu 13 = s1 12 + H 1 |
| the keying: 2s+1 ≤ k_V | 13 ≤ 14 HOLDS | 13 ≤ 13 HOLDS (headroom 0, full attainment) |
| the singles realized | YES (14/14) | YES (12/12) |
| the packing realized + pairwise disjoint | YES (vacuous: H = 0) | YES (1 mask) |
| tau_split EXACT | 14 (wit = all 14 positions) | 13 (wit 13) |
| tau B&B == tau_split | 14 = 14 | 13 = 13 |
| min_hit = min(tau, s+1) | 7 ≥ 7 TIGHT | 7 ≥ 7 TIGHT |
| brute over the minimal diffs | **None** / 6,476 cubes | **None** / 6,476 cubes |
| the gate instrument | 20 gates (wit 14) / **0 within s** | 18 gates (wit 13) / **0 within s** |
| **NO-SIDE** | **HOLDS** | **HOLDS** |

**Does the variant's hardness actually hold at s = 6? YES, measured** —
the toy-tier killing receipt shape (min_hit ≥ s+1; brute None over the
full enumerated family; 0 gate-certifying cubes within s) lands on both
variants' best carriers, through the variants' own f. HONEST SCOPE: this
is the receipt shape at toy scale through Python ground truth — the
kernel certification of these two certificates is STAGED, never fired
(queued behind the parse-form cascade; no lean.exe co-residency at any
point of this pass).

---

## §8 THE HONEST SCOPE (the simulator-side validity chain, stated)

1. **The engines are the operator's own.** The variant f is the operator's
   Part E engine (Run 982's `parse_variant`/`f_variant`/
   `f_variant_exact`), transcribed verbatim. Run 982's reproduction
   validated the engine at the parse grammar; the K0 anchor re-asserted
   byte-exact at 5..14 here (accepted counts, |I| histograms, maxI vs
   q61). The variant engines' validity rests on the same operator + the
   variant rules — **SIMULATOR-SIDE**.
2. **The instruments are the banked instruments.** comp_scan / mult_pack /
   tau_hitting + the killing machinery transcribed verbatim, anchored
   byte-equal at the Run 982 anchor set and the Run 882/917 killing
   receipts BEFORE any census number; the vectorized workhorse asserted
   == comp_scan verbatim on a per-width sample (0 mismatches at every
   width); 0 tau budget-skips; the heavy packing path never fired.
3. **The reproduction gate.** The census's accepted counts + maxI +
   margins byte-match the banked SIMULATED rows at 6..14 (ALL GREEN)
   before the census ran — REPRODUCTION BEFORE CENSUS, the Run 932 rule's
   shape. The cap-break verification is the census's own |I| output, not
   a quoted field.
4. **What is NOT done here.** NO Lean builds — the kernel certification
   of the variant carriers' certificates (the two n = 14 best carriers
   are the natural first candidates) QUEUES behind the parse-form
   cascade. The variant-side conservation laws (the drop law, the enter
   law — Run 982's, validated at the parse grammar) are measured-adjacent
   only here (the route decomposition of §5); their variant-side
   verification is the next validity leg. Widths 5..14 only — the scaled
   widths (15+) are the queue's next leg, the ftab budget allowing.
5. **The grades.** The capacity curves are MEASURED, exact at 5..14. The
   demand is a CLASSIFIED PROJECTION (floors at 12/14) — every corridor
   verdict PROJECTION-CONDITIONAL, never averaged with the capacity
   side. The depth rung 2 is the criterion's DEFINITION — never quoted
   as data (META3's tripwire stands). The 22 unpriced cell capacities
   are REPORTED skips, never guesses.

---

## §9 WHAT POSE C SCORES NEXT

1. **The bridge-rule variant** (Run 940's knob #1, the completion-side
   intervention on the bridging relation — the graph's only clean,
   unconfounded do-edge into depth): the V3/V4 depth ledgers are the
   baseline it must beat (V4's rung-2 onset 10 is the bar; V3's
   depth-side failure is the cautionary shape — a cap-break that SPENDS
   the depth).
2. **Run 941's four design seeds** (list-decoding emit-candidates; the
   zig-zag algebra; the Slepian-Wolf split; the CSS nesting) — each
   evaluable in the simulator before any build, scored by the region
   criterion (the pair clauses + the settlement/legality checks first
   for the split/nested shapes).
3. **The V4 depth-2 population** (32 cells: 22 one-carrier gap-2 + 10
   two-carrier [1,1]) — the census's first rung-holding substrate and the
   design target's material; the 22 unpriced cell capacities are the
   cheapest next measurement (the exact capacity enumeration at
   |multis| ≤ 37 needs the budgeted form, not the 2^M walk).
4. **The scaled widths (15+)**: the capacity curves' linearity is exact
   at 5..14; the trend's implication prices beyond it and the census
   window extends as the ftab budget allows.
5. **The variant-side conservation laws** (the drop law + the enter law
   on the variant engines) — the operator's laws at the variant's own
   scope; §5's route decomposition is the measured hint that the
   contrast-entry structure differs under V4's pads.
6. **The kernel certification of the two n = 14 certificates** — staged,
   fire-ready, behind the parse-form cascade.

---

## The refuters (the frozen one honored; the pass's own)

1. **THE FROZEN REFUTER (Run 982's, verbatim — HONORED).** "The variant
   censuses run through the operator's forward engine with the banked
   f-equivalents; a capacity claimed from the simulator's cap-break ALONE
   is the SIMULATED GUESS, not the measured capacity; Run 905's law
   re-checked on the variant carriers." Honored by construction: the
   reproduction gate ran FIRST (ALL GREEN), every capacity number in this
   file is the per-carrier census's own output, and Run 905 is re-checked
   in §5 (the zero-leak landing + the pad-route re-key).
2. **The Run 905 refuter's variant-side form (the record's standing
   variant refuter, re-keyed in §5):** if the variants' carriers leaked
   NOTHING past their own caps, the variants would have FAILED as
   range-extenders. Measured: the carriers DO reach the cap (maxI = n at
   the break widths — the break is real), and nothing lands PAST the
   caps (the landing is AT the cap at every width) — the refuter's
   content transfers intact at the variant's own scope, and the pad-route
   finding (V3's dead, V4's alive) is the failure's-location datum the
   refuter's grammar asks for.
3. **The depth-side refuter (CF4, the either-curve discipline):** V3
   fails it (the rung never held — a scored loss, the failure's location
   banked); V4 holds it at the measured widths (priced 10..14, doubly
   priced beyond). Neither rescues the capacity clause; the pair fails
   as a pair at every banked window.
4. **The demand-side refuter (the honesty note, enforced):** the demand
   column is projection-quoted throughout (floors at 12/14); no corridor
   language anywhere treats it as a theorem.

---

## The honest boundary

No P=NP and no P!=NP claim of any kind. The census is about the TOYS
variant grammars (the operator's own V3/V4 knobs); s = 6 is a CONSTANT in
the spot-check; the filters remain filters; the kernel is the arbiter.
Every number above is a banked field (Run 982's knobs table + the
q73_operator_out.json fields; q61's census rows; Run 908's k ladder; Run
882/917's killing receipts; Run 901/886's demand rates; Run
927/937/938/939's depth machinery) or a fresh exact computation asserted
against one (script `scripts/poseb_variants.py`, log
`Temp\opencode\poseB_variants_20261208_232806.log`; the anchors ALL GREEN
before any census number; the reproduction gate ALL GREEN before the
census; 0 tau budget-skips; the sample cross-checks 0 mismatches at every
width). The variant censuses are SIMULATOR-SIDE — the validity chain is
stated in §8 and its edge (the kernel certification) is STAGED, not
green. Toy scale n ≤ 14; the demand side is a classified projection
throughout; the depth rung 2 is a definition. The 22 unpriced cell
capacities are reported skips. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). Prior cases:
Runs 882, 877, 901, 905, 908, 910, 912, 917, 921, 927, 929, 933, 937,
938, 939, 940, 941, 981, 982. This file adds: the variant carrier census
(V3/V4 at 5..14, per-carrier nu/tau/depth through the operator's forward
engine), the cap-break verification measured at the carrier level, the
capacity curves k_V3/k_V4 exact with the range comparison (the +1 level
lift over the parse range at 9..14 / 12..14 and the ceiling-line
exceedances at V3's odd widths), the contrastive-cap analog (V3's
sustained break, V4's oscillating transient), the pure-singleton break
carriers, the Run 905 re-check (the zero-leak landing + the pad-route
finding), the Pose C scoring (the cross table: both variants LOSE at
every banked window; the trend linear — the corridor NOT opened; the
mechanism-candidate verdicts only), the depth column vs the rung 2 (V3's
measured depth-side failure; V4's rung held from onset 10 with the
survivor law's non-transfer measured), and the killing-evidence
spot-check at the variant's own f (NO-SIDE HOLDS for both). Circle.
