# POSE C — THE SCORING SWEEP: THE 22 UNPRICED V4 CELL CAPACITIES, SCORED BY THE REGION-VALUED CRITERION
# (the directive Run 1018 row 2b, executed light: a document/arithmetic pass over BANKED data;
# zero builds, zero new sampling, zero census re-fire, no eraseDups; this file does NOT stamp
# TETHER_VPVNP_TRANSFER_RECORD.md; NO P=NP OR P!=NP CLAIM ANYWHERE — the kernel is the arbiter;
# the filters remain filters)

Written 2026-12-09. Every number below is a banked field or a definition over banked fields,
traceable to the file named in its row. The criterion consumed VERBATIM:
watson_poseC_criterion.md (§1/§3/§5) + watson_poseC_region.md (§R0–§R4 — the PAIR
(capacity, depth), the rung-2 depth requirement, the legality check as a scoring
precondition, the grades never averaged).

---

## THE FIVE-LINE HEADER

```
DECIDES:     THE SWEEP'S OWN OUTCOME — if any of the 22 unpriced cells' scored pairs
             (capacity, depth) reaches a margin no banked row already covers, isolate it
             as MECHANISM-CANDIDATE ONLY (the Run 983/984 precedent: a fired success
             metric banks mechanism-candidates and NO corridor-transform); if none does,
             the corridor's standing verdicts stand UNMOVED (Run 984: the gate stays
             shut, V3/V4 mechanism-candidates only; Run 1001: no engine defeats the
             bridges). Score FIRST, conclude SECOND; both branches bank the same table.
HOURS:       ~0.5 — one census JSON read + one ledger/carrier join + the wrap and
             falsifier files read; zero builds, zero f-evals, zero new sampling. The
             scoring cost is O(1) per cell over data already on disk (§R4's point: the
             amendment adds the SCORING of the pair, not the measurement).
PRIOR CASE:  Run 984 (watson_q31_wrap.md §4.2 P-7 — the corridor's first measured
             verdict and the PARENT ROW of all 22 cells: "32 depth-2 cells; 10 priced
             EXACTLY at capacity 2 = depth, bridged 0 — Run 927's two conditions hold;
             22 via the gap-2 component"); Run 983 (the mechanism-candidate/no-
             corridor-transform precedent); the region amendment (Runs 944/946 — the
             instrument); Run 1001 (P-8 — no engine defeats the bridges; the three
             design constraints); Run 939 (the trade-off clause); Runs 991/995 (the
             >=5-mask lemma, the assembly lemma, the OPEN "why not 3" offset leg);
             A-F2 (watson_q31_falsifiers.md §9 — the re-keyed F2, whose standing
             UNMEASURED V4 seam-class k-1 tier is a DIFFERENT object, reconciled below).
ANALOGUE:    THE RACE COMMITTEE RE-PHOTOGRAPHING THE FINISH LINE — same two cameras
             (the both-columns census, §R4), the runners already banked; completing
             the photo set of 22 previously unphotographed finishers changes no race
             result. It completes the record and — if a photo surprised — would bank
             the surprise as a mechanism datum, never as a new finish line.
LIMIT:       A DOCUMENT PASS — the cost stays flat in the cell count (one join, already
             banked); the grades are never averaged (R0); the demand side is quoted as
             a classified projection throughout (Run 901's word); the depth rung 2 is
             a DEFINITION keyed to the recipe target (§R1.4), quoted never as data;
             every corridor verdict stays PROJECTION-CONDITIONAL. No P=NP OR P!=NP
             CLAIM anywhere — the sweep scores TRANSFORMATIONS INSIDE THE FILTERS.
```

Provenance note, stated honestly: the directive cites "Run 1018 row 2b" as the author's
instruction; no Run 1018 entry exists in the banked record files on this disk (the wrap
and falsifier files are the Run 1015-era bank). The directive is consumed AS GIVEN; every
number below is traceable to a banked file regardless, so the sweep's arithmetic does not
depend on the unbanked citation.

---

## 1. THE INVENTORY (the unpriced cells, enumerated exactly)

**Source of the 22:** watson_q31_wrap.md §4.2 P-7 (Run 984), verbatim: "V4's rung-2 held
from onset n = 10 at every measured width (32 depth-2 cells; 10 priced EXACTLY at
capacity 2 = depth, bridged 0 — Run 927's two conditions hold; 22 via the gap-2
component)."

**On-disk reconciliation (the count):** poseb_variants_out.json (Run 983/984's census),
V4-single-var: depth-2 cells per width 5..14 = 0/0/0/0/0/1/2/4/8/17 — total **32**. Of
these, the depth_column lists exactly **10** priced cells (comp_gaps [1,1], capacity 2,
bridged 0 — the Run 927 two-condition cells; Run 984's pricing). The remaining
**22** cells all carry comp_gaps **[2]** (ONE gap-2 component carrying the whole surplus)
with the ledger's capacity/bridged fields **null** — Run 984's unpriced cells.
**THE COUNT ON DISK IS EXACTLY 22 — matches the directive; no reconciliation gap.**

One-line reconciliation against the record's OTHER unmeasured V4 item: the wrap/record
names a second unmeasured V4 object — "the V4 seam-class k-1 tier" (§7 item 1; the
A-F2 standing cell, Run 995's original mark). That is a DIFFERENT object (the nu = k-1
SEAM tier, unmeasured); the sweep's 22 are the gap-2 depth cells of the depth column.
No conflict: two distinct unmeasured items, one of which (the 22) this sweep prices.

**The cells (width n, packing capacity k = nu, depth rung, population count):**

| width n | packing k (= nu) | certified range R_cell = floor((k-1)/2) | depth rung | population | anatomy (identical across all 22) |
|---|---|---|---|---|---|
| 11 | 6 | 2 | 2 | 1 | tau = 8, s1 = 2, H = 4, I = 2, comp_gaps [2]; depth = tau - nu = 2 (ID-3); one gap-2 component carries the whole surplus |
| 12 | 6 | 2 | 2 | 3 | same anatomy |
| 13 | 6 | 2 | 2 | 6 | same anatomy |
| 14 | 6 | 2 | 2 | 12 | same anatomy |
| **total** | | | | **22** | |

Cell ids are the ledger keys (width, carrier value v): n=11: v=1408; n=12:
v=2816/2817/2818; n=13: v=5632..5637; n=14: v=11264..11275 (poseb_variants_out.json,
census + ledger, V4-single-var).

---

## 2. THE SCORING TABLE (one row per cell; the PAIR + the legality, full stop — R0)

Scoring form, per the criterion verbatim:

- **The legality check FIRST (§R2/§R4 §5.0):** V4 is a SINGLE-OPERATION transform —
  one knob of the operator's engine (q73_operator_out.json knobs: V4-single-var, one
  flag `two_vars: false`; one operator, no split, no nesting). §R3's reduction applies:
  no nesting condition Lambda_T exists, the settlement check has no object, and the
  pair degenerates to one census with two columns. **Legality = PASS at every cell
  (vacuously — nothing to nest or settle, and the check is recorded as run).**
  NO cell is ILLEGIBLE-AT-Lambda: a legality failure requires a composition, and there
  is none. (Had V4 been of the nested/split shape, a failing check would have scored
  the row ILLEGIBLE-AT-Lambda, not low — the criterion's own word.)
- **The capacity coordinate AT THE CELL:** the cell's measured packing k = nu = 6
  (poseb census/carriers), read through the criterion's own certified-range function:
  R_cell = floor((k-1)/2) = 2. Scored against the parse theorem ceiling floor(n/2) - 1
  (Run 908): BELOW at every width — 2 vs 4 at n=11, 2 vs 5 at n=12, 2 vs 5 at n=13,
  2 vs 6 at n=14. NO TIE, NO BEAT at any of the 22 cells (ties noted as ties, never as
  beats — and there are none here; the width-level ties of Run 984 live at the SUP
  carriers, not in this population). H1's cap refuter quiet: nu = 6 <= n-1 at every
  cell. H2's standing refuter quiet: no certified range exceeds the linear bound.
- **The demand coordinate** (projection-quoted, Run 901's word): the cells touch the
  banked demand windows at n=12 (demand 55, FLOOR-LB) and n=14 (demand 65, FLOOR-LB):
  per-cell deficit 53 and 63 (the banked width-level deficits 50/59, P-7, each <= 1
  smaller — the SUP carriers carry the width's whole capacity). n=11/13 are not banked
  demand windows on the record's five-window table {7, 8, 10, 12, 14}; priced as such.
- **The depth coordinate:** rung 2 attained at EVERY cell (ledger depth = 2,
  comp_gaps [2], Run 937's verified decomposition; measured, exact at the census
  extent widths 5..14) — the rung-2 requirement HELD. Within this subpopulation Run
  938's one-carrier shape holds (one component carrying the whole surplus); it was the
  10 priced [1,1] cells that broke the survivor-law transfer (P-3), not these 22.
- **The trade-off clause (Run 939, transferring per P-3) as a standing constraint:**
  all 22 cells sit BELOW the variant's own ceiling tier (nu = 6 vs kV = 9/11/13/13 at
  n = 11/12/13/14 — zero of the 32 depth-2 cells at the ceiling). F1 quiet: no cell
  has nu = k_G AND d >= 2.
- **The three design constraints (Run 1001, verbatim: act on the consumption rule not
  the frames / never re-key the state / don't buy the depth with the packing supply)
  applied as standing constraints on any candidate reading:** the only mechanism-
  candidate reading these cells admit is the consumption-rule lever (the Run 990
  (1,1)-channel class acting on the completion's bridging at a fixed carrier); no
  reading that re-keys the state or spends packing supply is admitted, and none is
  needed — the cells' depth rides the gap-2 component at unchanged packing (nu = 6,
  tau = 8, the same anatomy at every width; the one n=14 priced cell with more supply,
  v=10944, tau=11, nu=9, is a [1,1] cell, not a gap-2 cell).
- **Run 905 re-checked on the depth axis (CF4's standing instrument):** the cells are
  zero-leak landings at the variant's own cap (zero_leak V4: lands_at_cap true,
  leak false at every width 7..14) — the completion re-asserts the transform's loss;
  the surplus persists at exactly the rung the trade-off clause permits.

| cell id | n | k=nu | R_cell vs ceiling floor(n/2)-1 | demand at touched window | depth rung | legality | region-verdict (the PAIR) | falsifier id | evidence file |
|---|---|---|---|---|---|---|---|---|---|
| V4/n=11/v=1408 | 11 | 6 | 2 vs 4 — BELOW by 2 | not a banked window (5-window table) | 2 — rung HELD | PASS (single-operation, §R3) | (2, 2): capacity below the ceiling, depth holds the rung — the pair FAILS as a pair on the capacity coordinate; mechanism-datum only | P-7 (Run 984); F1 quiet; F6 guards the cap reading; H2 quiet | poseb_variants_out.json |
| V4/n=12/v=2816 | 12 | 6 | 2 vs 5 — BELOW by 3 | 55 (FLOOR-LB) — deficit 53 | 2 — rung HELD | PASS | (2, 2): same shape — pair fails on capacity | P-7; CF4's either-curve discipline | poseb_variants_out.json |
| V4/n=12/v=2817 | 12 | 6 | 2 vs 5 — BELOW by 3 | 55 — deficit 53 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=12/v=2818 | 12 | 6 | 2 vs 5 — BELOW by 3 | 55 — deficit 53 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=13/v=5632 | 13 | 6 | 2 vs 5 — BELOW by 3 | not a banked window | 2 — HELD | PASS | (2, 2): same shape | P-7; F1 quiet | poseb_variants_out.json |
| V4/n=13/v=5633 | 13 | 6 | 2 vs 5 — BELOW by 3 | not a banked window | 2 — HELD | PASS | (2, 2): same shape | P-7; F1 quiet | poseb_variants_out.json |
| V4/n=13/v=5634 | 13 | 6 | 2 vs 5 — BELOW by 3 | not a banked window | 2 — HELD | PASS | (2, 2): same shape | P-7; F1 quiet | poseb_variants_out.json |
| V4/n=13/v=5635 | 13 | 6 | 2 vs 5 — BELOW by 3 | not a banked window | 2 — HELD | PASS | (2, 2): same shape | P-7; F1 quiet | poseb_variants_out.json |
| V4/n=13/v=5636 | 13 | 6 | 2 vs 5 — BELOW by 3 | not a banked window | 2 — HELD | PASS | (2, 2): same shape | P-7; F1 quiet | poseb_variants_out.json |
| V4/n=13/v=5637 | 13 | 6 | 2 vs 5 — BELOW by 3 | not a banked window | 2 — HELD | PASS | (2, 2): same shape | P-7; F1 quiet | poseb_variants_out.json |
| V4/n=14/v=11264 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 (FLOOR-LB) — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11265 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11266 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11267 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11268 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11269 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11270 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11271 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11272 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11273 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11274 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |
| V4/n=14/v=11275 | 14 | 6 | 2 vs 6 — BELOW by 4 | 65 — deficit 63 | 2 — HELD | PASS | (2, 2): same shape | P-7; CF4 | poseb_variants_out.json |

Bucket summary (the same table, one row per (width, k) bucket — populations 1/3/6/12,
total 22): every bucket's pair is (2, 2); every bucket's capacity coordinate is BELOW
the parse theorem ceiling; every bucket's depth coordinate HOLDS the rung; no
averaging anywhere (R0) — the verdict per bucket is the pair + the legality, full stop.

---

## 3. THE SWEEP'S HONEST VERDICT (scored first, concluded second)

**NO CELL MOVES A STANDING VERDICT. Checked explicitly:**

1. **Run 984 (the gate stays shut; V3/V4 mechanism-candidates only): UNMOVED.** The
   22 cells' capacity coordinate is BELOW the parse theorem ceiling at all four widths
   (2 vs 4/5/5/6 — never a tie, never a beat). Run 984's level-lift (+1) and its
   ceiling ties live at the width's SUP carriers (kV = 9/11/13/13 -> capacityV
   4/5/6/6; ties at 7/8/9/11/12/14, +1 at 13 — the banked scoring rows), NOT in this
   population. The demand side loses at every touched banked window (deficits 53/63
   per cell at n=12/14; the banked width-level deficits 50/59; projection-quoted).
   V4's corridor verdict is unchanged: MECHANISM-CANDIDATE ONLY.
2. **Run 1001 (no engine defeats the bridges): UNTOUCHED.** No mix engine is involved;
   the sweep re-read q76b_mix_out.json's scoring as the check: V-mix ties the parse
   theorem ceiling at 16 (vs_ceiling 0) and never beats it; xmix rides the parse
   ladder exactly; pmix loses k -1..-2 — the adjudicated sentence's corridor verdict
   REMAINS NO (the gate stays shut).
3. **The depth side of the verdict grammar: STRENGTHENED, not moved.** The 22 cells
   deepen V4's rung-2 evidence (the rung held from onset n=10 now priced across the
   gap-2 kind, 22 cells, comp_gaps [2], one component carrying the whole surplus) —
   a mechanism-datum under Run 984's own bar ("the bar the corridor must beat: the
   onset-10 rung"), banked per the Run 983/984 precedent. The trade-off clause holds
   at every cell (0 of 32 at the ceiling; F1 quiet); Run 905's zero-exceptions law
   re-asserts on the depth axis (zero-leak landings at the variant's own cap).

**THE ONE BY-PRODUCT, ISOLATED (MECHANISM-CANDIDATE ONLY — no verdict moved):**
the n=11 cell (v=1408) sits at kV - nu = 9 - 6 = **3** below V4's OWN ceiling while
carrying a gap-2 component — an offset-3 instance where the assembly lemma's banked
minimum observed offset is 4 (Run 995/Run 1000: "the parse-side offset exactly 4,
tight, unique attainer at n = 19") and the proof that the offset is exactly 4 — WHY
NOT 3 — is MARK: OPEN. Banked as a PRICED OBSERVATION feeding the open leg, NOT a
falsifier firing: the assembly lemma's registered falsifier is the OPERATOR-SIDE
assembly attempt (F3 — Q73's operator simulating the q=3 assembly SUCCEEDING at a
packing within 3 units of the grammar's ceiling), not a census cell, and Run 1000's
scope note prices the lemma's tested population as assembly events (the variants
produced NO assembly events — the V-side evidence is empty, not contradictory). F6
guards the reading: any reading that predicts the cap is signature-fixed is a
mis-reading. The falsifier that would kill or confirm the >=4 reading: F3, unchanged —
and the n=11 census datum pre-loads exactly that instrument's target region (packing
within 3 units of the ceiling). If a future operator-side assembly LANDS such a
component, the lemma's offset leg re-keys (dated amendment, Run 892's pattern); the
corridor verdicts move nothing — mechanism data bank, no corridor-transform.

---

## 4. THE WRAP ROW (drafted for the posts' open-frontier feed and the wrap's
## what-remains, priced side — the four-column shape, Run 922's discipline)

| claim | falsifier | instrument | re-opener |
|---|---|---|---|
| P-7s (the sweep, the Run 1018-row-2b directive): the 22 unpriced V4 gap-2 depth cells are PRICED by the region-valued criterion — the pairs (2, 2) at all 22 (capacity coordinate 2, below the parse theorem ceiling at every width, demand lost at every touched banked window with deficits 53/63, projection-quoted; depth coordinate 2, the rung HELD, one gap-2 component carrying the whole surplus); legality PASS at every cell (V4 single-operation, §R3's reduction; no ILLEGIBLE-AT-Lambda row); NO standing verdict moved (Run 984 and Run 1001 stand); the n=11 offset-3 gap-2 census datum banked MECHANISM-CANDIDATE ONLY | F3 (the operator-side q=3 assembly succeeding at a packing within 3 units of the grammar's ceiling — the instrument the offset-3 datum pre-loads); F1 quiet (0 of 32 at the ceiling); F6 guarding the cap reading; H2's standing refuter quiet at every scored cell; P-7's standing form (a variant census contradicting the measured curves) | the both-columns census ALREADY ON DISK (poseb_variants_out.json: census + ledger + depth_column + scoring; §R4's point — the instrument already produces both columns); no new instrument built | the V4 seam-class k-1 tier (A-F2) remains the standing UNMEASURED cell of the derivation's weakest leg; the q=3 operator-side assembly attempt (Run 1000's cheaper path) re-opens the offset leg — a landing banks the mechanism and moves no corridor verdict; the demand-side re-key (CF1/Q68) re-prices, never re-locates |

The what-remains priced-side sentence (draft): *the sweep is done — 22/22 unpriced V4
cell capacities priced, the pairs (2, 2) at every cell, the corridor verdicts standing;
what remains on the priced side is the V4 seam-class k-1 tier (A-F2), the assembly
lemma's exact-4 offset proof (why not 3 — now carrying one offset-3 census datum,
mechanism-candidate only), and the q=3 densification path.*

---

## THE HONEST BOUNDARY

No P=NP and no P!=NP claim of any kind. The sweep is a SCORING pass inside the landed
verification structure: the filters remain filters; the kernel is the arbiter. Zero
builds, zero new sampling, zero census re-fire, no eraseDups; the only compute is
reading banked JSONs and one join. The demand side is quoted as a classified
projection throughout (Run 901's word, enforced); the depth rung 2 is a definition
keyed to the banked recipe target (§R1.4), never quoted as data (META3's trip);
the grades are never averaged and no pair is averaged (R0); the legality check ran
first and passed vacuously for the single-operation shape. The 22 cells are exact at
the census's extent (widths 5..14, V4's population 7..4,558 carriers per width) and
priced beyond it. The directive's Run 1018 row 2b is consumed as given (no Run 1018
entry on disk — stated in the header); no banked number depends on it. This file does
NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). Prior cases:
Runs 908, 901, 905, 922, 927, 937, 938, 939, 941, 944, 946, 983, 984, 990, 991, 995,
1000, 1001, 1004. This file adds: the 22 unpriced V4 cell capacities inventoried
(count reconciled exactly 22 on disk), the per-cell region-valued scoring table (the
pair + legality + falsifier id per cell, no scalars), the sweep's honest verdict (no
verdict mover; one by-product isolated as mechanism-candidate only), and the wrap row
in the four-column shape. Circle.
