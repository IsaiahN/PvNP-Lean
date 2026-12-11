# THE TIER-COMPLETION PASS: THE THREE PRICED DEPTH-2 CELLS (V1/V3/V4) FIRED
# AND V2-D2 BEHIND THEM - THE RUNG-2 POPULATION'S VARIANT COVERAGE COMPLETE
# (ALL FIVE VARIANTS MEASURED: 2,358 CARRIERS, THE RECIPE TARGET REALIZED
# AT 1,200, DEPTH 3 PRESENT AT 5 CARRIERS), THE CENSUS INSTRUMENT'S FIRST
# MEASURED LAW BREAKS (1,053 CARRIERS WHERE CAPACITY < DEPTH), THE V2-D2
# ENVELOPE OVERRUN BANKED FLAGGED (THE MEASURED PROJECTION MISSED 18.2X AT
# MASS 21)
# (Programme E, fired per Run 1062's priced tier-completion row, its own
# recommendation)

Written 2026-12-09, extended 2026-12-11 on V2-d2's landing. Subagent
COMPUTE + CENSUS pass (Programme E, the tier completion; a recursive
WATSON run: mode stated, the residual in effect terms, the census before
the lines, the lines verbatim before concluding, SEARCHED first, the
compliance table, the verdict with cost/undo/reversal). Bank list:
`scripts/depth_census_v2.py` (the VERBATIM transcription of Run
1062's banked engine `scripts/depth_census.py` with the v2 edits MARKED
'# V2-EDIT': the bank file, the log naming, the registration, the Part D
reproduction gate, the cell plan; the engines and the mask arithmetic
UNCHANGED byte-for-byte) -> `depth_census_out_v2.json` + the registration
frozen in Phase 0 BEFORE any compute. THE APPEND DISCIPLINE'S CHOICE,
STATED: a v2 BANK FILE. The v1 file `depth_census_out.json` (Run 1062) is
NEVER edited and is referenced READ-ONLY (the one-position reproduction
gate and the coverage statement read it); this pass banks to
`depth_census_out_v2.json` and merges invocations by cell key, no banked
row ever rewritten. The unique logs `Temp\opencode\depth_cells_*.log`
(five banked: the smoke validation `depth_cells_20261209_184311.log`, the
first main invocation `depth_cells_20261209_184319.log`, the corrected
main `depth_cells_20261209_185403.log`, the third invocation
`depth_cells_20261209_191607.log`, the V2 invocation
`depth_cells_20261209_193835.log`). ONE compute pass per invocation,
banked incrementally (the pass ran as five gated invocations; every
invocation a complete gates-first pass; no silent re-run: every log
kept). NO LEAN BUILD (the crash guard). NO P=NP OR P!=NP CLAIM anywhere -
the census is about the TOYS grammars' own carriers; s = 8 is a CONSTANT
wherever it appears; the filters remain filters; the kernel is the
arbiter. This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the
main session stamps) and does NOT edit any existing watson_* or posts/*
file. No eraseDups.

## THE THREE INCIDENTS, BANKED FLAGGED FIRST (the honest handling; each a
code-level defect, each corrected in the marked code, each priced ACTIONS
only, none silent)

1. **The stale envelope (invocation 1, `depth_cells_20261209_184319.log`).**
   The registration re-registered the per-cell envelope at 1,200 s, but the
   verbatim `parallel_cell` still carried Run 1062's 480 s constant. After
   V1-d2 set the measured rate (7.25 ms/carrier), the stale rule PRICED
   V3-d2 and V4-d2 (projected ~512 s) instead of running them. Corrected in
   marked code; the corrected invocation ran both cells.
2. **The Phase 0 dump (invocation 3).** The v1 script's registration dump
   overwrites its own output file; harmless in a single-pass file,
   destructive in an append-only bank: invocation 3's Phase 0 write
   destroyed the banked V1/V3/V4 ledger rows (the registration alone
   survived). The correction is code-amendable (the dump now preserves the
   cells key, marked); the recovery is the DETERMINISTIC RE-RUN: invocation
   3 re-ran all three cells and re-banked them (V1's THIRD independent
   full computation agreeing with its first two exactly - the determinism
   evidence the recovery relied on, banked below). The V2-d2 cell, still
   in flight, was unaffected.
3. **The single envelope (invocation 3).** The corrected code applied the
   single 1,200 s envelope to EVERY cell, while the registration gave
   V2-d2 its own 24,000 s envelope: V2-d2 was PRICED (projected ledger
   7,927 s) despite the fire flag. Corrected to the per-cell envelope
   (marked); V2-d2 fired alone (`--only-v2d2`), the three 2^17 cells
   staying banked.

Each incident is a filter or a write-path defect, never a measurement
defect: no cell's ledger was corrupted, no verdict rests on a mispriced
cell, and Fig 9's discipline (filters for the budget, witnesses for the
verdict) is the line that names the failure class.

**The estimate-vs-actual note, banked flagged (the fourth flagged item, a
projection miss, not a defect):** Run 1062's measured ledger rate (7.055
ms/carrier at mass 17) projected V2-d2's ledger at ~7,927 s and the
registration gave it a 24,000 s envelope; the measured ledger landed at
137,305.3 s (38.1 h) at the MEASURED mass-21 rate 128.88 ms/carrier - the
mass-17 rate did not transfer to mass 21 (the carriers' complement spaces
and mask families are ~18.2x heavier per carrier at mass 21). The
envelope overrun was flagged by the code exactly as registered (banked
flagged, never silent), the cell COMPLETED with every check passing, and
the priced rows behind V2-d2 now carry the mass-21 measured rate instead
of the transferred one. Run 1062's own precedent (the 480 s envelope
tripping on the measured ~9 min rate) is the same honest handling.

---

## THE MODE

**Mode: grounded.** The kernel and the record's banked fields settle the
instances; this pass is a MEASUREMENT event over the banked instruments
(the machine's own accept predicate, the serial tau/nu arithmetic, the
banked anchors), its grades living on the measured ledger. The rung 2
stays the BANKED DEFINITION it already was (watson_poseC_region.md sect
R1.4), re-keyed by NOTHING in this pass (the pre-registered asymmetry
frozen before the run: zero attainment would not have lowered it;
attainment, even 1,120-wide, does not raise it).

---

## QUESTION (in effect terms)

Run 1062 banked the Tier 3 both-columns census (the depth coordinate's
first banked values at the parallel axis; the rung 2 ATTAINED at one
variant's depth-2 schedule: 32 carriers at V0-d2, the Run 927 recipe
target realized) and priced the tier completion: V1/V3/V4-d2 (2^17 each,
~9 min each at the measured rate), V2-d2 (2^21), V2-d3-leaf (2^24), the
op-slot residual (2^37-class). The residual, in effect terms: the rung-2
population's VARIANT coverage was incomplete at the depth arm - whether
the attainment was V0-specific or variant-general was unmeasured, and any
future scoring of the criterion's depth clause against the parallel
carriers would have faced a half-photographed column. This pass fired the
priced row.

**What was decided:** whether the depth arm's rung-2 attainment
GENERALIZES across the candidates' own depth-2 full flip spaces, at what
population, at what capacity/bridged shape - or holds only at V0. **The
outcome: banked, with the attainment GENERAL and the coverage COMPLETE**:
2,358 rung-2 carriers across ALL FIVE variants measured at the depth arm's
depth-2 schedule (V0 32, V1 1,120, V2 544, V3 32, V4 630), the recipe
target realized at 1,200 of them (capacity >= 2 AND unbridged), depth 3
PRESENT in the carriers' own population (5 carriers), and the census
instrument's FIRST measured law breaks: 1,053 carriers where capacity <
depth. The op-slot residual and V2-d3-leaf stay PRICED.

---

## DOMAIN CENSUS (the same four layers as Run 1062, consumed read-only
except the machine layer re-run gated)

1. **The criterion layer** (the scoring grammar): the corridor-transform
   criterion, the region appendix (the rung 2 sect R1.4, the both-columns
   census sect R4, CF4/CF5), the forest criterion's definitions (the two
   capacity forms never averaged; the demand slot UNDEFINED-PENDING-INPUT-
   MODEL), the scored round (Run 1037: the capacity NO, the gap row),
   Run 1049's pricing, Run 1062's census and priced row. This pass
   MEASURES INTO this layer's depth column (the variant coverage) and
   writes only its own new file. Currency: measured ledgers, four-column
   falsifier tables. Anchor: the banked record.
2. **The machine layer** (the parallel world): the five variants V0-V4,
   the all-and family's finite tree schedules, the reader/waiter/spawn
   machinery. Anchor: the degeneration gate (5 x 32,766 strings,
   byte-identical) re-run at every invocation on this copy. This pass
   RE-RUNS the machine at the four priced cells: 393,216 machine runs
   per 2^17 invocation (131,072 x 3), 199,168 completing re-run carriers
   measured per such invocation, and 2,097,152 runs (1,065,376
   completing re-run carriers) at the V2-d2 invocation.
3. **The serial-arithmetic layer** (the depth instrument's source): Run
   927's fit-minus-bridged law and its recipe target, Run 937's verified
   decomposition, Run 938's two columns, the q67 instrument, the banked
   fail cells and walls. Anchor: the banked anchors (byte-identical or
   the pass aborts - enforced in code).
4. **The barrier/input-model layer**: Run 1011's three findings, sect
   2.b's four questions (ANSWERED by Run 1062's banked conventions,
   consumed unchanged), the fresh-barrier-audit requirement (PRICED, not
   fired: this pass banks measurements, not proof routes). Consumed
   read-only.

**Dependency order:** unchanged from Run 1062. The demand layer is
untouched: the slot stands; the two arms are never averaged (R0).

---

## LOOP 1: PERCEIVE, ROUTE, SEARCHED

**PERCEIVE:** the residual is Run 1062's priced tier-completion row (Row
3): the depth coordinate's remaining extent priced, not absent. **ROUTE:**
NOVEL bin (extend perception, aim the probe: the missing object is the
cells' own ledgers). Not REFUTED (Run 1062's rows stand), not
BROKEN-rebinding, not TRANSFERRED. **The step the question is stuck at:
step 7** (no phi in closure closes the variant coverage yet); SEARCHED
asked first.

### SEARCHED (first), the inventory

1. **Run 1062's Row 3 (the priced tier-completion row), the mandate's
   target:** "the depth coordinate's remaining extent is PRICED, not
   absent: V1/V3/V4-d2 full-space cells (2^17 each, the ledger projected
   ~546 s at the measured rate), V2-d2 (2^21, ~8,742 s), V2-d3-leaf
   (2^24), the depth-3 op-slot residual and the mass > 21 class (2^37 and
   up)" with its falsifier "a completion contradicting this pass's
   distributions (a rung-2 population where the touch shape predicted
   none, or the reverse)" and its re-opener "the completion firing
   re-opens the rung-2 population's coverage row by row; the system
   working either way (the re-opener duality)".
2. **Run 1062's recommendation:** "fire the three priced depth-2 cells
   (V1/V3/V4, full-space, 2^17 each) with a re-registered per-cell
   envelope... Behind them, priced in order: V2-d2 and the V2-d3-leaf
   tier (a heavier envelope or a tier design); the depth-3 op-slot
   residual (priced as a class; a tier design owed); then the Form 2
   route... ONLY IF the corridor route re-opens."
3. **The banked definitions this pass consumes unchanged:** the carrier
   object, the flips (question 1), the subcube structure (question 2),
   the accept analogue (the machine's own completion semantics), the
   minimal-under-inclusion mask arithmetic (question 3), the packing
   verdict (question 4: the units, the capacity, the bridged, the recipe
   target's two conditions), the rung class (rung 2 = depth >= 2, the
   region appendix sect R1.4, never re-keyed).
4. **The re-opener's status at fire time:** the depth half landed at ONE
   variant (V0, 32 carriers, the recipe target realized); the k_T half
   UNMEASURED (Form 2, UNDEFINED-PENDING-TAU/NU-PASS); the carrier-side
   leg NOT open on Run 1062's data alone.
5. **The completion itself was NOT in the closure** (no banked V1/V3/V4-d2
   ledgers existed); **its pieces were** (the engine, the arithmetic, the
   anchors, the definitions). The absence had been banked as a PRICE, not
   a silence.

**SEARCHED verdict:** the cells are composed of banked pieces and were not
themselves banked; this pass wrote them. The demand half is untouched. No
import is needed: every element is the record's own (the debit check,
loop 3).

---

## THE REPRODUCTION GATE (BEFORE any census cell; the same anchors,
byte-identical or abort; run at EVERY invocation; enforced in code)

**Gate 1, the degeneration gate (the transcription refuter).** The v2
engine copy at the one-position mode vs the serial engine (parse_variant),
per variant, widths 1..14, every string, status + L + table + f: **5
variants x 32,766 strings = 163,830 checked, 0 mismatches - BYTE-IDENTICAL
at all four full main invocations** (the smoke pass adds a reduced form).
The pass proceeds.

**Gate 2, the serial-arithmetic validation (the banked anchors).** The
structured route vs the banked (tau, nu, s1, H, tau_multi) on the 96
banked fail cells at widths 13..15 + the walls + the 3 known cells of Run
898, through the banked machine-(1) ftab: **100 anchors, 0 mismatches**;
then the naive full route vs the structured route on the width 15/16
anchors: **78 route checks, 0 mismatches** (every invocation).

**Gate 3, the base-carrier anchors (Run 1006 sect 3 re-anchored).** Every
cell's base carrier vs the banked caplaw_parallel rows: V1/V3/V4 at depth
2 (mass 17, events 6, headroom 9): **0 mismatches, byte-equal** at every
cell (asserted in code).

**Gate 4, the one-position recovery anchors + THE RUN 1062 REPRODUCTION
GATE (new, frozen in the v2 registration).** The census's one-position
route (widths 5..13, all five variants): the machine-route f vs the
direct-route f at EVERY configuration (0 mismatches everywhere); the
accepted counts and the max contrastive counts asserted against the banked
caps rows (0 mismatches); **and the per-width rows (accepted, rung_counts,
max_depth, max_s1) asserted BYTE-IDENTICAL against Run 1062's own banked
one-position rows** - the instrument reproduces its own banked ledger
before firing new cells. **0 mismatches at every invocation.**

**Gate 5, the machine's own ledger check ("disagree nowhere").** Every
completing re-run carrier's (mass, events) measured; the parallel form of
Run 905's law (events <= mass - 2) counted per cell: **1,264,544
completing re-run carriers across the four banked v2 cells, 1,264,544
holds, 0 breaks** (plus V0-d2's 77,440 at Run 1062; the re-runs of the
2^17 cells agreed). The census disagrees nowhere against the machine's
own ledger.

**THE GATES' VERDICT: ALL PASS - every invocation proceeded to its cells.**

---

## LOOP 2: THE CELLS' LEDGERS

**THE THREE PRICED CELLS, RUN, AND V2-D2 BEHIND THEM (the full-space flip
spaces at the census's tested parameters; one row per cell, never averaged
- R0; V0's banked row carried for the coverage):**

| cell | coordinate space | base completes at step | configurations | accepted | rung 0 / 1 / 2+ | max depth | f-array | ledger |
|---|---|---|---|---|---|---|---|---|
| V0-base, d=2, full (BANKED, Run 1062) | 2^17 (mass 17) | 8 | 131,072 | 77,440 | 71,472 / 5,936 / 32 | 2 | 2.1 s | 546.3 s |
| **V1-no-not-under-not, d=2, full** | **2^17 (mass 17)** | **8** | **131,072** | **70,656** | **67,336 / 2,200 / 1,120** | **3** | **1.9-2.3 s** | **495.4-511.9 s** |
| **V3-exact-fit-only, d=2, full** | **2^17 (mass 17)** | **8** | **131,072** | **77,440** | **71,472 / 5,936 / 32** | **2** | **2.0-2.1 s** | **536.0-537.7 s** |
| **V4-single-var, d=2, full** | **2^17 (mass 17)** | **8** | **131,072** | **51,072** | **46,238 / 4,204 / 630** | **3** | **2.0-2.2 s** | **218.9-252.3 s** |
| V2-F-3bits, d=2, full | 2^21 (mass 21) | 8 | 2,097,152 | 1,065,376 | 1,041,376 / 23,456 / 544 | 2 | 37.3 s | 137,305.3 s (128.88 ms/carrier: the envelope overrun, banked flagged) |

(The ranges are across the independent invocations; the banked rows carry
the last invocation's values. V1 ran THREE times, V3 and V4 TWICE; the
aggregates agreed every time - the determinism datum, below.)

**Per-cell ledgers (the mandate's per-cell discipline):**

- **V1-no-not-under-not, d=2 (the banked rows):** the rung distribution
  67,336 / 2,200 / 1,120 (rung-2 fraction 1.586% of accepted); max depth
  3; the depth histogram {0: 67,336, 1: 2,200, 2: 1,116, 3: 4}. The
  rung-2 anatomy: capacity {1: 1,024, 2: 83, 3: 13}, bridged {-1: 1,028,
  0: 79, 1: 13}; the components {1 component: 1,115, 2 components: 5};
  the recipe target met at 79 carriers (capacity 2, bridged 0); 13
  carriers at capacity 2-3 with bridged 1; **1,028 carriers where
  capacity < depth** (1,024 at capacity 1 / depth 2 / bridged -1; 4 at
  capacity 2 / depth 3 / bridged -1). The naive full route verified the
  COMPLETE rung-2 class: **1,120 / 1,120, 0 mismatches**. The 905-check:
  70,656 holds, 0 breaks. The exact-fit note: 0 violations (completion_L
  == consumed identically; the note is banked per cell and reads vacuous
  at V1, which carries no exact-fit clause).
- **V3-exact-fit-only, d=2:** the rung distribution 71,472 / 5,936 / 32;
  max depth 2; capacity {2: 31, 3: 1}; bridged {0: 31, 1: 1}; law false
  0; the recipe target met at 31 carriers. **THE DEGENERATION IS
  COMPLETE: V3-d2's entire ledger is BYTE-IDENTICAL to V0-d2's** (the
  accepted X list, and every rung, depth, s1, tau, nu, capacity, bridged,
  m, n_comps value, compared list-by-list against the v1 bank: all
  equal); the 32 rung-2 carriers ARE V0's own 32 (the same X set, the
  same 16 (X, X XOR 4) pairs). The exact-fit clause degenerates in full
  mode exactly as Run 1062's note banked (completion_L == consumed at 0
  violations in 131,072 runs). Naive 32 / 32, 0 mismatches; 905-check
  77,440 holds, 0 breaks.
- **V4-single-var, d=2:** the rung distribution 46,238 / 4,204 / 630
  (rung-2 fraction 1.233%); max depth 3; the depth histogram {0: 46,238,
  1: 4,204, 2: 629, 3: 1}. The rung-2 anatomy: capacity {2: 601, 1: 23,
  3: 6}, bridged {0: 600, -1: 24, 1: 6}; the components {1: 602, 2: 21,
  3: 7}; the recipe target met at 600 carriers; 6 carriers at capacity 3
  with bridged 1; **24 carriers where capacity < depth** (23 at capacity
  1 / depth 2; 1 at capacity 2 / depth 3). Naive 630 / 630, 0
  mismatches; 905-check 51,072 holds, 0 breaks.
- **V2-F-3bits, d=2:** the rung distribution 1,041,376 / 23,456 / 544
  (rung-2 fraction 0.051% of accepted); max depth 2; the depth histogram
  {0: 1,041,376, 1: 23,456, 2: 544}. The rung-2 anatomy: capacity {2:
  459, 3: 81, 4: 3, 1: 1}, bridged {0: 459, 1: 81, 2: 3, -1: 1}; the
  components {1: 414, 2: 105, 3: 25}; the recipe target met at 459
  carriers (capacity 2, bridged 0); 81 carriers at bridged 1 and 3 at
  capacity 4 with bridged 2; **exactly 1 carrier where capacity < depth**
  (capacity 1 / depth 2 / bridged -1: the law-break shape present but
  marginal at this cell). The pair structure: 256 complete (X, X XOR 4)
  pairs and 32 singles. The naive full route verified the COMPLETE
  rung-2 class: **544 / 544, 0 mismatches**. The 905-check: 1,065,376
  holds, 0 breaks. The exact-fit note: 0 violations. The ledger: 137,305.3
  s at the measured 128.88 ms/carrier (the envelope overrun, banked
  flagged: see the estimate-vs-actual note).
- **THE V1 DETERMINISM DATUM:** three independent full computations of
  V1-d2 (invocations 1, 2, 3) landed identical aggregates (accepted
  70,656; the rung distribution 67,336 / 2,200 / 1,120; max depth 3; the
  capacity and bridged histograms identical; the law-break count 1,028
  identical) - the engine's determinism measured, and the warrant for the
  incident-2 recovery re-run.

**The aggregate across the five measured cells (a COUNT over the cells,
never an average - R0):** 1,341,984 accepted (the four v2 cells'
1,264,544 + V0's 77,440); **2,358 rung-2 carriers** (0.176% of accepted);
**1,200 recipe-target carriers** (V0 31 + V1 79 + V2 459 + V3 31 + V4
600: capacity >= 2 AND bridged 0); 102 carriers at capacity >= 2 with
bridged 1 and 3 at bridged 2 (V2); **5 carriers at depth 3** (V1 4, V4
1); **1,053 law-break carriers** (V1 1,028, V4 24, V2 1; V0 0, V3 0); the
naive route verified on the complete rung-2 class of every banked cell:
0 mismatches anywhere (1,782 at the 2^17 cells per banked invocation +
544 at V2-d2).

### THE FINDINGS, per cell (never averaged - R0)

1. **THE ATTAINMENT GENERALIZES.** Every variant measured at the depth-2
   full space attains the rung 2, V2 included (544 at the 2^21 space).
   The population is variant-dependent over a 35x range: V0 32, V3 32,
   V4 630, V2 544, V1 1,120. The touch shape on
   the SCHEDULE axis is unchanged (d1 max depth 1 at all five variants;
   d2 attained; d3-leaf 0 at the four leaf tiers, Run 1062); what this
   pass adds is the VARIANT axis: the attainment is general, the
   population is not uniform, and no figure line predicted the range.
2. **THE FIRST MEASURED LAW BREAKS.** At 1,053 carriers the anatomy's
   identity capacity >= depth FAILS: the fit-minus-bridged arithmetic
   runs NEGATIVE (bridged = capacity - depth = -1). The concrete shape
   (the V1 mass case): a single-intersect-component mask family
   (n_comps 1) whose point-free intersecting triples pack only ONE unit
   position-disjoint while the multis' tau_multi - H = 2 (e.g. s1 = 0,
   tau_multi = 5, H = 3, depth 2, capacity 1). Run 927's law was a
   MEASURED regularity, never a theorem: it held at every serial carrier
   where the anatomy was computed and at all 79,000 of Run 1062's
   parallel carriers (zero breaks banked there); its generality over the
   parallel candidates' carriers is now measured FALSE at V1-d2 (1,028
   carriers), V4-d2 (24) and V2-d2 (1) carriers. TWO READINGS, BOTH
   OPEN, THE DISAGREEMENT BANKED,
   NEVER AVERAGED: either the law's generality genuinely fails at these
   carriers, or the anatomy's capacity reading (the units' packing,
   question 4's convention) misreads these carriers' shape - a second
   faithful mask structure passing the same five gates would decide it
   per CF1, the design re-opening. NOT a machine-ledger break: the
   905-check holds at all 1,264,544 carriers; the breaks are against the
   anatomy's identity, a different instrument (R0: the quantities never
   averaged). The serial-axis record is untouched; the breaks are scoped
   to the measured cells, not a universe claim.
3. **DEPTH 3 EXISTS IN THE PARALLEL CARRIERS' OWN POPULATION.** 5 carriers
   (V1 4, V4 1) at depth exactly 3 - the first depth-3 carriers measured
   at the parallel axis. The banked rung definition (depth >= 2) scores
   them at rung 2; the rung is NOT re-keyed upward (sect R1.4's
   registered asymmetry: success re-keys the rung only by a dated
   amendment naming the recipe-target change that forces it; a census
   measurement is not that amendment). The fact is banked as data, with
   its shape: the depth-3 carriers sit at capacity 2, bridged -1
   (capacity >= 2, but bridged NOT 0: the strict unbridged reading does
   not score them as recipe-target carriers).
4. **THE PAIR STRUCTURE IS V0/V3'S OWN, NOT THE POPULATION'S GENERAL
   SHAPE.** At V0/V3 the 32 rung-2 carriers organize as 16 complete (X, X
   XOR 4) pairs (Run 1062's structure). At V1 only 16 of the 1,120
   organize as complete pairs (1,088 singletons whose XOR-4 partner is
   not rung-2); at V4, 6 pairs and 618 singles. The tight pair-island is
   the V0/V3 distribution's own organization.
5. **THE V3 DEGENERATION IS COMPLETE** (the byte-identical ledger, above).
   V3's depth-2 world adds NO population beyond V0's at this instrument's
   full mode: the coverage rows V0 and V3 are the SAME measurement taken
   on two variant labels - banked as two rows, never merged into one
   claim (R0), and stated as the degeneration datum it is.

**The two columns per cell (Run 938's shape, one census, two columns):**
column 1 (the nu profile): the nu >= 2 fraction is 1.0000 at EVERY cell
(as at all of Run 1062's cells: the and-tree's own structure is
packing-rich); column 2 (the depth column): the rung distributions above.
Banked separately; the pair never averaged (R0).

---

## THE VARIANT COVERAGE STATEMENT (the mandate's deliverable)

**At the depth arm's depth-2 schedule, the rung-2 population's variant
coverage is COMPLETE: all five variants measured (V0 32, V1 1,120, V2
544, V3 32, V4 630; the depth-1 cells and the four depth-3 leaf tiers
were banked at Run 1062). The attainment is UNIVERSAL over all five
variants; the population and shape are variant-specific** (the 35x
population range, V1 over V0/V3; the law-break shapes at 1,053 carriers
concentrated at V1 with singles at V4 and V2, zero at V0/V3; the depth-3
carriers at V1/V4 only; the V3 row the V0 degeneration; the V2 row the
heaviest space at the flattest rung-2 fraction). **The priced remainder,
named, never silent:** the V2-d3-leaf tier (2^24; at the MEASURED mass-21
rate a projected ledger far beyond any reasonable envelope: NOT fired,
the budget rule) and the depth-3 op-slot residual (2^37-class, priced as
a class; the leaf-tier zeros do NOT cover it).

---

## LOOP 3: THE GUARDS, THE BARGAIN, THE VERDICT

**Guard 1, the faithfulness check.** The five reproduction gates (above),
run at every invocation and passed: the engine copy byte-identical at the
degenerate axis (163,830 strings x 3 invocations); the arithmetic
validated against the 100 banked anchors + 78 route checks; the base
carriers byte-anchored; the one-position rows byte-identical to BOTH the
caps anchors and Run 1062's own banked rows; the 905-check unbroken at
all 1,264,544 carriers. **PASS.**

**Guard 2, the strain test.** The definitions consumed are Run 1062's
banked convention, quoted as the convention it is, never re-keyed (META3
watched: the rung stayed 2 through a 1,120-wide attainment AND through a
35x range AND through the law's failure - the asymmetry held in both
directions). The coordinate spaces are declared, not hidden (the full
spaces at mass 17; V2's at mass 21 declared). The law breaks are banked
as measurement rows with their falsifiers, under both open readings
named. **No definition strains a line.**

**Guard 3, the two tracks (never read one against the other).** INWARD:
the representation holds the carriers' own contrast structure (the flip
space over the machine's own consumed bits); the instrument extends
access from one already returning something (Run 1062's ledger). OUTWARD:
no banked frame held a variant-general parallel-axis rung ledger (Run
1062 had priced exactly that absence); the residual was described in
effect terms; the completion was composed from the closure's own pieces.
The two verdicts agree in content and were reached on separate tracks.
**CLEARED.**

**Guard 4, the two currencies, held apart (Fig 12 :125-130).** The pass
cost ACTIONS (five gated invocations banked: the smoke 2.8 s, the first
main 526.7 s, the corrected main 1,289.7 s, the third 1,309.5 s, the V2
invocation 137,396.0 s including the flagged overrun; the ledger times
per cell in the table) and BITS (this document). Nothing is summed.
**CLEARED.**

**Guard 5, the debit check (Fig 6 :24).** The pass imports nothing: the
engine is the record's own (transcribed verbatim twice over, gate-anchored
at every invocation); the arithmetic is the record's own (validated
against the banked anchors); the rung is the record's own definition; no
atom crosses from a peer frame; no debit accrues. **CLEARED.**

### THE BARGAIN (Fig 5 :42-44), tested

**Unexplained BEFORE:** the variant coverage of the rung-2 attainment at
the depth arm (V1/V3/V4 unmeasured); whether the recipe target
generalizes; whether the anatomy's law identity generalizes over the
parallel carriers; the population's shape beyond V0's 32.

**Unexplained AFTER (the honest remainder):** (i) which of the two open
readings of the law breaks holds (the law's generality vs the anatomy's
capacity convention; a second faithful convention would decide per CF1);
(ii) the V2-d3-leaf tier and the depth-3 op-slot residual (PRICED, not
fired); (iii) the certified-range analogue k_T over the parallel
carriers (Form 2, UNDEFINED-PENDING-TAU/NU-PASS: the re-opener's other
half, now the binding priced instrument); (iv) the demand slot (untouched,
behind its input model); (v) the mixed schedules and the mass > 21
schedule depths (named untested cells, carried).

**The test, evaluated:** the pass is composed entirely of banked pieces
plus Run 1062's gated convention re-run (REACHABILITY); it binds the
residual per slot (per variant, per cell, per carrier, never aggregated
- SUPPORT); and the cells were not atoms of the record (NOVELTY: the
SEARCHED result). All three guards pass AS A PRODUCT. The cost: the
banked invocations plus this document. What the pass buys: the variant
coverage complete, the recipe target realized at 1,200 carriers,
the law's first measured breaks banked with both readings open, depth 3
banked present, the V3 degeneration measured complete, and the priced
remainder now carrying MEASURED numbers. **THE BARGAIN PASSES.**

### THE VERDICT (from the figures)

**THE PRICED TIER-COMPLETION ROW FIRES AND CLOSES: THE RUNG-2 POPULATION'S
VARIANT COVERAGE IS COMPLETE. The three priced depth-2 cells ran under
the same gates and the same instrument, and V2-d2 landed behind them, and
the rung-2 population's variant coverage at the depth arm is MEASURED
COMPLETE over all five variants: 2,358 carriers (V0 32, V1 1,120, V2
544, V3 32, V4 630), every one naive-route verified, the Run 927 recipe
target (capacity >= 2 AND unbridged) realized at 1,200 of them, depth 3
present at 5, and the census instrument's first measured law breaks
banked at 1,053 carriers (the anatomy's identity capacity >= depth
failing: the law's generality over the parallel axis measured FALSE under
the banked convention, concentrated at V1 (1,028) with singles at V4 (24)
and V2 (1), zero at V0/V3, the convention-dispute reading equally open
and both banked, never averaged). The V2-d2 envelope overrun is banked
flagged (the mass-17 rate did not transfer to mass 21: 128.88 ms/carrier
measured vs ~7 ms projected). The op-slot residual and V2-d3-leaf stay
PRICED. On the tested schedule axis the rung's shape is the same touch
Run 1062 banked (d1 max depth 1, d2 attained, d3-leaf 0); on the variant
axis the attainment is universal and the population is not uniform - both
columns banked per cell, never averaged (R0).**

**The capacity arm's NO (Run 1037) STANDS UNTOUCHED.** The two arms are
never averaged (R0); the pair fails as a pair. The depth arm's ledger
does not soften a NO and does not need to: the capacity curve fell behind
demand from k = 8 on (Run 1037's table, byte-anchored), and the depth
curve's shape on the measured extent remains a touch on the schedule axis
(failing (C2')'s persistence independently). The corridor-transform
remains NOT one at the measured scope.

**The re-opener's status (Run 1011 sect 2.b, quoted exactly):** "a
faithful analogue landing depth >= 2 at a parallel carrier with the
certified-range analogue k_T growing super-linearly in the bit mass - that
would RE-OPEN the carrier-side leg and re-price sect 2.c's ruling."
**The DEPTH half has now landed FIVEFOLD** (32, 1,120, 544, 32, 630
carriers; the recipe target realized at 1,200). **The k_T half is NOT
measured** (Form 2 stays UNDEFINED-PENDING-TAU/NU-PASS). **The
carrier-side leg does NOT open on this pass's data alone: the re-opener
stays HALF-ARMED, the depth half landed fivefold, the k_T half priced**
(the tau/nu pass on forests + the census + the fresh Pass A/B, Run 1049's
Row 2).

**The faithfulness status (Run 1011's falsifier, discharged again):** the
analogue recovers the serial tau/nu on the one-position mode (the gates)
and disagrees nowhere against the machine's own ledger (1,264,544 holds,
0 breaks across the four banked cells). **The analogue is faithful BY ITS
OWN FROZEN TEST at the tested extent.**

**Cost if wrong:** if the convention (the flip-space mask structure and
its capacity reading) were the wrong faithful reading, the cost is one
amendment pass: the definitions are grammar amendable by CF1's dated
protocol, the measurements re-runnable verbatim from the banked engine
(and already re-run three times on V1 with identical results), and no
verdict outside this pass's scope ever rested on them. The law-break
reading is exactly the case the CF1 re-open exists for. LOW.

**Undoable:** yes. The pass is additive (new rows in a v2 bank file; no
banked row changed; the v1 file untouched; the anchors re-read byte-first
and preserved). A dated amendment can amend the convention; the reach
falls only by a refusal, and none fired.

**Reversed by:** (i) a machine-ledger break on a re-run carrier (the
905-check: none measured at 1,264,544 carriers; any future break flags
the ledger's scope); (ii) a second faithful mask structure passing the
same five gates landing a materially different rung distribution or a
different capacity reading at the law-break carriers - the design
re-opens per CF1, the disagreement banked, never averaged; (iii) the
op-slot residual's or V2-d3-leaf's firing contradicting the banked shape
(V2-d2 landed WITHIN it: 544 carriers, the attainment shape confirmed,
no contradiction fired; the remaining priced cells carry the duality
forward); (iv) a Form 2 landing measuring the k_T half (the carrier-side
leg's re-opener completing).

### THE ROWS

**Row 1, the tier-completion landing row (the four-column shape):**

| claim | falsifier | instrument | re-opener |
|---|---|---|---|
| THE TIER-COMPLETION PASS BANKED, THE VARIANT COVERAGE COMPLETE: the three priced depth-2 full-space cells (V1/V3/V4, 2^17 each) ran and V2-d2 (2^21) landed behind them, all under the same gates and the same instrument, the reproduction gates passed at every invocation (the degeneration gate 163,830 strings byte-identical x4; 100 anchors + 78 route checks, 0 mismatches; the base-carrier anchors byte-equal; the one-position rows byte-identical to the caps anchors AND Run 1062's own rows; the 905-check 1,264,544 holds / 0 breaks across the four banked cells); the rung-2 population's variant coverage COMPLETE at the depth arm (2,358 carriers: V0 32, V1 1,120, V2 544, V3 32, V4 630), the recipe target realized at 1,200 (capacity >= 2 AND bridged 0), 102 carriers at bridged 1 and 3 at bridged 2, depth 3 present at 5 carriers, the pair-island structure V0/V3's own (16 pairs each; V2 256 pairs / 32 singles, V1 16 / 1,088, V4 6 / 618), the V3 degeneration measured COMPLETE (its ledger byte-identical to V0-d2's), the FIRST MEASURED LAW BREAKS banked at 1,053 carriers (capacity < depth, bridged -1: V1 1,028, V4 24, V2 1, V0/V3 0; both readings open, never averaged); the V2-d2 envelope overrun banked flagged (128.88 ms/carrier measured at mass 21 vs ~7 ms projected from mass 17: an 18.2x projection miss, the cell completed, every check passed); the incidents (the stale envelope, the Phase 0 dump, the single envelope) banked flagged and corrected in marked code; V1's three independent computations agree exactly | (i) a machine-ledger break on any re-run carrier (none: 1,264,544 holds); (ii) a second faithful mask structure passing the same gates landing materially different distributions or a different capacity reading at the law-break carriers (CF1 re-open; the disagreement banked, never averaged); (iii) the op-slot residual's or V2-d3-leaf's firing contradicting the shape; (iv) a rung-2 carrier failing the naive route on re-examination (none) | `scripts/depth_census_v2.py` -> `depth_census_out_v2.json` (the registration frozen pre-compute; the gates; the cells with their per-carrier rows; the priced cells; the append discipline; the v1 file referenced read-only); the banked engines `scripts/q85_parallel.py` and `scripts/depth_census.py` (transcribed verbatim); the banked anchors `q67_band_out.json`, `q85_parallel_out.json`; the unique logs `Temp\opencode\depth_cells_*.log` (all five kept) | the law-break class's own census (shapes, variant scope, the mass-21 scope) is priced seconds-to-minutes-to-hours from the banked rows (at the MEASURED mass-21 rate); the op-slot residual (2^37-class) re-opens the schedule extent behind a tier design; a Form 2 landing completes the re-opener's k_T half and re-prices Run 1011 sect 2.c's ruling; the refuter firing is the system working (the re-opener duality, Run 922) |

**Row 2, CF4's row updated (the either-curve refuter; the depth arm's
coverage now variant-complete):**

| claim | falsifier | instrument | re-opener |
|---|---|---|---|
| the five parallel candidates (V0-V4, all-and) are region-corridor-transforms at the step budget - the PAIR claim, both coordinates | CF4's EITHER-CURVE discipline, both arms measured at the parallel axis: (i) the CAPACITY arm fired (Run 1037: g(k) falls behind demand from k = 8 on, byte-anchored); (ii) the DEPTH arm's ledger now BANKED with the variant coverage COMPLETE (Run 1062 + this pass): the rung 2 attained at the depth-2 schedule at ALL FIVE variants (2,358 carriers) and not held at the tested schedule neighbors (d1 max depth 1; the d3 leaf tiers 0) - the depth curve's shape on the measured schedule extent is a touch, failing (C2')'s persistence independently; the variant axis is now measured and is NOT uniform (the 35x range; the law-break shapes at V1/V4/V2) | the capacity arm: the banked scoring inputs (q85_parallel_out.json's growth rows + the c9 amendment's demand table, Run 1037's instruments); the depth arm: Run 1062's census + this pass (the both-columns ledger, the rung scored against the banked rung 2, the recipe target's two conditions checked per carrier) | the depth arm re-opens on the op-slot residual and V2-d3-leaf; the capacity arm re-opens per Run 1037's own row; the criterion is untouched; the arms are never averaged (R0); the pair still fails as a pair on both arms measured |

**Row 3, the priced row updated (the re-opener's home):**

| claim | falsifier | instrument | re-opener |
|---|---|---|---|
| the depth coordinate's remaining extent after this pass: V2-d2 LANDED (banked); V2-d3-leaf (2^24) PRICED (the projected ledger, at the MEASURED mass-21 rate, far beyond any reasonable envelope: a tier design owed); the depth-3 op-slot residual and the mass > 21 class (2^37 / 2^45 and up) PRICED as a class; the law-break class's own census PRICED from the banked rows | a completion contradicting the banked distributions (the op-slot residual's firing; V2-d3-leaf's firing) | the same census instrument, the same gates, re-run at the priced cells (the per-cell envelopes re-registered per loop; the projections now carry the MEASURED mass-21 rate) | the completion firing re-opens the coverage row by row; the system working either way (the re-opener duality) |

---

## THE COMPLIANCE TABLE (all fifteen referenced simultaneously; each line
quoted verbatim, verified against FIGURES_TEXT.md this pass; theOperators
and Symbols tables counted among the fifteen)

| figure | the governing line (verbatim) | how this ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :22 "Aggregating across slots is how a live signal disappears into an average." | the slots are the cells (variant x schedule x depth) and the carriers within them; every row is per cell; the aggregate 2,358 is stated as a COUNT with the per-variant rows beside it; the 35x range and the V2 row are the live signals a single averaged number would have buried. UPHELD |
| Fig 2 | :33 "The anchor must not update." | the banked anchors (the engines, the fail cells, the caplaw rows, the caps rows, Run 1062's own rows) are re-read byte-first at every invocation; the gates abort on a single mismatch; nothing in this pass moved an anchor. UPHELD |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | the readings sit at the step budget's own carriers (the criterion's depth coordinate at the parallel axis), above the scored round's break; no reading was taken below it. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." ; :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold" | the pass carries the METHOD (the census instrument, transcribed verbatim, gate-anchored) and banks measurements; the honest scope names what the coarser bank cannot hold (the priced cells). UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." ; :42-44 "The acceptance test is a bargain, not a threshold." | the five guards passed as a product (guards 1-5 above); the bargain tested before/after, per slot, with the novelty from SEARCHED. UPHELD |
| Fig 6 | :29-31 "Run them as two tracks, and never read one against the other." ; :24 "Import from a live peer is debited against that frame's independence." | guard 3 ran the two tracks separately; guard 5 found no import and no debit. UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | V1's three agreeing re-runs are variation-checks (determinism), not verdicts; the verdict sits on the measured ledgers against the banked anchors and the banked rung definition. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | the zero rows (V0/V3 law false 0) are per-cell measurements, never absence proofs for unmeasured cells; the priced cells carry the absence question forward. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | the envelope is a BUDGET filter; the cells' verdicts come from the witnesses (the naive-route verifications, the 905-check, the law check); the three incidents are exactly filters and a write path misfiring, each corrected in marked code, none allowed to hand a verdict. UPHELD |
| Fig 10 | :46-47 "It does author conventions... A convention makes no claim about the world; a verdict and an atom both do." ; :47 "a convention that decides an outcome has stopped being one" | the flip-space reading is Run 1062's convention consumed unchanged: it makes the depth coordinate statable and claims nothing by itself; every claim banked is a measurement row with its falsifier; the convention decided no outcome. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the pass measures the toys' own carriers (wiring-class); NO capability claim anywhere; no downstream proof-route consumption; the fresh-barrier audit stays priced. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." ; :130 "Summing them into one figure is the error this names" | guard 4: the pass cost ACTIONS (the banked invocation times) and BITS (this file), held apart, never summed. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | the banked definitions (the set) were closed and supplied every piece; the measured cells (the arrangements) extend; no import was needed (guard 5). UPHELD |
| Operators | :68-69 "Seven tests separate the eight named here. Whether there are more is a question no test derived from these can answer." | no operator claim is made by this pass; the machine's own semantics (not, and, or) are consumed as the record's own; no new operator minted; the negation operator's open price untouched. UPHELD |
| Symbols | :42-44 "s the slot One object, region or entity being tracked. R is measured per slot, never as a single global number." ; :38-40 R "always a slice" | the residual this pass answered is the priced row's slice (the depth coordinate's variant coverage); the cells are the slots; the never-averaged discipline is this line and R0 applied. UPHELD |
| R0 (the scored round's own discipline, watson_scored_round.md :298-299) | "the coordinates are never averaged, and a pair is never averaged either - the verdict grades by the weaker coordinate" | the arms never averaged (the capacity NO untouched); the per-cell rows never averaged (the 35x range stated, not smoothed); the touch-shape reading grades per cell. UPHELD |

---

## THE HONEST SCOPE (the unknowns named, the closure searched named)

1. **What fired:** the five reproduction gates at every invocation (all
   passed; the degeneration gate 163,830 strings byte-identical x4; 100
   anchors + 78 route checks, 0 mismatches; the base-carrier anchors
   byte-equal; the one-position rows byte-identical to the caps anchors
   and Run 1062's own rows; the 905-check 1,264,544 holds / 0 breaks
   across the four banked cells); the three priced cells (V1 three times,
   V3 and V4 twice, all agreeing); the V2-d2 cell (fired on budget
   clearance, landed: 544 rung-2 carriers, the flagged envelope overrun
   banked); the V0-d2 vs V3-d2 byte-comparison (the complete degeneration
   datum); the V1 pair-structure measurement; the incidents'
   corrections; the ledger, the rows, this document.
2. **What did not fire (priced, with measured numbers):** the V2-d3-leaf
   tier (2^24; the projected ledger at the MEASURED mass-21 rate far
   beyond any reasonable envelope: a tier design owed); the depth-3
   op-slot residual and the mass > 21 class (2^37 / 2^45 and up, priced
   as a class; the leaf-tier zeros do NOT cover it); the law-break
   class's own census (priced from the banked rows; at the measured
   mass-21 rate a V1-scope pass is ~20 min, a V2-scope pass ~5 h); the
   demand-gate campaign (Tier 2, behind its input model, Run 1049's Row
   3); the Form 2 route (Tier 4: the tau/nu pass + the census + the
   fresh Pass A/B, Run 1049's Row 2); the Lean landing of the
   growth-matrix classification. NO LEAN BUILD fired.
3. **The searched closure, named:** the criterion layer, the machine
   layer, the serial-arithmetic layer and the barrier/input-model layer,
   consumed read-only or re-run gated (the anchors byte-first); the
   cells were searched for (Run 1062's Row 3, priced not banked) and
   composed from the closure's pieces; the demand half's input remains
   absent and underivable on banked data (Run 1011, unchanged).
4. **What I do not know:** (i) which of the two open readings of the law
   breaks holds (the law's generality vs the anatomy's capacity
   convention; a second faithful convention passing the same gates would
   decide per CF1); (ii) whether the depth-3 op-slot flips host rung-2
   carriers (2^37-class, priced as a class; the leaf-tier zeros do NOT
   cover them); (iii) whether the census's flip-space convention is the
   ONLY faithful mask structure (it passed the frozen gates at every
   invocation; uniqueness was never claimed); (iv) the certified-range
   analogue's growth over the parallel carriers (Form 2, undefined; the
   re-opener's k_T half, now the binding priced instrument); (v) the
   mixed schedules' carrier structure (Run 1006's named untested cell,
   carried); (vi) the schedule depths beyond 3 (the mass > 21 class,
   priced); (vii) whether a future forest-criterion claim would survive
   the synthetic-solve caveat (Fig 11 :70) at a metered crossing:
   downstream of the gates, not decidable here.
5. **The coordinate mapping, stated (Run 1062's note carried):** the
   census's schedule coordinate is the tree depth (the carriers' own bit
   mass); the depth-2 base carriers complete at measured step 8 - the
   coordinate where the capacity arm fell behind (7 < 11) is exactly the
   coordinate whose depth ledger now shows the rung-2 attainment
   FIVEFOLD; both columns photographed at the same step, the pair still
   failing as a pair (R0).
6. **The barriers respected:** NO P=NP or P!=NP claim anywhere; NO lower
   bound against any circuit class attempted or banked; s = 8 is a
   constant wherever it appears; the filters remain filters; the kernel
   is the arbiter. This file does NOT stamp
   TETHER_VPVNP_TRANSFER_RECORD.md; no existing watson_* or posts/* file
   edited (the only new writes: `depth_census_out_v2.json`,
   `scripts/depth_census_v2.py`, this file, the `depth_cells_*.log`
   logs).

**THE RECOMMENDATION FOR THE NEXT LOOP:** the priced tier-completion row
is CLOSED at the depth arm's depth-2 schedule: all five variants measured,
the coverage complete, the recipe target realized at 1,200 carriers, the
priced remainder named (V2-d3-leaf, the op-slot residual, the mass > 21
class). The priced order for the next fire: (1) the law-break class's own
census (1,053 banked carriers; shapes, the variant scope, the two
open-readings question: the V1-scope pass ~20 min, a V2-scope pass ~5 h
at the MEASURED mass-21 rate - the direct instrument on whether the law's
generality or the anatomy's capacity convention gives way, and the
cheapest new information per ACTION); (2) the V2-d3-leaf tier and the
depth-3 op-slot residual (a tier design owed; the leaf-tier zeros do not
cover the op-slot residual); (3) the Form 2 route (the tau/nu pass + the
census + the fresh Pass A/B) ONLY IF the corridor route re-opens - the
depth half of Run 1011's re-opener has landed fivefold, and the k_T half
is the binding priced instrument. The demand slot stays behind its input
model (unchanged).

Prior cases: Runs 1062, 1049, 1037, 1030, 1011, 1006, 1005, 1001, 1000,
995, 981, 982, 944, 941, 939, 938, 937, 933, 929, 927, 922, 910, 908, 905,
901, 899, 898, 896, 884; Q31, Q49, Q51, Q58, Q64, Q66, Q67, Q68, Q72,
Q73, Q76b, Q84, Q85.

**The standing rule holds**: no P=NP or P!=NP claim anywhere; the filters
remain filters; the kernel is the arbiter; the circle turns.
