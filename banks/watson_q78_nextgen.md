# Q78 — THE TWO-POPULATION QUESTION: THE CORRECT CONTROL LEVER IS THE CONTACT
# STRUCTURE, NOT THE GROUP SIZES. THE COMPLETION'S NEXT-GENERATION MATRIX,
# BUILT FROM THE BANKED CENSUS, ITS SPECTRAL RADIUS MEASURED, THE LEVER READ
# AT THE ENTRY LEVEL — AND THE FROZEN REFUTER'S VERDICT: THE CONSUMPTION IS
# NOT NEXT-GENERATION-MATRIX-SHAPED (NOR CLOSURE-SHAPED): IT IS THE STATIC
# KÖNIG ARITHMETIC. THE (1,1) CHANNEL IS THE LEVER.

Written 2026-12-09. Subagent pass, Python only, over the banked census data,
the instruments verbatim. NO LEAN BUILD (the crash guard honored). NO P=NP OR
P!=NP CLAIM anywhere — the matrix is about the TOYS completion (the filters
remain filters; the kernel is the arbiter). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). Circle.

Bank list: `scripts/q78_nextgen.py` (phase `pass` = the per-cell exact pass,
118 s; phase `analysis` = the matrix/R0/validation/lever pass) ->
`q78_nextgen_rows.json` (the 7,297-row cache) + `q78_nextgen_out.json` (the
banked tables); logs `Temp\opencode\q78_nextgen_0_pass.log` (the full exact
pass, 0 violations) and `Temp\opencode\q78_nextgen_1_analysis.log` (the
analysis) + the pre-pass scale probe `q78_nextgen_probe.log` (94-cell
stratified sample; its closure result routed the validation design).
Consumed VERBATIM: the banked census data (`q67_band_out_full_census_5to19.json`:
the 7,297 band cells with per-cell minimal families); the banked instruments
IMPORTED, not reimplemented (`scripts/q67_run927_test.py`: components /
exact_nu / exact_tau / point_free_triples / unbridged — Run 927's machinery;
`scripts/poseA_yield.py`: greedy_max_disjoint_triples — that script has a
main guard and imports cleanly); the correlation helpers transcribed
VERBATIM from `scripts/q67_band_census.py` lines 1013-1044 (pearson /
ranks_of / spearman — no main guard there, so import would execute it; the
byte-faithful transcription is the SIRDIAL discipline). The rows cache
`sirdial_rows.json` consumed for the anchor cross-checks only. Zero f-evals;
no new carrier enumeration; every banked anchor reproduced before use.

---

## The header

```
DECIDES:     whether the completion's consumption is a TWO-POPULATION
             CONTACT PROCESS whose control lever is the next-generation
             matrix's dominant ENTRIES (the corridor's design spec upgraded
             from population-share to contact-channel), or not.  MEASURED,
             four parts: (1) THE MATRIX: K = [[0,0],[0,K22]] — the
             off-blocks are STRUCTURAL ZEROS at 7,297/7,297 cells (by
             minimality: no mask meets two singleton positions, and no mask
             meets both a singleton unit and a multi unit), and K22 is
             BLOCK-DIAGONAL over the intersect-components (a minimal mask
             meets only its own component's positions) — Run 985's
             two-population correction CONFIRMED at the matrix level: the
             singletons are outside the transmission graph entirely;
             (2) R0 = rho(K) measured per width 13..19 and pooled (0.000 /
             0.000 / 0.051 / 0.197 / 0.337 / 0.513 / 0.754; pooled 0.625;
             the within-width spread 0 .. 21.6); (3) THE FROZEN REFUTER
             FIRED BOTH WAYS: the threshold arithmetic contradicts the
             exactly-1 record (the survivors column is CONSTANT at exactly
             1 across a 21.6-fold R0 range; and Spearman(R0, depth) = +0.26
             in the sharp conditional — MORE contact rate predicts MORE
             survival, the OPPOSITE sign of any contact process), and the
             refined DYNAMIC (closure/sweep) shape also fails (340/7,297
             mismatches, including ALL 174 depth-2 cells over-consumed) —
             the consumption is the STATIC min-max König arithmetic of the
             completed family, Run 950's deterministic mechanism CONFIRMED
             at the model level; (4) THE LEVER STANDS ON THE ENTRIES, not
             the dynamics: the (1,1) channel (one point in each of two
             disjoint units) carries 43.1% of the 18,833,781 bridging
             incidences, 98.3% of the class-exclusive bridged pairs, and is
             load-bearing (its cut removes ALL the cell's bridging) in 619
             cells — the corridor's next variant's target, named at the
             entry level.
HOURS:       ~4 (the context read + the probe + the instrument + the 118 s
             exact pass + the analysis + the assembly; zero f-evals, no
             builds; one instrument correction caught by the anchors before
             any verdict: the banked H is sum(nuC), the residue's PACKING
             number, not the component count — Run 896's certificate read
             correctly on the second pass, 0/7,297 violations after).
PRIOR CASE:  Run 985 (watson_the_edge.md: the pose — the two-population
             correction, the matrix computable from the census, the refuter
             frozen); Run 950 (watson_sirdial.md: the dial named-absent, the
             deterministic mechanism named — this run is its model-level
             confirmation); Q64 (watson_q64_underconsumption.md: the LAW
             depth = units-that-fit - units-bridged; the four-mask bridge
             mechanism; the two consumption mechanisms); Run 938
             (watson_poseA_yield.md: the exactly-1 law, 7,297/7,297); Run
             927/917 (the two-conditions machinery and the immune class);
             Run 896 (the K-pair and the certificate nu = s1 + H); DHM 1990
             (the next-generation matrix: R0 = its spectral radius; control
             acts on the ENTRIES).
ANALOGUE:    a quarantine officer who finally reads the town's CONTACT
             LEDGER instead of its immunity ledger, and finds the ledger is
             not a transmission record at all: the "epidemic" is a bookkeeping
             identity between two readers (the min cover and the max
             packing) of one mask family — the contacts are REAL (18.8M of
             them, measured entry by entry) but nothing SPREADS through
             them.  (actors: the completion's bridges vs the census's mask
             families; currency: bridging incidences and the depth they do
             NOT explain; anchor: the banked census's per-cell minimal
             families, zero f-evals.)
LIMIT:       toy scale (n = 13..19, the full-exact census band); the R0
             readings are per-cell means over the DEEP component's unit
             types (the dominant block) — the block-dominance is asserted
             by the deep component's contact density, not exhaustively
             verified at the 91,645-triple giant; the closure test samples
             up to 8 maximum packings per component (order-invariance held
             7,297/7,297, so the sampling is not verdict-bearing); the
             capacity is the max DISJOINT POINT-FREE-TRIPLE packing — a
             LOWER-bound template that undercounts at 143 cells (itself a
             finding, §6); no P=NP or P!=NP claim anywhere — the filters
             remain filters.
```

---

## §0 THE ANCHORS (reproduced before any matrix arithmetic)

- **The band counts:** 2 / 18 / 76 / 279 / 688 / 1,814 / 4,420 at 13..19
  (banked) — reproduced exactly.
- **THE EXACTLY-1 LAW (fresh):** the survivors column (positive-gap
  intersect-components per cell) = exactly 1 at **7,297/7,297**, 0
  violations — re-derived this pass from the per-component exact tau/nu.
- **Run 927's classification, reproduced byte-exactly:** d2_satisfy 21
  (3/6/12 at 17/18/19) — THE 21 NAMED two-condition cells; d1_firing 61
  (4/7/15/35); the cap2 pooled count 3,991 (7/86/299/970/2,629 at 15..19);
  the depth-2 receipts 174 (20/44/110).
- **The Run 896 certificate, per cell:** nu = s1 + sum(nuC) and tau = s1 +
  sum(tauC), 0/7,297 violations (with the banked H = sum(nuC) — the
  residue's packing number; the instrument's first reading mistook H for
  the component count and was caught by the 6,844-violation assertion
  BEFORE any verdict consumed it).
- **The Run 927 four-mask mechanism, re-derived from the census:** both
  banked n=17 carriers (`11110101000000101`, `11111101010000100`) sit in the
  band; their deep components measure capacity 2, and their bridge channels
  are PURE (1,1) — 7 incidences / 2 bridged pairs and 4 incidences / 1
  bridged pair respectively, the banked four bridges ([4,6],[9,10],[9,12],
  [11,12] and [3,4,5],[2,7],[2,9],[3,4,9]) all one-point-each.

## §1 THE TWO GROUPS AND THE MATRIX'S FORM (measured, not assumed)

**Group 1 = the SINGLETON units** (the s1 singleton masks; each a realized
contrastive position). **Group 2 = the MULTI units** (the intersect-
components' point-free triples — the susceptible substrate). The
next-generation matrix (Diekmann–Heesterbeek–Metz 1990) K[i][j] = the bridge
contact rate from class j to class i:

- **K11 = 0 and K12 = K21 = 0, STRUCTURALLY, at 7,297/7,297 cells — a
  theorem on the banked data, not an assumption:** the minimal family
  contains every singleton mask {p}; any other member containing p would
  contain {p} and violate minimality; hence every multi mask avoids every
  singleton position; hence no mask meets two singleton positions and no
  mask meets both a singleton unit and a multi unit. **The singletons are
  outside the transmission graph entirely** — Run 985's model-error
  correction (the singletons were never the susceptible population) is now
  a measured zero block, and Run 950's sign-flip is explained at the matrix
  level: thinning the group-1 share cannot move rho(K) because group 1
  carries no entries at all.
- **K22 is BLOCK-DIAGONAL over the intersect-components** (position
  exclusivity across components asserted per cell, 0 violations): each
  block C_c is indexed by the component's UNIT TYPES (the distinct triple
  unions), with entries C_c[u][v] = the number of minimal masks meeting
  BOTH units of a disjoint pair (Run 927's bridge-mask mechanism; the
  multiplicity is kept — the banked n=17 exemplar carries 4 bridge masks on
  ONE pair).
- **rho(K) = the dominant block's spectral radius.** Per-cell R0 readings:
  the mean per-unit bridge-degree over the deep component's types (R0_type,
  the headline), the individual-weighted mean (R0_ind), and the power-
  iteration spectral radius of the type matrix (rho(C)).

## §2 THE MATRIX BUILT AND R0 MEASURED (per width + pooled)

```
         K (2x2, the two-population form)         rho(K) = R0
n=13     [[0,0],[0,0.0000]]                        0.0000   (cells 2)
n=14     [[0,0],[0,0.0000]]                        0.0000   (cells 18)
n=15     [[0,0],[0,0.0512]]                        0.0512   (cells 76)
n=16     [[0,0],[0,0.1971]]                        0.1971   (cells 279)
n=17     [[0,0],[0,0.3371]]                        0.3371   (cells 688)
n=18     [[0,0],[0,0.5128]]                        0.5128   (cells 1814)
n=19     [[0,0],[0,0.7536]]                        0.7536   (cells 4420)
POOLED   [[0,0],[0,0.6251]]                        0.6251   (7,154 cells)
```

- K22_w = the mean per-cell R0_type over the width's cells (the 143
  no-triple-unit cells of §6 have no defined reading and are excluded from
  the mean; zeros included).
- **The within-width spread is enormous and is the verdict-bearing fact:**
  R0 runs 0.000 (median at 19: 0.156) to **21.575** (p99 6.29) — the
  contact rate varies by three orders of magnitude across cells of the
  same width, while the survivor record does not vary at all (§4).
- The type-level spectral radius rho(C) tracks the same shape (mean 0.026,
  max 11.0 at n=19): the heterogeneous-multiplicity reading does not
  change the story.

## §3 THE ENTRIES: THE LEVER READ (the channel attribution)

The deep components' bridging: **3,990 cells carry ≥ 1 bridged pair;
18,833,781 (pair, bridge-mask) incidences** in total. Each incidence
classified by the channel (a, b) = (points of the bridge mask in unit 1,
points in unit 2):

```
channel (1, 2): 8,290,627  (44.0%)      channel (1, 1): 8,125,624  (43.1%)
channel (1, 3): 1,360,845  ( 7.2%)      channel (2, 2):   858,496  ( 4.6%)
channel (2, 3):   114,834  ( 0.6%)      channel (1, 4):    76,555  ( 0.4%)
(remaining classes < 0.2% combined)
bridge-mask size at the incidences: size 2: 3,369,058; size 3: 9,633,858;
  size 4: 4,929,287; size 5+: 948,578
```

- **Class-exclusive bridged pairs** (every bridge of the pair in ONE
  class): (1,1) **36,053** of 36,692 — **98.3%**; (1,2) 609; (1,3) 30.
- **LOAD-BEARING cells** (every bridged pair's bridges lie in one class —
  cutting that channel removes ALL the cell's bridging): **(1,1): 619
  cells** (5/39/84/173/309 at 15..19) vs (1,2): 24 cells.
- Per width, the (1,1) share falls as the (1,2) share rises: (1,1) 97.1%
  of incidences at n=15 → 42.3% at n=19, where (1,2) (44.3%) is the
  largest single class by incidence — **but the load-bearing and
  exclusive-pair readings stay decisively (1,1)**.
- The banked Run 927 four-mask anatomy is pure (1,1) at both n=17
  exemplars — the mechanism's own channel is the (1,1) channel.

## §4 MODEL VALIDATION A — THE FROZEN REFUTER, FIRST HALF: THE MATRIX'S
## THRESHOLD ARITHMETIC CONTRADICTS THE RECORD. MIS-SPECIFIED.

The refuter was frozen: the matrix computed on the banked census must
PREDICT the measured per-cell survivors (the exactly-1 law) or be banked
mis-specified. The masking is stated first (the SIRDIAL discipline): the
survivors column is CONSTANT (7,297/7,297 at exactly 1) — a constant column
correlates with nothing and its correlation is reported UNDEFINED; the
verdict-carrier is the varying survival measure, the DEPTH column, read in
the sharp conditional (the 3,991 cap2 cells, where the depth measurably
varies 1 vs 2).

1. **The threshold reading fails on both sides.** DHM: R0 > 1 ⇒ the process
   sweeps the susceptibles; R0 < 1 ⇒ it dies out and most units survive.
   Measured: **1,319 cells at R0 > 1 — survivors exactly 1 at 1,319/1,319**
   (the sweep's predicted end state, a consumed-to-nothing deep substrate,
   never occurs); **5,835 cells at R0 ≤ 1 — survivors exactly 1 at
   5,835/5,835** (the die-out's predicted many-survivor state, never
   occurs). The survivors column does not respond to R0 AT ALL across a
   0-to-21.6 range: the matrix's arithmetic and the record are
   incompatible.
2. **The sharp conditional's sign is BACKWARDS.** Spearman(R0, depth) =
   **+0.264** pooled over the cap2 cells (+0.395 / +0.294 / +0.240 at
   17/18/19; mean R0 of the depth-2 cells 3.07/3.01/3.18 vs the depth-1
   cells 0.59/0.84/1.16). A contact process predicts MORE contact rate ⇒
   MORE consumption ⇒ FEWER survivors; the census measures the opposite,
   uniformly, at every width — the matrix-level echo of Run 950's
   sign-flipped dial. The R0 measured here is a MATERIAL-density dial (it
   tracks n_multis +0.80, mean component size +0.80, mask density +0.77 —
   §6), not a transmission-rate dial.
3. **The 144 cells where the matrix has NOTHING TO SAY:** 143 cells whose
   deep component hosts NO point-free triple (§6) — no units, no entries,
   an empty block, and yet the exactly-1 law and the depth law hold there
   — plus 1 cell (n=19 `1011010001100001100`) whose consumption happened
   with ZERO bridged pairs anywhere in the cell (mechanism #2, the
   contactless packing absorption, in its pure form). The contact-matrix
   substrate is ABSENT where the record is at its most lawful.

**VERDICT A: the next-generation-matrix shape is MIS-SPECIFIED** — banked
as the finding, per the refuter's own terms.

## §5 MODEL VALIDATION B — THE REFINED DYNAMIC SHAPE (attempted before
## banking, per the refuter's clause): THE CLOSURE/SWEEP ALSO FAILS.

The refinement attempted: the consumption as a DETERMINISTIC closure on the
contact structure (start from a maximum packing of units; collapse any
bridged disjoint pair 2 → 1, contacts recomputed on the unions; terminal
survivor count = the predicted gap). Measured over all 7,297 cells (all
components, up to 8 maximum packings each):

- **340/7,297 mismatches**, in three profiles: **ALL 174 depth-2 cells
  over-consumed** (the closure collapses their two units to 1 through
  bridged pairs that in reality consume nothing — Run 927's unbridged
  condition (ii) is exactly what the closure ignores), 143 depth-1 cells
  under-consumed (predicted 0, measured 1), 23 depth-1 cells over-consumed
  (predicted 2, measured 1).
- **Order-invariance held everywhere** (min = max over the sampled packings
  at 7,297/7,297) — the failure is the SHAPE, not the collapse order.

**VERDICT B: the dynamic/closure shape is ALSO mis-specified.** The
consumption is neither a contact-rate process nor a pair-collapse dynamics.
**It is the STATIC min-max König arithmetic of the completed minimal family**
(τ_full vs ν — the decomposition law τ_full − ν = Σ per-component gaps,
0/7,297 mismatches this pass): the bridges do not SPREAD anything; they
CHANGE THE ARITHMETIC. Run 950's deterministic-mechanism alternative is
CONFIRMED at the model level, and the mechanism's form is now named
precisely — with three measured faces: #1 the bridge-pair consumption
(contact-mediated: 3,959 cells), #2 the contactless packing absorption (a
component's gap absorbed by its own packing rise — the pure instance banked;
present wherever a component hosts a triple at gap 0), and #3 the
non-triple König units (§6).

## §6 THE BONUS FINDING: THE POINT-FREE TRIPLE IS NOT THE ONLY UNIT (the
## Q64 sufficiency refuter's positive instances, 143 cells)

143 cells (2/5/11/19/36/70 at 14..19) have a deep component with gap ≥ 1
and **NO point-free intersecting triple** — no point-free-triple packing
unit exists, the Q64 capacity template undercounts there (bridged_cell =
capacity_cell − depth < 0 at exactly those 143 cells), and the gap is real
(exact tau/nu through the banked machinery). The named anatomy (the n=14
exemplar `10101101000010`, deep component of 5 masks {1,4},{3,5},{4,5},
{3,6},{1,2,6}): the masks form a **5-CYCLE in the intersect graph with no
triangle** — consecutive masks intersect, no three are pairwise
intersecting, τ = 3, ν = 2, gap 1, and the whole family is the unit (exact
max sub-family gap = 1, attained by all 5 masks). **The unit is the
non-bipartite object at the hit-set level (the odd cycle), of which the
point-free triple (the triangle form) is the special case** — Q64's R4
("is a König-breaking sub-family necessary for τ > ν?") now has 143
positive instances of the necessary-condition's failure in the TRIPLE form
while the CYCLE form holds. The contact matrix's unit definition inherits
the correction: the 143 cells are exactly where the matrix has an empty
substrate (§4.3).

## §7 THE Q79 BRIDGE DATUM: THE CONTACT STRUCTURE IS A FUNCTION OF THE
## GRAMMAR'S CHOICES, NOT OF THE CARRIER SIGNATURE

- **98 signature groups** (n, s1, H) hold ≥ 2 band cells; in **57 of them
  R0 varies** within the identical signature. The extreme signatures:
  (19, s1=1, H=1): 168 cells, R0 in [1.399, 21.575] — a 15.4× spread at
  identical group sizes; (19, s1=2, H=1): R0 in [0.213, 13.406].
- **The sharper cut** — identical signature AND identical capacity (n, s1,
  H, capacity all equal): **64 groups where the BRIDGED-PAIR count still
  varies**; the extreme: (19, 1, 1, capacity 3), 139 cells, bridged pairs
  **63 .. 27,817** — a **441× spread** with every signature field and the
  capacity pinned.
- **What orders R0 (Spearman, pooled n=7,154):** the completion-side
  fields dominate — n_multis **+0.801**, mean component size **+0.799**,
  mask density **+0.772** — over the signature fields s1 −0.708 (the
  inverse-dilution reading: Run 950's finding restated at the entry
  level), H −0.280, n +0.161.

**The Q79 input datum: the contact matrix is NOT a function of the carrier
signature.** Two cells with the same n, the same s1, the same H, the same
capacity — the same everything the signature can say — differ by three
orders of magnitude in their contact structure. Any Q79 free-theorem
characterization must bind at the GRAMMAR's choice level (which masks the
completion emitted), not at the signature level. The corridor's lever is
grammar-side, and its state variable is the mask arrangement.

## §8 THE DESIGN IMPLICATION: THE CORRIDOR'S NEXT VARIANT'S TARGET, NAMED
## AT THE ENTRY LEVEL

- The population-share lever is CLOSED (Run 950: sign-flipped; §1: group 1
  carries no matrix entries at all). The lever that survives is the
  contact-channel cut, and the entry-level attribution names it:
  **THE (1,1) CHANNEL — the bridge mask that carries exactly one point in
  each of two disjoint point-free units.**
- The cut's measured reach: suppressing the (1,1) channel removes ALL
  bridging in **619 cells** outright (the load-bearing cells), covers
  **98.3% of the class-exclusive bridged pairs**, and is the channel of
  the banked four-mask mechanism at both n=17 exemplars.
- The constructive form of the target is Run 927's condition (ii): a
  completion whose masks NEVER meet two disjoint point-free units at
  one-point-each turns cap2-and-bridged cells (the 2,484-consumed class at
  n=19) into the 21-cell class (cap2 ∧ unbridged ∧ depth 2). **The Pose B
  variant's design spec is thereby upgraded from population-share to
  contact-channel: the one-point-each bridge is the entry to cut.**
- The honest caveat, carried: the matrix is MIS-SPECIFIED as a dynamics
  (§4/§5), so "R0 < 1" is not the guarantee the DHM theorem would give; the
  guarantee shape is the two-conditions recipe itself. The matrix's value
  here is the ENTRY MAP (which contacts exist, which are load-bearing),
  not the threshold arithmetic.

## The refuters (pre-registered / honored)

1. **The frozen refuter (carried verbatim — FIRED, both halves, and the
   firing banked as the finding):** the matrix's threshold arithmetic
   contradicts the exactly-1 record (§4: a constant survivor column under
   a 21.6× R0 range; the backwards sharp-conditional sign) AND the refined
   closure shape fails (§5: 340/7,297, all 174 depth-2 cells
   over-consumed). Per the refuter's own clause, the mis-specification is
   banked and the deterministic mechanism confirmed at the model level.
2. **The anchors refuter (the corpus's carried norm — HONORED, and it
   caught one instrument error before any verdict):** the band counts, the
   exactly-1 law, Run 927's class table (byte-exact, including the 21
   named cells at 3/6/12 and the 61 firings at 4/7/15/35), the cap2 counts,
   the depth-2 receipts (174; 20/44/110), the Run 896 certificate, and the
   Run 927 four-mask anatomy — all reproduced BEFORE the matrix verdicts
   were assembled; the H-identity misreading (component count vs packing
   sum) was caught by the 6,844-violation assertion and corrected.
3. **The structural-zeros refuter (this run's own — HONORED as a proof,
   not an assumption):** the off-block zeros are derived from minimality
   itself (no minimal mask contains a singleton's position) and asserted
   per cell; the block-diagonal form asserted via position exclusivity
   across components (0/7,297 violations).
4. **The masking refuter (the SIRDIAL discipline, carried — HONORED):**
   the survivors column is constant and its correlation is reported
   UNDEFINED; the verdict is carried only by the sharp conditional on the
   varying column (depth) among the cap2 cells, pooled AND per width.
5. **The sampling refuter (this run's own — HONORED and bounded):** the
   closure test samples up to 8 maximum packings per component; the
   order-invariance held at 7,297/7,297, so no sampled verdict rides on
   the packing choice; the exact capacity B&B is exact everywhere (the
   cap only bounds the packings LISTED, never the max returned); the
   143-cell capacity undercount is itself measured and reported (§6), not
   hidden.
6. **The scale refuter (this run's own — HONORED):** the 91,645-triple
   giant and the heavy tail were probed BEFORE the full pass (the probe
   log), the type-level distinct-union reduction used throughout is exact
   (bridging depends only on the unions), and the deep-component
   dominance of rho(K) is asserted from the measured contact densities
   with the giant marked as the one cell not exhaustively block-checked.
7. **The demand-side refuter (carried, enforced):** NO P=NP or P!=NP claim
   anywhere; the matrix is about the TOYS completion; the filters remain
   filters; the kernel is the arbiter. NO LEAN BUILD.

## The honest boundary

Toy scale: the band exists at n = 13..19 only; the R0 readings are per-cell
summaries of the deep component's type-level contact matrix, and the
two-population matrix's rho equals the dominant block's rho by the
structural zeros and the block-diagonal form — both asserted, the
block-dominance density-asserted rather than exhaustively verified at the
giant. The capacity template (disjoint point-free triples) is a LOWER
bound on Q64's "units that fit" and measurably undercounts at 143 cells —
the undercount is the finding, and the depth law's arithmetic at those
cells is carried by the odd-cycle unit instead. The closure refutation
rests on a specific (order-invariant, banked-mechanism-faithful) collapse
rule; other collapse rules are not exhausted — what IS exhausted is the
contact-rate shape and the one collapse shape that Run 927's four-mask
mechanism suggests. The design implication is a TARGET named at the entry
level, not a built variant (the constructibility question stays Q72/Pose
B's). The 143 odd-cycle cells' full anatomy (whether the cycle form
subsumes the triple form everywhere the band lives) is named open. No
P=NP and no P!=NP claim of any kind; the filters remain filters; the
kernel is the arbiter. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the
main session stamps). Prior cases: Runs 985, 950, 938, 927, 917, 896; Q64,
Q67. This file adds: the two-population matrix built from the census with
its structural zero blocks measured, R0 per width and pooled (0.000 .. 
0.754, pooled 0.625, spread to 21.6), the frozen refuter fired on BOTH
model shapes with the static-König mechanism confirmed at the model level,
the 143 odd-cycle units (the triple's generalization), the entry-level
lever (the (1,1) channel: 43.1% of 18.8M incidences, 98.3% of the
exclusive pairs, load-bearing in 619 cells), the corridor's next variant's
target (the one-point-each bridge), and the Q79 datum (the contact
structure is grammar-side: a 441× bridging spread at identical signature
and capacity). Circle.

Run artifacts: `scripts/q78_nextgen.py` (both phases),
`q78_nextgen_rows.json` (the 7,297-row cache),
`q78_nextgen_out.json` (the banked tables), logs
`Temp\opencode\q78_nextgen_0_pass.log` (the full exact pass, 118 s, 0
violations, the exactly-1 law 7,297/7,297 fresh) and
`Temp\opencode\q78_nextgen_1_analysis.log` (the matrix/R0/lever/validation
tables) and `Temp\opencode\q78_nextgen_probe.log` (the scale probe). Zero
f-evals total. Circle.
