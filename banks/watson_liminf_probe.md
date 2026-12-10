# WATSON: THE LIM INF HARDNESS PROBE (the external review's structural probe, dedicated subagent run)

Date: 2026-12-10. Mode: grounded (the kernel and the banked census settle every instance read; the instrument's own arithmetic is checked against banked bytes). Fired per the main session's delegation: the external review's structural probe, dedicated to the lim inf angle. One well-formed question per loop. No em dashes.

## 0. THE QUESTION (one, well-formed)

DOES HARDNESS CONCENTRATION VANISH OR PERSIST UNDER THE RECORD'S OWN CANONICAL DECOMPOSITION: the depth fraction's lim inf over the width ladder, measured on the banked census.

In effect terms: the external review asks whether the hard part of the record's object concentrates in a fraction of instances that vanishes as width grows (a tractability-shaped reading) or persists in a positive fraction (an intractability-shaped reading). This run maps that question onto the record's own currency, states the mapping explicitly, and measures it on the banked census data without re-running any census.

## 1. THE MAPPING (stated as a mapping, never an identification)

| the review's term | the record's currency | banked source |
|---|---|---|
| the canonical decomposition | the grammar's canonical decomposition (seven generators; every accepted string decomposes; the kit's case analysis exhaustive), instantiated at the per-cell LP pair: primal packing NU = s1 + H, dual covering TAU_FULL = s1 + tau_multi, LP optimum tau* = nu*, depth = tau - nu | Run 1116 (the seven generators); Run 1091 (the LP integrality-gap reframing, the identities verified 7,297/7,297) |
| the hard part | the deficit cells (tau > nu, the band): the only accepted cells whose canonical decomposition leaves a nonzero residual (depth >= 1) | Run 1002 (the band census, 6..22) |
| the hard part's measure | the DEPTH FRACTION (tau - nu)/tau per cell (F1, primary) and the alternate candidates F2/F3/F4 below | Run 1091 (the depth column IS the LP integrality gap) |
| vanishing vs persistent | the lim inf over the width ladder of the worst-cell fraction and of the population's quantiles | this run's instrument |
| the review's P-vs-NP framing | NOT identified anywhere. The mapping is a mapping: this row feeds the demand rows and the corridor, whose gates are priced (Run 1122's clause 3). The verdict is about the record's currency only. | Run 1122; the scope line below |

SCOPE LINE (binding, repeated in every row): THE VERDICT IS ABOUT THE RECORD'S CURRENCY (the DNF/packing/depth hardness of SAT_n's accepted population under the grammar's canonical decomposition, at the tau-keyed scope, Run 898/1091). It is NOT a P=NP or P!=NP claim, NOT a circuit-hardness statement, NOT a lower bound. The all-n envelope stays UNBOUGHT (Run 1089/1105); the measured widths are 6..22.

## 2. THE PRE-REGISTRATION (C2: frozen BEFORE any number was computed)

### 2.1 The fraction candidates (named and justified before the run)

- F1 (PRIMARY): the depth fraction (tau - nu)/tau per cell. Justification: Run 1091's reframing (the record's depth column IS the LP integrality gap tau - nu = (tau - tau*) + (nu* - nu)); the gap's share of the covering side's integer size.
- F2: the packing fraction nu/tau per cell (the complement; F2 = 1 - F1 exactly, so it carries no independent information and is computed only as the redundancy check).
- F3: the multi-mask share multi/(s1 + multi) per cell, where m = s1 + multi is the mask family's size (Run 1127's assertion; multi = m - s1 = the number of multi-position masks). The multi component's share of the canonical decomposition's ingredient list.
- F4: the deficit-normalized fraction (tau - nu)/m per cell. The gap priced per mask.

### 2.2 The populations per width

- P-ALL: the full accepted population at that width. Exact at 6..19 (the joint (nu, tau) tables of the full-exact census, q67_band_out_full_census_5to19.json; 6..19 = every minimal mask of every size, 549,419 accepted carriers total). At 20..22: TIER census (tier-6 exact at 20; tier-4 with banked FP/FN brackets at 21..22), so P-ALL readings at 20..22 are marked TIER and never silently merged with the exact rows.
- P-BAND: the deficit cells only (tau > nu), per-cell ledgers banked at 13..22 (101,641 cells in q67_band_out.json fail_cells, every one xchecked through the banked routes).
- WORST-CELL: max over P-ALL of the fraction. For F1 this equals max over P-BAND (gap-0 cells contribute 0), so the worst-cell trajectory is exact at 13..22 and exactly 0 at 6..12. F3/F4 are band-only measures by construction (gap-0 cells have no deficit to normalize).

### 2.3 The branches (pre-marked)

- (a) VANISHING: the worst-cell fraction's measured trend tends to 0 with an explicit rate. Reading: under the canonical decomposition the residual hardness fraction vanishes; feeds the corridor's receding reading (Run 1106's lambda ratio < 1) and eases the demand side's difficulty assessment.
- (b) PERSISTENT: the worst-cell fraction bounded below by a positive constant across the measured widths. Reading: no decomposition into easy parts succeeds uniformly at the record's currency; feeds Run 1105's missing atom (the monotone rate law) with a measured trend and keeps the corridor's nil standing.
- (c) NON-CONVERGENT/OSCILLATING: the trajectory oscillates with width, no stable direction. The honest third.

### 2.4 The consistency rules (committed before the run)

Per candidate fraction, over the measured trajectory (F1/F2 over 13..22 with the 6..12 zeros carried; F3/F4 over 13..22):

- VANISHING-consistent iff the fitted slope is negative and the largest-width readings sit at the trajectory's low end (the trend's direction points at 0 with width).
- PERSISTENT-consistent iff the minimum over 13..22 is a positive constant c > 0 and the slope is not significantly negative.
- OSCILLATING-consistent iff the trajectory changes direction with no stable sign.
The instrument reports per candidate which branches the measured trend is CONSISTENT with; it never claims the limit. THE LIM INF ITSELF IS UNPROVABLE FROM FINITELY MANY WIDTHS: the extrapolation status is named on every fit (MEASURED over 6..22; the limit UNPROVABLE from the banked widths).

### 2.5 The reproduction anchors (byte-checks; any mismatch aborts the reading)

- R1: the band counts per width 13..22 byte-equal Run 1002's banked row: 2 / 18 / 76 / 279 / 688 / 1,814 / 4,420 / 10,699 / 25,208 / 58,437.
- R2: per width 6..19, the computed population maxima max(nu) and max(tau) byte-equal the census_rows' banked nu_top / tau_top; the accepted counts byte-equal the banked accepted column.
- R3: Run 1091's identities over ALL 101,641 band cells: nu = s1 + H, tau = s1 + tau_multi, depth = tau - nu >= 1.
- R4: the 174 deep cells (widths 17..19, depth 2) byte-join against findnu_scale_out.json deep_rows on tau, nu, s1, m (m_clauses), multi.
- R5: the joint tables' band-side (nu, tau) counts at 13..19 byte-equal the fail_cells' own (nu, tau) pair counts.
- R6: the band rate row recomputed from R1 + R2 byte-equals Run 1002's rates (0.05 percent to 2.56 percent, monotone).
- R7 (internal consistency, added to the frozen set before any number was computed): at widths 13..19, every fail_cell joined to its band_cell by (n, z) agrees on nu, tau, s1, and m - s1 == len(minimal_positions) (the multi-mask count); this validates the m field that F3/F4 consume. A violation does not abort (R1..R6 abort); it flags the F3/F4 columns at the violating width.

### 2.6 The disciplines

The banked data consumed READ-ONLY (no census re-runs; no fresh sampling; the exact ledgers as banked). Never average (A4): readings per width, per cell, per candidate; quantiles describe a distribution, never replace a per-cell reading. Nothing self-scores (A5): every byte-check is against a banked row, not against this run's own output. No Lean builds. No P=NP or P!=NP claims. Unique log liminf_probe_*.log in Temp\opencode. TETHER_VPVNP_TRANSFER_RECORD.md NOT written; no existing watson_*/posts file edited.

## 3. THE SEARCHED RESULT (A3: the census extents, stated before the instrument ran)

- FULL-EXACT census: widths 6..19 (every minimal mask of every size; 549,419 accepted carriers total; the joint (nu, tau) tables exact per width; the 7,297 band cells at 13..19 per-cell with full anatomy, all xchecked). Sources: q67_band_out_full_census_5to19.json, q67_band_out.json (Run 1002).
- TIER census: width 20 (tier-6, 0/300 hidden fails, 0 FP in 2,140 stride completions), widths 21..22 (tier-4, banked FP/FN brackets: 21: 0/300 FN, 1.33 percent FP; 22: 0.67 percent FN, hidden-fail estimate ~14,900, 1.31 percent FP). Sources: q67_band_out.json census 20..22; Run 1002.
- Per-cell band ledgers: 101,641 cells at widths 13..22 (fail_cells), every one carrying tau, nu, s1, H, tau_multi (null on 89,854 tier-routed cells), m (the multi-mask count), path. The 174 deep cells (17..19, depth 2) byte-joined against findnu_scale_out.json deep_rows (Run 1127).
- The banked ladder rows consumed read-only: Run 1002's band counts and rates (13..22); census_rows' nu_top/tau_top/accepted (5..19); Run 1091's identities; Run 1127's deep rows.

## 4. THE INSTRUMENT (the deliverable)

- scripts/liminf_probe.py: NAMED, RE-RUNNABLE. One compute pass, 1.3 s wall, zero builds, zero fresh sampling. Input: the three banked census files read-only. Output: liminf_probe_out.json (per width, per candidate fraction: the distribution, the worst cell, the quantiles; the worst-cell trajectories; the fits with the extrapolation status named; the branch consistency per candidate; the anchors; the band rate-law fits). Unique log: liminf_probe_20261210_145635.log in Temp\opencode.
- Anchors: R1 (band counts vs Run 1002) PASS; R2 (population maxima + accepted vs census_rows) PASS; R3 (Run 1091's identities: exact cells all pass; 54 tier depth-0 rows DISCLOSED, inside Run 1002's banked FP brackets) PASS; R4 (deep 174 vs findnu_scale) PASS; R5 (joint tables vs fail_cells pairs) PASS; R6 (band rates vs Run 1002, monotone) PASS; R7 (m-field == len(minimal_positions), 7,297 cells) PASS.
- TWO defects caught by the anchors BEFORE any reading was taken, both fixed and disclosed (the run's own discipline working): (i) an int/string key bug in R1's cell cross-count; (ii) the m-field model: fail_cells' m is the MULTI-MASK count, the mask-family size is s1 + m (confirmed against Run 1127's m_clauses = s1 + multi_count and against len(minimal_positions) on all 7,297 full-census cells). R3's scope refinement (exact cells exact; tier depth-0 rows counted and disclosed) was made before any reading and is disclosed, not buried.

## 5. THE PER-WIDTH RESULTS

### 5.1 F1 (PRIMARY), the depth fraction (tau - nu)/tau: the worst-cell trajectory over the ladder

| width | extent | worst-cell F1 | the worst cell (z, tau, nu) | band count | band rate |
|---|---|---|---|---|---|
| 6..12 | full-exact | 0 | band empty (every accepted cell at the Konig tier, tau = nu) | 0 | 0 |
| 13 | full-exact | 1/9 = 0.1111 | 1010101010010, tau 9, nu 8 | 2 | 0.0502 percent |
| 14 | full-exact | 1/8 = 0.125 | 10110100100010, tau 8, nu 7 | 18 | 0.2216 percent |
| 15 | full-exact | 1/8 = 0.125 | 101101000000000, tau 8, nu 7 | 76 | 0.4591 percent |
| 16 | full-exact | 1/7 = 0.1429 | 1110101010000000, tau 7, nu 6 | 279 | 0.8301 percent |
| 17 | full-exact | 2/9 = 0.2222 | 10110001100000000, tau 9, nu 7 (the deep-174 anchor cell, Run 1127 R1) | 688 | 1.0109 percent |
| 18 | full-exact | 2/9 = 0.2222 | tau 9, nu 7 | 1,814 | 1.3189 percent |
| 19 | full-exact | 2/9 = 0.2222 | 1011000110000000000, tau 9, nu 7 | 4,420 | 1.5912 percent |
| 20 | TIER | 1/7 = 0.1429 | tau 7, nu 6 | 10,699 | 1.9078 percent |
| 21 | TIER | 1/6 = 0.1667 | tau 6, nu 5 | 25,208 | 2.2278 percent |
| 22 | TIER | 1/6 = 0.1667 | tau 6, nu 5 | 58,437 | 2.5628 percent |

The shape, read honestly in two pieces: on 13..16 the rise is driven by the worst cell's covering size SHRINKING (tau 9 -> 8 -> 7 at depth 1); at 17 the DEEP TIER OPENS (depth 2 arrives) and the worst cell jumps to 2/9 and holds through 19. The tier rows 20..22 read LOWER (1/7, 1/6, 1/6) than the exact window's 2/9: the tier instrument's coarseness (the FN brackets) or a genuine weakening is NOT decidable from the banked data (named unknown, section 8). The minimum over ALL measured widths is 1/9 at width 13 and is unaffected by the tier rows.

### 5.2 F1, the population distribution (P-ALL, exact at 6..19 from the banked joint tables)

- q50 = q90 = 0 at EVERY measured width: the median and 90th-percentile accepted cell is gap-0 (tau = nu, the Konig tier, perfectly decomposable under the canonical decomposition) through width 19.
- q99: 0 through 15, then 0.0769 (17), 0.1 (18), 0.1 (19): the top 1 percent starts carrying nonzero fraction at 17.
- q99.9: 0.1111 (14, 15), 0.125 (16), 0.1429 (17..19).
- The band share of the population: 0 (6..12), then monotone 0.0502 percent -> 2.5628 percent (22, tier).

### 5.3 F3 (the multi-mask share m/(s1+m)) and F4 (the deficit per mask (tau - nu)/(s1+m)), worst cell over the band

- F3 worst cell: 0.538 (13) -> 0.714 -> 0.92 -> 0.977 -> 0.981 -> 0.986 -> 1.0 (19..22). The worst cells' canonical decomposition becomes ENTIRELY multi-mask (s1 = 0) from 19 up. Exact-window slope +0.0710/width (se 0.0188, r2 0.740).
- F4 worst cell: EXACTLY 0.1 at every exact width 13..19 (slope exactly 0, r2 1.0), 0.1111 at the tier widths 21..22. At its worst cell the gap per mask is width-INVARIANT on the exact ladder: the gap grows only because the mask family grows.
- F2 (nu/tau): exactly 1 - F1 over all 101,641 cells (0 violations); its trajectory is F1's mirror (min 7/9 at 13). Redundancy confirmed, no independent reading taken.

## 6. THE BRANCH ADJUDICATION (per candidate, per the frozen rules)

| candidate | measured trajectory | branch verdict | the rate's shape |
|---|---|---|---|
| F1 worst cell | 1/9 -> 1/8 -> 1/8 -> 1/7 -> 2/9 -> 2/9 -> 2/9 (exact 13..19); 1/7, 1/6, 1/6 (tier 20..22) | PERSISTENT-consistent. VANISHING not consistent: the largest-width exact readings are the trajectory's LARGEST values, not its smallest. | exact window: slope +0.0223/width (se 0.0042, r2 0.852), nondecreasing; pooled 13..22: +0.0068 (2se interval [-0.0021, +0.0157], the tier rows pull it down) |
| F2 | = 1 - F1 exactly (0 violations) | PERSISTENT-consistent identically (mirror) | mirror of F1 |
| F3 worst cell | 0.538 -> 1.0, saturating | PERSISTENT-consistent (rising to saturation) | exact window slope +0.0710/width (se 0.0188) |
| F4 worst cell | 0.1 exactly flat (13..19), 0.111 (tier) | PERSISTENT-consistent (flat) | slope exactly 0 on the exact window (r2 1.0) |

THE HONEST LIMIT, named on every row: the lim inf itself is UNPROVABLE from finitely many widths. The instrument reports the MEASURED trend over widths 6..22 and its consistency with each branch; the measured floor is 1/9 (width 13) and the measured worst-cell trend is nondecreasing wherever the census is exact. NO branch is claimed as the limit; PERSISTENT is the branch the measured trend is consistent with.

The two concentration readings are banked SEPARATELY, never averaged (A4): (i) the worst cell's fraction PERSISTS (floor 1/9, rising on the exact window); (ii) the population's MEDIAN cell is gap-0 at every measured width (the Konig tier dominates: the typical cell's fraction is 0); (iii) the band's SHARE of the population GROWS monotone (0.05 percent -> 2.56 percent). All three are true simultaneously on the banked data.

## 7. THE RATE LAW (the Run 1105 feed) AND THE ROWS

### 7.1 The band's measured rate form (the concentration measure)

- Measured monotone 13..22: 0.05015, 0.22157, 0.45910, 0.83014, 1.01105, 1.31900, 1.59120, 1.90798, 2.22819, 2.56276 percent.
- The ratio-per-width DECELERATES: 4.418, 2.072, 1.808, 1.218, 1.305, 1.206, 1.199, 1.168, 1.150.
- Fits: log-linear factor 1.4464/width (r2 0.829); power law alpha 6.517 (r2 0.876). NO constant-factor geometric law fits; the decelerating-rate reading is consistent with q67_growth_out.json's polarization verdict (the local exponent decays 20 -> ~3.5).
- Extrapolation status: MEASURED over 13..22 (20..22 tier-bracketed); no extrapolation claimed.

### 7.2 Run 1105's Q11 missing-atom row, updated (measured only)

The missing atom is A MONOTONE RATE LAW FOR THE BAND, proof-class (Run 1105: the all-n monotonicity provable at no width from the closure). This run banks the atom's MEASURED face, sharpened per cell: (i) the worst-cell depth fraction is nondecreasing over the exact ladder 13..19 (slope +0.0223/width, se 0.0042, from 1/9 to 2/9); (ii) the band share is monotone over 13..22 with a decelerating rate; (iii) the worst-cell deficit per mask (F4) is width-invariant at 0.1 on the exact ladder. THE ATOM STAYS MISSING AS A PROOF; the measured trend rows are now banked. No promotion, no all-n claim.

### 7.3 The rows (four-column shape)

ROW LINF-1 (THE LANDING ROW):
| the question | the vanishing-vs-persistent lim inf of the depth fraction under the grammar's canonical decomposition, mapped to the record's currency (F1 primary; the mapping and pre-registration frozen in section 2) |
| the measured content | scripts/liminf_probe.py + liminf_probe_out.json: 7 anchors byte-green against Run 1002/1091/1127 banked rows; 101,641 per-cell ledgers + the exact joint tables 6..19 + the deep 174; the worst-cell F1 floor 1/9, nondecreasing on the exact window (1/9 -> 2/9), the median cell gap-0 at every measured width, the band share monotone 0.05 -> 2.56 percent |
| the discipline | the scope line: the record's currency only (DNF/packing/depth hardness of SAT_n's accepted population under the canonical decomposition, tau-keyed); NOT a P=NP or P!=NP claim, NOT a circuit claim, NOT a lower bound; the all-n envelope UNBOUGHT; the lim inf unprovable from finitely many widths |
| the falsifier | ONE exact-census width (a fresh full-exact census at 20+, or the tier instrument completed to exact) whose worst-cell depth fraction measures BELOW 1/9 with the deep tier present; or a fractional-dual episode changing the depth column's identity (Run 1091 ID-3) |

ROW LINF-2 (the Run 1105 rate-law row update): the missing atom's measured face banked (section 7.2); the atom stays missing as a proof-class item; the falsifier: the all-n monotone rate law landing (a PT-3-shaped proof), or the measured trend reversing at a future exact width.

ROW LINF-3 (the corridor feed): the persistent-worst-cell reading is CONSISTENT with the corridor's receding reading (Run 1106: lambda_cap/lambda_dem = 2^(-2/3) < 1, the rate nil): under the canonical decomposition the residual hardness fraction does not dissolve per-cell at the measured widths, so the receding corridor's demand side keeps its per-cell face. Nothing in the corridor's gates re-prices (Run 1122 clause 3: this row feeds the demand rows and the corridor as a MAPPED row, never an identification).

ROW LINF-4 (the demand feed): the acceleration's per-cell face banked: the worst-cell gap grows (depth 1 -> 2 at tau 9 by width 17), the deep tier's opening at 17 is where the worst cell's fraction jumps, and the band count grows ~2.3-2.6x/width (Run 1002). Consistent with the acceleration reading (Runs 1087/1091: s_top +8.6 to +9.6/width, the 11->12 step >= 14/width) and with Run 1091's re-read (the acceleration IS the gap growing with width). All measured, per width, never averaged.

## 8. THE UNKNOWNS (named) AND THE SEARCHED CLOSURE

- THE LIM INF ITSELF: unprovable from finitely many widths; the ladder measured is 6..22 (exact 6..19).
- THE TIER ROWS' COARSENESS: the 20..22 worst-cell readings sit below the exact window's 2/9; tier coarseness versus a genuine weakening is NOT decidable from the banked data (the FN brackets ~14,900 hidden fails at 22 cover this). The named closure searched: no full-exact census at 20+ exists on disk; Run 1002 priced it (20: 75 min; 21: 5.1 hr; 22: 20.8 hr class).
- The 54 tier depth-0 rows (tier false positives, inside the banked FP brackets) and the 13 tier depth-2 cells at 21..22: disclosed, never silently merged.
- The all-n monotone rate law (Run 1105's atom): proof-class, open.
- The SEARCHED result (A3): the census extents named in section 3; no per-cell ledgers beyond 22 exist on disk; the absence is a SEARCHED result, not an absence claim.

Mode: grounded (the kernel and the banked census settle every instance; the instrument's own arithmetic byte-checked against banked rows, never against itself). NO P=NP OR P!=NP CLAIM ANYWHERE; NO LOWER BOUND ATTEMPTED OR BANKED. P VS NP: OPEN.

