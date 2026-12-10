# SIRDIAL — THE SINGLETON-FRACTION CORRELATION: RUN 943'S FIRED FREE TEST
# DOES SURVIVAL CORRELATE WITH THE IMMUNE (SINGLETON) FRACTION, PER BAND CELL?
# THE VERDICT: CORRELATION FAILS — SIGN-FLIPPED, UNIFORMLY. THE DIAL DOES NOT
# EXIST AS POSED. THE DETERMINISTIC MECHANISM IS NAMED. POSE B INHERITS THE
# STRUCTURAL-DEFEAT REQUIREMENT.

Written 2026-12-08. Subagent pass, Python only, over the banked census data,
the instruments verbatim. NO LEAN BUILD (the crash guard honored). NO P=NP OR
P!=NP CLAIM anywhere — the correlation is about the TOYS recipe (the grammar's
completion and its band); the filters remain filters; the kernel is the
arbiter. This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main
session stamps). Circle.

Bank list: `scripts/sirdial.py` (the correlation pass) + `scripts/
sirdial_rows_build.py` (the per-cell column builder) -> logs
`Temp\opencode\sirdial_0_pass.log` (the FULL exact pass, 1,938 s: every band
cell's per-component exact tau/nu) and `Temp\opencode\sirdial_1.log` (the
analysis pass, from the rows cache `sirdial_rows.json`) -> `sirdial_out.json`.
Consumed VERBATIM: the banked census data
(`q67_band_out_full_census_5to19.json`: the 7,297 band cells with per-cell
minimal families); the banked instruments IMPORTED, not reimplemented
(`scripts/q67_run927_test.py`: components / exact_nu / exact_tau /
point_free_triples / unbridged — Run 927's two-conditions machinery;
`scripts/poseA_yield.py`: greedy_max_disjoint_triples; the correlation
helpers transcribed VERBATIM from `scripts/q67_band_census.py` lines
1013-1044: pearson / ranks_of / spearman). Nothing minted: every column is
computed from the banked per-cell data; zero f-evals; no new carrier
enumeration; every banked anchor reproduced before use.

---

## The header

```
DECIDES:     THE SHARP CONDITIONAL (among the 3,991 cap2 band cells, where
             the depth measurably varies 1 vs 2): if the singleton fraction
             orders the depth THRESHOLD-SHAPED-POSITIVE (rho > +0.10 pooled
             and at >= 2 of widths 17/18/19, the depth-2 cells at HIGHER
             f, both denominators agreeing) -> the SIR dial is MEASURED and
             Pose B's constructor GROWS THE SINGLETON SHARE (the recipe's
             first control lever).  Else -> CORRELATION FAILS, the dial is
             NAMED-ABSENT, and Pose B's constructor must DEFEAT THE
             CONSUMPTION MECHANISMS STRUCTURALLY (the deterministic
             mechanism's form named from the measured anatomy).  A = B is
             impossible (the two branches assign opposite construction
             programs); the test was Run 942's own reversed-by clause, run
             FREE (zero f-evals, one column, no new enumeration).
HOURS:       ~3 (the context read + the instrument + the 1,938 s full
             exact pass + the 2,049 s column-builder pass + the analysis +
             the assembly; zero f-evals, no builds; one aborted ANALYSIS
             run (a divide-by-zero on an empty depth-2 class at n=15, all
             7 cap2 cells depth-1 — fixed with empty-class guards, no
             measured number affected) and one killed duplicate pass (a
             scheduling overlap; it produced no numbers).)
PRIOR CASE:  Run 942 (watson_the_edge.md: the SIR/percolation frame; THIS
             test is that run's own frozen "reversed by" clause); Run 938
             (watson_poseA_yield.md: the survivor law exactly-1, the cap2
             fraction 9.2% -> 59.5%, the consumption ratio 0.933 -> 0.958);
             Run 937 (watson_q67_band.md: the census; the 21 NAMED
             two-condition cells; the decomposition law); Run 927/917 (the
             pure-singleton ceiling-makers: the measured immune class —
             singletons have no intersect-component, no bridge mask);
             Q64 (the two consumption mechanisms: the bridge #1 and the
             within-component packing #2).
ANALOGUE:    a quarantine officer reading a town's immunity ledger per
             household and asking whether the MORE-immune households shed
             MORE survivors of an epidemic wave.  MEASURED: the OPPOSITE,
             uniformly — the heavily-immune households had NOTHING AT RISK
             (their units were never the susceptible population: the
             epidemic's units are made of the MULTI-mask material, and the
             singletons were gap-0 bystanders, not vaccinated susceptibles).
             (actors: the completion's bridging vs the carrier's mask
             families; currency: unbridged units (the depth) vs the
             singleton share; anchor: the banked census's per-cell minimal
             families, zero f-evals.)
LIMIT:       toy scale (n = 13..19, the full-exact census band; the sharp
             conditional read over 3 widths, each >= 299 cells); the depth
             column is BOUNDED 1-2 (174 depth-2 cells) — a two-value
             dependent variable, so every rho is a rank-biserial in
             disguise and is reported as such; the R0 proxy is measured
             two ways (component size, mask density) and both agree; the
             denominator choice is stated and BOTH denominators were run
             (f = s1/n and f = s1/span, span = the family's footprint) —
             they agree everywhere; no P=NP or P!=NP claim anywhere — the
             filters remain filters.
```

---

## §0 THE ANCHORS (reproduced before any correlation)

- **The band counts:** 2 / 18 / 76 / 279 / 688 / 1,814 / 4,420 at 13..19
  (banked) — reproduced exactly.
- **The cap2 counts:** 7 / 86 / 299 / 970 / 2,629 at 15..19 (banked Run 938)
  — reproduced exactly by this pass's own capacity test.
- **The Run 927 classification:** per-width class counts
  (d2_satisfy, d2_other, d1_firing, d1_cap2_bridged, d1_cap_le1) =
  (0,0,0,0,2) / (0,0,0,0,18) / (0,0,0,7,69) / (0,0,4,82,193) /
  (3,17,7,272,389) / (6,38,15,911,844) / (12,98,35,2484,1791) at
  13..19 — reproduced exactly.
- **The 21 NAMED two-condition cells** (3/6/12 at 17/18/19): re-identified
  from the banked families and BYTE-IDENTICAL to the banked name list.
- **The decomposition law:** tau_full − nu = sum of per-component gaps —
  0 mismatches / 7,297 (the full exact pass, this run).
- **THE EXACTLY-1 LAW:** the survivors column (positive-gap
  intersect-components per cell) = exactly 1 at **7,297/7,297** cells, 0
  violations.  The masking is real, stated, and handled (§2).

## §1 THE COLUMNS (the denominators stated, both run)

Per band cell (7,297), all FREE from the banked minimal families:

- **f_carrier = s1 / n.**  THE CHOICE AND WHY: the SIR herd-immunity
  threshold is a fraction OF THE TOTAL population; the carrier's population
  is its n positions (the completion's moves are position flips), the
  immune population is the s1 singleton positions (each a realized
  contrastive position — structurally unbridgeable: no intersect-component,
  no bridge mask, Run 917/927).  So the carrier-level immune share is s1/n.
- **f_span = s1 / span**, span = s1 + |union of the multis' positions| —
  the family's own footprint (singleton positions are disjoint from multis
  positions by minimality: a realized singleton {i} inside a realized multi
  would break the multi's minimality).  This is the immune share CONDITIONED
  on the family actually occupying a position — the "if more apt" variant.
  **Both were run; they agree in sign and magnitude everywhere (§2).**
- **The survivor count:** the unbridged units per cell = the DEPTH
  (tau_full − nu; Run 938's law depth = units-that-fit − units-bridged;
  values 1 (7,123 cells) and 2 (174 cells)).  The survivors column
  (positive-gap COMPONENTS per cell) is separately pinned at exactly 1
  everywhere — the exactly-1 law.
- **The cap2 flag:** two position-disjoint point-free triples exist (the
  Run 927 test's own capacity test, exact).
- **The R0 proxy (the bridging pressure):** the intersect density, measured
  two ways — mean intersect-component size (multis per component) and the
  mask density len(multis)/(n − s1).

## §2 THE MASKING, HANDLED (the refuter's condition, discharged)

The refuter was frozen: a correlation claimed without the exact conditional
structure stated is a mood.  The structure is stated:

1. **The pooled column is MASKED.**  The survivors column is CONSTANT at
   exactly 1 (7,297/7,297) — a constant column correlates with nothing, and
   its correlation is reported as UNDEFINED, not zero.  The depth column is
   1 at 97.6% of cells.  The pooled Spearman (−0.2243 f_carrier / −0.2261
   f_span) is therefore stated, NOT verdict-bearing.
2. **The sharp conditional is the verdict-carrier:** among the 3,991 cap2
   cells ONLY — the population where the depth COULD vary and measurably
   does (1 vs 2) — pooled AND per width at 17/18/19 (299 / 970 / 2,629
   cells each).
3. **The within-width readings remove the width confounder** (f and depth
   both trend with width): the per-width sharp rhos are the honest readout.

## §3 THE MEASURED CORRELATIONS (the numbers)

**Pooled (MASKED; stated):** Spearman(f_carrier, depth) = **−0.2243**
(Pearson −0.2242, n = 7,297, t ~ −19.7); f_span −0.2261.

**Per width (pooled column):** 17: −0.2846 / −0.2824; 18: −0.2464 / −0.2442;
19: −0.2139 / −0.2156 (f_carrier / f_span; every t beyond −7.7).  13-16:
undefined (no depth variation below 17).

**THE SHARP CONDITIONAL (among cap2 cells — THE TEST):**

```
             Spearman(f_carrier, depth)   mean f_carrier      mean f_carrier
             (Pearson)                    depth-2 cells       depth-1 cells
cap2 pooled     −0.2622 (−0.2551)          0.0959 (n=174)      0.2025 (n=3,817)
cap2 n=17       −0.4060 (−0.4236)          0.0824 (n= 20)      0.2239 (n= 279)
cap2 n=18       −0.3103 (−0.3023)          0.0859 (n= 44)      0.2041 (n= 926)
cap2 n=19       −0.2357 (−0.2221)          0.1024 (n=110)      0.1981 (n=2,519)
f_span agrees everywhere: pooled −0.2633; n=17 −0.4020; n=18 −0.3033;
n=19 −0.2341; depth-2 mean 0.1039 vs depth-1 0.2269.
```

**The verdict conditions, applied (the frozen sharp_rule):**
(a) pooled rho > +0.10? **FALSE** (−0.2622); positive widths 0/3.
(b) depth-2 mean f > depth-1 mean f? **FALSE** (0.0959 vs 0.2025; 0/3
widths — the gap is −0.14 / −0.12 / −0.10 and never flips).
(c) f_span agrees in direction? **YES — it agrees in the NEGATIVE direction.**

## §4 THE VERDICT: **CORRELATION FAILS — SIGN-FLIPPED, UNIFORMLY.**

The SIR prediction was HIGHER singleton fraction => MORE survivors.  The
measured sign is the **opposite**, at every width, under both denominators,
and strongest exactly where the test is cleanest (the cap2 conditional,
rho −0.26 pooled, −0.41 at n=17): **higher immune (singleton) fraction =>
FEWER survivors** (the depth-2 cells sit at LOWER f).  This is Run 942's own
reversed-by clause firing, and the dial's status is: **NAMED-ABSENT** — the
dial does not exist as posed.  Growing the singleton share is not the
constructor's lever; the recipe's first "measurable control lever" is
refuted as a lever (the correlation is real, strong, and points the wrong
way for the SIR program).

## §5 THE STRATA (the named comparisons)

- **THE SHARP TEST — the 21 vs the consumed cap2 cells: the 21 show LOWER
  singleton fractions, not higher.**  f_carrier of the 21 NAMED two-condition
  cells: 0.0588 (n=3, at 17) / 0.0926 (n=6, at 18) / 0.1140 (n=12, at 19);
  the consumed cap2 depth-1 cells at the same widths: 0.2239 / 0.2041 /
  0.1981 (2,519 at 19).  Diffs −0.165 / −0.112 / −0.084.  Pooled: the 21 at
  0.1000 (s1 mean 1.86) vs the consumed at 0.2028 (s1 mean 3.75).
- **The firings sit BETWEEN:** the 61 depth-1 cells satisfying BOTH literal
  conditions (the sufficiency refuter's data) have f_carrier 0.1791 — ABOVE
  the 21's 0.1000.  Two classes of the SAME literal anatomy (cap2 +
  unbridged), one at depth 1 and one at depth 2, are ordered AWAY from the
  SIR direction and are not separated by the fraction in its predicted
  direction: the fraction does not decide which cells keep a second unit.
- **The class table (pooled f_carrier):** d2_satisfy 0.1000 (n=21) <
  d2_other 0.0953 (n=153) < d1_firing 0.1791 (n=61) < d1_cap2_bridged 0.2028
  (n=3,756) < d1_cap_le1 0.3441 (n=3,306).  Monotone: the deeper the
  measured survival, the LOWER the singleton fraction.
- **THE IMMUNE EXTREME:** the top-f_carrier decile of band cells
  (0.42-0.69) has depth-2 rate **0.0000** and cap2 rate 0.0796; the bottom
  decile (0.00-0.11) has depth-2 rate **0.1660** and cap2 rate 1.0000.  The
  immune extreme never varies its depth.  And the pure-singleton
  ceiling-makers (Run 917/927) live OUTSIDE the band entirely — definitional:
  an all-singleton minimal family has tau_multi = 0, so tau_full = nu = s1 =
  k, the K-pair exists, the surplus is zero.  **The immune extreme is
  protected at zero survivors-by-need: singletons are gap-0 components, they
  host no surviving unit and need none.**

## §6 THE OVERSHOOT CHECK (the SIR bound's other half)

- **The host count saturates at exactly 1:** the survivors column = 1 at
  7,297/7,297 — the overshoot is carried by ONE intersect-component per
  cell, everywhere (the exactly-1 law re-confirmed as a law, not a trend).
- **The overshoot's SIZE vs the R0 proxy — the POSITIVE correlation the SIR
  bound predicts, on the OTHER axis:** among the cap2 cells,
  Spearman(mean component size, depth) = **+0.2258** pooled (+0.3775 at 17,
  +0.2730 at 18, +0.1980 at 19); mask density +0.2091 pooled (+0.3515 /
  +0.2439 / +0.1821).  The R0-proxy profile of the classes: d2_other 42.8
  multis/component > d2_satisfy 30.4 > d1_cap2_bridged 25.3 > d1_firing
  23.8.  **The overshoot grows with the bridging pressure — but the
  pressure dial DEEPENS the overshoot (more consumption), it does not
  shield the second unit.**  The SIR frame's overshoot-bound half survives
  on the material axis and fails on the immune axis.

## §7 THE DETERMINISTIC MECHANISM, NAMED (what DOES order the depth)

The consumption is a DETERMINISTIC MECHANISM, not a threshold on the immune
share.  Its form, measured:

1. **The depth lives in the MULTI components' internal anatomy.**  The
   decomposition law (banked identity, 0/7,297 mismatches) makes the depth
   a sum of per-component gaps; the singletons are gap-0 components; the
   entire depth is carried by ONE multi intersect-component per cell
   (7,297/7,297).  The surviving unit is not a protected position — it is a
   multi-mask component whose completion keeps tau_C > nu_C.
2. **The orderings (Spearman vs depth, pooled all cells / pooled cap2 /
   cap2 n=19):** multis +0.212 / +0.230 / +0.205; triples +0.191 / +0.194 /
   +0.172; mean component size +0.210 / +0.226 / +0.198; H +0.211 / +0.219 /
   +0.194 — all POSITIVE; s1 **−0.225 / −0.266 / −0.236** and nu −0.165 /
   −0.190 / −0.170 — NEGATIVE; tau ~ 0.  The depth is a function of HOW
   MUCH MULTI MATERIAL the family hosts (a deep component needs a large
   intersecting family: 43 multis mean in the depth-2 class vs 25 in the
   consumed cap2 depth-1 class), and the singleton fraction is an INVERSE
   measure of that material's room.
3. **The named failure of the SIR analogy:** the singletons ARE immune
   (banked, structural — no bridge mask can meet two disjoint units through
   a 1-point mask), but they were never the susceptible population.  The
   units at risk are MADE of multi masks; both consumption mechanisms (Q64's
   #1 bridge and #2 within-component packing) act on the multi components
   and never touch a singleton position.  The singleton share is not a
   vaccination rate over the at-risk population; it is the at-risk
   material's DILUTION.  Growing it drives the band cell toward
   d1_cap_le1 (fewer units that fit at all: 59.5% -> the cap2 rate in the
   top decile is 8.0%), not toward more survivors.

## §8 WHAT POSE B'S CONSTRUCTOR INHERITS

**THE STRUCTURAL-DEFEAT REQUIREMENT — not the dial.**  Run 942's option 2
("grow the immune fraction — the recipe's first measurable lever") is
measured and closed: the lever's sign is backwards.  Pose B's prototype must
DEFEAT THE CONSUMPTION MECHANISMS STRUCTURALLY, on the population where the
survival actually varies (the cap2 cells, and inside them the single deep
component):

- The design surface stays Run 938's: the **cap2-and-consumed population**
  (2,629 cells at n = 19; consumption ratio 0.958).  The target metric stays
  the consumption ratio (cap2 − d2)/cap2.
- The two mechanisms to defeat are unchanged and now PRIORITIZED by the
  measured anatomy: **mechanism #2 (the within-component packing rise) is
  the deep cells' own mechanism** (the 153 depth-2-failing cells are
  single-deep-component, mean 42.8 multis) and **mechanism #1 (the bridge
  mask) owns the 2,484 bridge-consumable cells at n = 19**.  Neither is
  reachable by growing s1.
- The 21 two-condition cells are the working EXEMPLARS of a surviving
  second unit (cap2 + unbridged + depth 2) — and they live at LOW
  singleton fractions (0.059-0.114), in families with MORE multi room.
  The constructor's move is inside the completion's bridge/packing rules
  over that material, not in the residue's singleton share.
- The overshoot check's positive R0-axis correlation is the constructor's
  WARNING LABEL: any completion variant that increases the multi material's
  density raises the measured overshoot (consumption) with it.  A
  loss-free phase (Run 942's superconductivity grade) remains the only
  frame in which the material can be abundant AND un-consumed.

## The refuters (pre-registered / honored)

1. **The frozen refuter (carried verbatim — HONORED):** every number comes
   from the banked census JSON through the banked Run 927/938 instruments
   (imported, not reimplemented); zero f-evals; no new carrier enumeration;
   the banked anchors reproduced before use (§0) — including the 21 named
   cells byte-identically.
2. **The masking refuter (this run's own — HONORED):** the exactly-1 law's
   masking is stated, the survivors column's correlation is reported as
   UNDEFINED (a constant column), and the verdict is carried ONLY by the
   sharp conditional among the cap2 cells, pooled AND per width.
3. **The denominator refuter (this run's own — HONORED):** both denominator
   columns (s1/n and s1/span) were run; they agree in sign and magnitude at
   every reading; the choice is stated and justified in §1.
4. **The confounder refuter (this run's own — HONORED):** the per-width
   sharp correlations (17/18/19 separately) remove the width trend; the
   sign is uniform within every width.
5. **The empty-class guard (the run's one abort — logged):** the first
   analysis pass crashed on n=15's cap2 cells (all depth-1, empty depth-2
   class — a divide-by-zero); fixed with empty-class guards; no measured
   number was affected.  A concurrent duplicate full pass was killed after
   the rows cache landed; it produced no numbers.
6. **The demand-side refuter (carried, enforced):** NO P=NP or P!=NP claim
   anywhere; the correlation is about the TOYS recipe; the filters remain
   filters; the kernel is the arbiter.

## The honest boundary

Toy scale: the band exists at n = 13..19 only; the sharp conditional is
measured over three widths (299/970/2,629 cap2 cells) and the depth column
is bounded at 2 (174 depth-2 cells) — a two-value dependent variable, so
each rho is a rank-biserial in disguise; "survival" here is the DEPTH
column, the only varying survival measure the census holds (the survivors
COMPONENT count is the constant exactly-1 law).  The R0 proxy is a proxy
(component size / mask density), measured two ways that agree.  The SIR
frame's analogy is judged on the toys' own terms; no claim about any real
epidemic or about complexity classes is made or implied.  The
lower-loss-transform constructibility question remains OPEN (Run 910's
frame — priced, not answered); this run closes ONE lever (the singleton
share) and re-arms the structural program.  NO LEAN BUILD.  No P=NP and no
P!=NP claim of any kind; the filters remain filters; the kernel is the
arbiter.  TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session
stamps).  Prior cases: Runs 942, 938, 937, 927, 917, 910; Q64, Q67.  Circle.

Run artifacts: `scripts/sirdial.py` (the correlation pass),
`scripts/sirdial_rows_build.py` (the column builder),
`sirdial_rows.json` (the 7,297-row cache), `sirdial_out.json` (the banked
tables), logs `Temp\opencode\sirdial_0_pass.log` (the full exact pass,
1,938 s, 0/7,297 identity mismatches, 0/7,297 survivors violations) and
`Temp\opencode\sirdial_1.log` (the analysis pass, from cache).  Zero
f-evals total.  Circle.
