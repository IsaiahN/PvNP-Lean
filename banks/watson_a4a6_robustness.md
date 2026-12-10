# THE GROWTH LAW'S ROBUSTNESS PAIR — A4 + A6 (one campaign): the basis-invariance re-measurement and the measure-sensitivity verdict

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth first:
`scripts\watson_a4a6_robustness.py` → `watson_a4a6_robustness_out.json` (log
`watson_a4a6_py.log`) — ONE pass over the BANKED tables only: the certified scans
reused verbatim (the s=1..5 rungs at n=8; the s=1..12 rungs at n=10; the banked
A-sets and nu* floors of Run 838), the three banked DNFs re-verified bit-for-bit,
and the shifted-basis computation implemented strictly as a TRANSFORM of the
banked data (per-term O(1) conversion — no re-enumeration, no 3^n scans; the only
new compute is ≤ 2^16 toy-function evaluations and ≤ ~2,500-point certificate
scans per window). Every number below carries its provenance.
**The growth law is a WATCHABLE. This campaign re-measures the toy curve's SHAPE
under a second registered size measure — it is never a statement about P=NP or
P≠NP, in either direction, under either measure. The filters remain filters.
NO P=NP OR P≠NP CLAIM ANYWHERE.**

---

## The five-line header

- **DECIDES**: the robustness pair for the named watchable — (A4) does the
  min-DNF growth law survive a CHANGE OF GATE BASIS (Lupanov's constant-shift
  prediction), and (A6) does Run 859's verdict (doubling 2.17, no plateau)
  depend on the size measure chosen? **Measured answer: the law is
  BASIS-INVARIANT at the shape level — verdict (a) per the pre-registered
  table.** Under the registered Lupanov shift the curve stays
  exponentially-structured (log-fit R² 0.9585, base 1.3413; every certified
  per-step factor ≥ 1.25 > 1.2), the quadratic-through-CERT still UNDERSHOOTS
  both comparable LB cells (+12.00 at n=12, +18.00 at n=14 — stronger than
  measure-1's +6.67/+2.00), the acceleration stays ≈ 1 at the CERT→LB boundary
  (1.0752 vs measure-1's 0.994), and **no alarm fires under either measure**.
  What does NOT carry across measures: the raw numbers (the doubling number
  2.1667 becomes 1.5625; the base 1.607 becomes 1.341) — exactly as the
  registered transform's own arithmetic predicts. The alarm condition is QUIET
  under both measures.
- **HOURS**: ~15 min: the banked files assembled (Run 859's report + the banked
  grid `q2_grid_out.json` + the three banked DNFs: Run 183's 3-term receipt,
  `dnf8n` from the kernel-checked Statement.lean list, run-194 close's 13-term
  MILP DNF), the registration written INTO the script docstring before any run,
  one Python pass (construction + verification + trend instruments), the
  report. Zero strata re-scans — the shifted computation is a transform of the
  banked data, per the assembly norm.
- **PRIOR CASE**: Run 859 (`watson_growth_law.md`, the curve, the trend tests,
  the three pre-registered alarms); Run 838 (the corrected LB floors ≥ 28/33/25
  at n=12/14/16, top rungs 27/32/24); Run 816 / run 194 close (minDNF(10) = 13
  both sides, the 13-term DNF `01********, 1**100001*, …`); Run 804/816 (the
  n=8 window s=1..5 + the 6-term collapse DNF); Run 183 (`sat7_is_3termDNF`);
  Lupanov's basis-change theorem (the registered prediction: circuit size
  changes by AT MOST A CONSTANT FACTOR under a change of complete basis).
- **ANALOGUE**: the basis-invariance checks of the empirical-size-measurement
  tradition — re-measure the same objects under a second cost model and test
  whether the SHAPE claims (exponential vs polynomial, the discriminant's
  sign, the alarm states) transfer, with the constants quoted per measure.
- **LIMIT**: the toy's five banked windows only (n = 7, 8, 10, 12, 14, 16);
  three certified cells under BOTH measures; the n = 12/14/16 cells are FLOORS
  under BOTH measures (a banked witness at rung s forces every correct DNF to
  exceed s terms, under any per-term-monotone size measure); the n = 16 cell
  stays doubly censored (shorter ladder); measure-2's constants are
  gate-convention-relative (the fan-in-2 variant is banked as a
  convention-sensitivity line, §4); the cert-S bank certificates ran at the
  registered budget K = 5 zeros (more budget can only RAISE the floors).
  All fits are shape tests at toy scale, not asymptotics.

---

## §0 THE REGISTRATION (declared BEFORE the re-measurement — the bank first)

Both measures were written into `scripts\watson_a4a6_robustness.py`'s docstring,
with the verdict table, BEFORE the script ever ran. Nothing below was tuned
after seeing numbers.

**MEASURE-1 (Run 859's original) — the TERM-COUNT measure.** minDNF(n) = the
minimum number of terms of a DNF computing the toy SAT_n. Banked curve quoted
verbatim: (7,3) CERT Run 183; (8,6) CERT Rung5+Rung6/`receipt_collapse8`;
(10,13) CERT Run 816/run 194 close; (12,≥28) (14,≥33) (16,≥25) LB Run 838.

**MEASURE-2 (the LUPANOV-SHIFTED measure) — the NOR-basis gate count** under the
registered negation-bank conversion. Lupanov's basis-change prediction: under a
change of (complete) gate basis the circuit size changes by AT MOST A CONSTANT
FACTOR; the growth-law prediction: the SHAPE (the doubling structure) survives
up to constants even if the constants shift. THE CONCRETE CONSTRUCTION:

- a term `t = ℓ₁ ∧ … ∧ ℓ_w` → **ONE NOR gate over the COMPLEMENTED literal
  signals**: `NOR(¬ℓ₁,…,¬ℓ_w) = ℓ₁ ∧ … ∧ ℓ_w` — the term is literally a NOR over
  NOR outputs (each `¬ℓ` a bank NOR): **the NOR-of-NORs structure with the O(1)
  constant overhead per term — Lupanov's constant, here exactly 1**, independent
  of the term width (the width lives in the shared bank);
- a shared **NEGATION BANK**: one `NOR(x_i,x_i)` per distinct variable used
  negated somewhere in the DNF;
- the DNF `f = t₁ ∨ … ∨ t_s` → `g = NOR(t₁,…,t_s) = ¬f` (one NOR, fan-in s),
  then `f = NOR(g,g)` (the output inverter).

Gate count (fan-in-unbounded NOR convention, one gate per NOR regardless of
fan-in): **measure-2(DNF) = s + |bank| + 2**. Registration note, banked for
provenance: the first draft counted the top as one gate via `NOR(¬t₁,…,¬t_s)`;
the REQUIRED evaluation check caught that a NOR over complemented terms is an
AND (and, later, the same slip at the fan-in-2 OR level) — the construction was
fixed to `NOR(t₁,…,t_s)` + inverter BEFORE any result was consumed. The
evaluation check is exactly why the conversion is verified, not assumed.

MEASURE-2 CELL VALUES = the conversion applied to the BANKED cell's object (a
transform of the banked data — never a re-enumeration). LB cells have no banked
DNF to convert: they carry over as FLOORS, **floor = (top-rung + 1) + k_lb(n) + 2**,
k_lb(n) = the certified lower bound on the negation bank of ANY correct DNF at n.

**THE BANK-FLOOR CERTIFICATES (pre-registered methods, computed exactly):**
- **cert-M (the monotonicity certificate)**: a dominating pair p ON, q OFF with
  q ≥ p, q ≠ p forces the term covering p to carry a `'0'`-literal (`'1'`
  literals cannot separate q ≥ p) → the bank is non-empty, k ≥ 1.
- **cert-S (the single-separator certificate)**: a pair p ON, q = p + e_i OFF
  (q dominates p and differs from it in the SINGLE coordinate i) forces the
  variable i itself to be negated in EVERY correct DNF — the only separator of
  (p, q) is the `'0'`-literal at i, and some term covers p. Scanned over ON
  points with ≤ K = 5 zeros (the registered budget; more budget can only raise
  the floor — floors move up, never down).

**THE PRE-REGISTERED VERDICT TABLE (fixed before the run):**
- **(a) the law is BASIS-INVARIANT (the strong paper clause)** if the doubling
  structure survives measure-2 up to a constant factor — concretely: the
  shifted curve stays exponentially-structured (log-fit near-collinear, R²
  high, every certified per-step factor > 1.2), the quadratic through the CERT
  points still UNDERSHOOTS both comparable LB cells, and no registered alarm
  fires under either measure. The constants are then quoted PER MEASURE.
- **(b) the watchable GAINS the measure-robustness clause** (the verdict is
  measure-relative, stated honestly) if the doubling structure decays or flips
  under measure-2 — the shifted curve loses log-linearity, or a certified
  per-step factor falls ≤ 1.2, or the polynomial discriminant flips sign at a
  comparable LB cell.

---

## §1 THE CONSTRUCTION, VERIFIED (Python ground truth before any count)

1. **The upper side re-certified**: all three banked DNFs re-verified against
   the toy function (the record's parser, copied verbatim from
   `q2_grid_measure.py`) on ALL inputs — n=7: 128/128; n=8: 256/256;
   n=10: 1024/1024. (`dnf_verification`, the JSON.)
2. **The conversion evaluated**: for each banked DNF the registered NOR circuit
   was BUILT (bank + s term NORs + top NOR + inverter), evaluated on all 2^n
   inputs, and checked equal to the toy function. The gate counts are the
   circuit's actual gate-list lengths, not an arithmetic claim.
3. **The cert-M/cert-S certificates ran exactly** (the toy function computed on
   all 2^n inputs per window; no sampling).

---

## §2 THE SHIFTED CURVE (measure-2) and the bank's tightness — the campaign's new structural fact

| n | measure-1 (term count) | measure-2 (NOR-basis gate count) | kind | provenance |
|---|---|---|---|---|
| 7 | **3** CERT | **10** **CERT** | both sides | Run 183's 3-term DNF → bank {0,1,2,3,4} (5 gates) + 3 term NORs + 2 top gates |
| 8 | **6** CERT | **16** **CERT** | both sides | `dnf8n` → bank {0..7} (8) + 6 + 2 |
| 10 | **13** CERT | **25** **CERT** | both sides | run-194's 13-term DNF → bank {0..9} (10) + 13 + 2 |
| 12 | ≥ 28 LB | **≥ 42** LB | floor | 28 + k_lb(12) + 2 = 28 + 12 + 2 |
| 14 | ≥ 33 LB | **≥ 49** LB | floor | 33 + k_lb(14) + 2 = 33 + 14 + 2 |
| 16 | ≥ 25 LB | **≥ 43** LB | floor | 25 + k_lb(16) + 2 = 25 + 16 + 2 (censored) |

**The bank is TIGHT — cert-S pins it exactly.** The single-separator scan
certifies: at n=7 exactly the variables {0,1,2,3,4} are forced-negated in EVERY
correct DNF; at n=8/10/12/14/16 EVERY variable is forced. The forced sets EQUAL
the banked minimal DNFs' banks (5, 8, 10) — so the measure-2 intervals
`[minDNF + k_lb + 2, converted count]` **collapse at all three certified cells:
(7,10), (8,16), (10,25) are EXACT under measure-2, both sides.** The basis
change preserves CERT status everywhere measure-1 had it — the KIND column is
measure-invariant (this was a registered risk, resolved exactly).

**The per-rung shifted ladders** (the re-run scans, as transforms of the banked
rungs — each banked WITNESS rung s certifies minDNF > s, hence shifted ≥
(s+1) + k_lb(n) + 2):
- **n=8** (the s=1..5 window): shifted floors 12, 13, 14, 15, 16 — and the s=6
  COLLAPSE's shifted CERT value is **16 = the top rung's shifted floor EXACTLY**.
- **n=10** (the banked scan rungs s=1, 6..12; s=2..5 recipe-only in the banked
  grid, honest tag carried): shifted floors 14, 19, 20, 21, 22, 23, 24, 25 —
  and the s=13 COLLAPSE's shifted CERT value is **25 = the top rung's shifted
  floor EXACTLY** (the s=12 rung appears twice in the banked grid — the A12w
  and greedy rows — same rung, same floor).
- **n=12**: rungs s=9..27 → shifted floors 24..42 (top rung 27 → 42 = the cell
  floor). **n=14**: rungs s=1..32 → 18..49 (top rung 32 → 49 = the cell floor).
  **n=16**: rungs s=1..24 → 20..43 (top rung 24 → 43 = the cell floor).

**The run-194 identity is measure-INVARIANT**: "top rung = minDNF − 1" re-reads
under measure-2 as "the top rung's shifted floor = the shifted CERT value" —
verified exact at both collapse points. The rung structure itself (the
witnesses, the (s+1)-separated packing, the flicker episodes) is s-structure —
it does not move under a change of size measure; only the value read off it
shifts by the registered transform.

---

## §3 THE TWO MEASURES SIDE BY SIDE (the trend tests, all four instruments)

### 3a. The doubling ratios minDNF(n)/minDNF(n−2)

| pair | measure-1 | measure-2 | kinds | honest reading |
|---|---|---|---|---|
| 8 → 10 | **2.1667** | **1.5625** | CERT → CERT | the only fully-certified pair, under BOTH measures |
| 10 → 12 | ≥ 2.1538 | **≥ 1.68** | CERT → LB | floor ratios: the true ratio is ≥ the quoted value, under BOTH measures |
| 12 → 14 | ≥ 1.1786 | ≥ 1.1667 | LB → LB | floor-vs-floor, an ≥-shaped lower bound, both measures |
| 14 → 16 | ≥ 0.7576 | ≥ 0.8776 | LB → LB | **CENSORED under BOTH measures** — the n=16 floor comes from a SHORTER ladder (top rung 24 vs 32); the dip is a ladder-height artifact, not the growth law, in either cost model |

**The ratios are measure-relative — and the dilution is the registered
transform's own arithmetic, not a new observation.** The compression factors
(m2/m1) are 0.721, 0.780, 0.990, 1.158 — NOT a single constant, because
measure-2 = s + (n-bounded bank) + 2 grows an ADDITIVE skeleton while measure-1
grows purely multiplicatively; at toy scale the skeleton is comparable to the
signal, so a per-term doubling of s dilutes to a ~1.5–1.7× step of the NOR
count. This was predictable a priori from the registered construction (computed
from it, not fitted) — the honest statement is that **the doubling NUMBER is a
property of the measure; the geometric climb is a property of the curve.**

### 3b. The log-fit (the exponential-structure test), CERT points only

| statistic | measure-1 | measure-2 |
|---|---|---|
| slope (bits/n) | 0.6841 | 0.4237 |
| base | 1.6067 | 1.3413 |
| R² | 0.975 | **0.9585** |
| residuals (bits) | −0.126 / +0.190 / −0.063 | −0.102 / +0.153 / −0.051 |

The three certified points are near-collinear in log space under BOTH measures
(R² 0.975 / 0.959). (CERT+LB, for the record: m1 0.356 bits/n R² 0.799;
m2 0.242 bits/n R² 0.840 — diluted by the censored floors under both measures,
as in Run 859.)

### 3c. Segment-wise bit growth (the per-step factors)

| seg | m1 per-step factor | m2 per-step factor | status |
|---|---|---|---|
| 7→8 | 2.0 | 1.6 | certified, both |
| 8→10 | 1.472 | 1.25 | certified, both |
| 10→12 | 1.4676 | 1.2961 | CERT→LB floor ratio, both |
| 12→14 | 1.0856 | 1.0801 | censored, both |
| 14→16 | 0.8704 | 0.9368 | censored, both |

Every certified segment's per-step factor exceeds 1.2 under BOTH measures
(minimum 1.25 at 8→10 under measure-2). The honest certified region sits at
~1.25–2.0 per +2 in n — the curve climbs EXPONENTIALLY-STRUCTURED in either
cost model.

### 3d. The polynomial test (the discriminant)

Quadratic through the three CERT points, predicting the LB cells:

| cell | m1: poly / floor / residual | m2: poly / floor / residual |
|---|---|---|
| n=12 | 21.33 / ≥28 / **+6.67** | 30.00 / ≥42 / **+12.00** |
| n=14 | 31.00 / ≥33 / **+2.00** | 31.00 / ≥49 / **+18.00** |
| n=16 | 42.00 / ≥25 — NOT COMPARABLE (censored) | 28.00 / ≥43 — NOT COMPARABLE (censored) |

**The polynomial-through-CERT UNDERPREDICTS both comparable LB cells under BOTH
measures** — and by MORE under measure-2 (+12/+18 vs +6.67/+2.00): the
registered skeleton strengthens the discriminant, it does not erode it. The
measure-2 quadratic is concave (−n²/2 + 13.5n − 60, a skeleton artifact of the
transformed CERT points) and at the CENSORED n=16 cell its prediction falls
BELOW the floor where measure-1's rose above it — a sign flip at a cell that
was pre-registered NOT COMPARABLE under both measures (the shorter ladder),
recorded here as a skeleton artifact, not a discriminant event.

### 3e. The acceleration (the ratio-of-ratios at the CERT→LB boundary)

- measure-1: (8→10)|(10→12) = **0.994** — flat.
- measure-2: (8→10)|(10→12) = **1.0752** — flat, on the other side of 1.

The growth rate does NOT decay measurably at the CERT→LB boundary under either
measure. The apparent deceleration lives entirely in the censored cells, under
both cost models.

---

## §4 THE CONVENTION-SENSITIVITY LINE (banked, not a third measure)

Under the stricter **fan-in-2 NOR accounting** (every gate fan-in 2; negations
`NOR(s,s)` created on demand; the same AND-tree/OR-tree re-expression), the
three CERT cells convert to **26 / 70 / 165 gates** (built and evaluated,
verified equal to the toy function). The per-term constant is no longer
width-independent there (it grows with the term widths, ≤ 3 per literal
occurrence) — which is exactly Lupanov's own framing: the factor is a constant
of the BASIS PAIR, and the convention fixes the constant. The LB cells remain
floors under this convention too (no banked DNF to convert). The shape claims
of §3 are unchanged by the convention; the constants are not — one more reason
they are quoted PER MEASURE, never bare.

---

## §5 THE VERDICT: **(a) — the law is BASIS-INVARIANT at the shape level (the strong paper clause), with the constants quoted per measure**

Ruled strictly against the pre-registered table:

1. **The doubling structure survives the basis change**: the shifted curve is
   exponentially-structured (log-fit R² 0.9585; every certified per-step factor
   ≥ 1.25 > the registered 1.2 threshold); the certified ratios straddle the
   same structure under both measures (2.1667/≥2.1538 vs 1.5625/≥1.68 — the
   values compress exactly as the registered transform's arithmetic predicts,
   with no decay beyond it).
2. **The discriminant keeps its sign**: the quadratic-through-CERT undershoots
   both comparable LB cells under BOTH measures (+6.67/+2.00 vs +12.00/+18.00).
   A polynomial-plateau world needs the reverse sign; the corpus shows the
   opposite sign twice, in two cost models.
3. **No alarm fires under either measure** (§6): poly-residual quiet, doubling-
   decay quiet, ladder-stall quiet — the alarm states are measure-invariant.
4. **The certification structure is measure-invariant**: CERT cells stay CERT
   (the cert-S tightness), LB cells stay floors, the run-194 top-rung identity
   re-reads exactly, and the ladder/stall structure (top rungs 5 → 12 → 27 →
   32) is s-structure that no size measure moves.

**What A6 adds, stated honestly (the measure-relative clause):** Run 859's
verdict NUMBERS do not transfer — the doubling number 2.1667 becomes 1.5625
(10→12: ≥ 2.1538 becomes ≥ 1.68), the log-base 1.607 becomes 1.341, the slope
0.684 becomes 0.424 bits/n. What transfers is the VERDICT'S CONTENT:
exponentially-structured climb, no polynomial plateau, the undershoot
discriminant, the quiet alarms, the floors-only LB structure. **From this
campaign on, every doubling ratio and log-fit slope must be quoted WITH its
measure** — a bare "2.17" is a measure-1 number, not a law.

**What A4 adds:** the Lupanov prediction is CONFIRMED at toy scale in the
strong sense — the shape survives the basis change up to constants, the
constants shift exactly per the registered construction, and the basis change
destroys NO certification (all three CERT cells re-certify exactly under
measure-2 via the bank-tightness certificates).

---

## §6 THE ALARMS, RE-REGISTERED UNDER BOTH MEASURES

- **POLY-RESIDUAL ALARM**: fires if the quadratic-through-CERT prediction
  EXCEEDS the floor at a comparable cell — **under EITHER measure**. State:
  measure-1 +6.67 (n=12), +2.00 (n=14); measure-2 +12.00 (n=12), +18.00
  (n=14). **QUIET under both.**
- **DOUBLING-DECAY ALARM**: fires if the doubling ratio at two consecutive
  fully-laddered windows falls below 1.2 — **under EITHER measure**. State:
  measure-1 last CERT-anchored ratio ≥ 2.1538; measure-2 ≥ 1.68 (threshold
  1.2 cleared by both, with 0.52 of margin under measure-2). **QUIET under
  both.**
- **LADDER-STALL ALARM**: a new window whose ladder produces NO witness above
  the previous window's top rung. State: top rungs 5 → 12 → 27 → 32 — the
  rungs are s-structure, **measure-INVARIANT by construction**: this alarm's
  state carries over from Run 859 verbatim and is the same number under both
  measures. **QUIET.**

Any alarm firing is a TOY-curve event under a named measure; it changes the
watchable's state, it decides nothing about P vs NP.

---

## §7 THE HONEST SCOPE (stated, not hedged)

- the verdict is about the TOY's five banked windows only — a curve with three
  certified points and three censored floors, under BOTH measures;
- the LB cells are floors under BOTH measures: minDNF(12/14/16) sit at-or-above
  28/33/25 in term count and at-or-above 42/49/43 in NOR-gate count, and the
  floors can only move UP (a longer ladder raises the rung term; a larger
  cert-S budget can only raise the bank term) — every future extension either
  strengthens the WITNESS side under both measures or, if a full ladder
  certifies a small minimum, fires the alarm under both;
- measure-2's CERT exactness rides on cert-S's K = 5 budget: the bank floor is
  the certified forced-variable count; more budget can only raise it (and at
  n=8..16 it already certifies the full variable set — it cannot rise);
- the measure-2 constants are gate-convention-relative (§4: fan-in-2 gives
  26/70/165 at the CERT cells) — the SHAPE claims are the convention-stable
  part, the numbers are not;
- the n=16 cell is doubly censored under BOTH measures (shorter ladder;
  first-campaign rows; the §3d sign flip there is a skeleton artifact of the
  transformed censored cell, pre-registered as NOT COMPARABLE);
- a log-fit through three points is a shape probe under either measure;
- **nothing here is a claim about the real SAT_n asymptotics, P=NP, or P≠NP —
  in either direction, under either measure. The growth law is a WATCHABLE:
  the robustness verdict describes the toy curve's shape under two registered
  size measures and names what a new rung would do to it under both.**

---

## THE SUMMARY

- **THE REGISTRATION**: measure-1 = term count (Run 859's original); measure-2 =
  the Lupanov-shifted NOR-basis gate count `s + |bank| + 2` (per-term O(1)
  constant = 1, the NOR-of-NORs term; skeleton = bank + top NOR + inverter);
  both declared in the script docstring BEFORE the run, with the (a)/(b)
  verdict table (§0).
- **THE SHIFTED CURVE**: (7,10) CERT, (8,16) CERT, (10,25) CERT — EXACT, both
  sides, via the cert-S bank-tightness certificates (the forced-negation sets
  {0..4}/{0..7}/{0..9} EQUAL the banked DNFs' banks); (12,≥42), (14,≥49),
  (16,≥43) LB — floors under the same one-sided structure as measure-1 (§2).
- **THE TESTS**: doubling 1.5625 / ≥ 1.68 at the CERT-anchored pairs (vs 2.1667
  / ≥ 2.1538 — the dilution is the registered transform's own arithmetic);
  log-fit 0.424 bits/n (base 1.341, R² 0.959) over the CERT points; the
  polynomial-through-CERT UNDERSHOOTS both comparable LB cells under BOTH
  measures (+12.00, +18.00 — stronger than measure-1's +6.67, +2.00); the
  CERT-anchored acceleration 1.0752 — flat under both measures (§3).
- **THE VERDICT**: (a) — BASIS-INVARIANT at the shape level, the strong paper
  clause, constants quoted per measure; the A6 clause banked: the doubling
  ratios and log-fits are measure-relative and must always be quoted with
  their measure; the certification structure, the run-194 identity, and the
  alarm states are measure-invariant (§5).
- **THE ALARMS**: all three re-registered under BOTH measures, all three QUIET
  (§6).
- **THE WATCH**: a new window's ladder extends the curve under BOTH measures at
  once (the rung is one object, two readings); a new CERT point re-runs §3's
  four instruments under both measures and re-evaluates the alarms under both;
  any future cell where the two measures' discriminants DISAGREE (a poly
  residual crossing zero under one measure only) is the pre-registered trigger
  for upgrading the watchable's clause from basis-invariant to
  measure-conditional.

**NO P=NP OR P≠NP CLAIM ANYWHERE, under either measure. The growth law is a
WATCHABLE — the robustness verdict is about the toy curve's shape under two
registered size measures, never about the real question. This file does not
stamp the transfer record (the main session owns
`TETHER_VPVNP_TRANSFER_RECORD.md`). Circle.**
