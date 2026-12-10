# THE MIN-DNF GROWTH LAW — the toy-scale curve, the trend tests, the verdict, the watch

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth first: `scripts\watson_growth_law.py`
→ `watson_growth_law_out.json` (logs `watson_growth_law_py*.log`) — the curve assembled from the BANKED
tables only (no re-derivation: the certified minima, Run 838's corrected lower bounds, the run-194/816
strata law, the banked grid `q2_grid_out.json` quoted verbatim). Every number below carries its run.
**The growth law is a WATCHABLE. The verdict is about the toy curve's SHAPE at toy scale — it is never
a statement about P=NP or P≠NP, in either direction.** NO P=NP OR P≠NP CLAIM ANYWHERE.

---

## The five-line header

- **DECIDES**: the toy-scale shape question for the named watchable — does n → minDNF(SAT_n) climb
  exponentially-structured (the WITNESS-side signature) or show the polynomial plateau (the COLLAPSE
  alarm)? **Measured answer: WITNESS-side strengthens.** The two CERT-anchored doubling ratios straddle
  2 (2.167, ≥ 2.154); the quadratic through the three CERT points UNDERSHOOTS both comparable LB cells
  (+6.67 at n=12, +2.0 at n=14); every banked window replicates the run-194 strata law with positive
  slack at every rung; and each fully-banked fixed-n ladder terminates in COLLAPSE exactly at
  minDNF(n) = top rung + 1 — no window's ladder plateaus, and the newer windows' ladders extend FURTHER
  in s before terminating (top rungs 5 → 12 → 27 → 32). The alarm condition is QUIET.
- **HOURS**: ~40 min: the banked files assembled (Run 838's Q2 report + corpus objects + Run 815's
  delta statement + the truth table), the trend instrument (one Python pass, numpy fits only), the
  report. Zero new scans — the instrument measures the curve from banked data, per the assembly norm.
- **PRIOR CASE**: Run 183 (the n=7 kernel receipt, `sat7_is_3termDNF`); Rung5+Rung6 / `receipt_collapse8`
  (minDNF(8) = 6); run 194 close + Run 816 (minDNF(10) = 13 both sides, the run-194 law: the
  (s+1)-separated invariant through s=11, the fractional transition at s=12, nu* = 12.5); Run 814
  (the interim ≥ 20 at n=16, corrected); Run 838 (the corrected LBs ≥ 28/33/25, Q2 §5's provenance);
  Run 815 (the antichecker lineage + the delta statement); Campaign C (the five structural facts).
- **ANALOGUE**: the empirical-growth-curve tradition (fit the exponent, test the polynomial
  alternative, censor the incomplete cells) — here on a toy instrument whose "data points" are
  kernel/LP-grounded receipts rather than estimates.
- **LIMIT**: the toy's five banked windows only (n = 7, 8, 10, 12, 14, 16); THREE certified minima
  (n = 7, 8, 10) — the n = 12/14/16 cells are FLOORS (a banked witness at rung s forces
  minDNF(n) > s), not minima; the n = 16 floor is doubly censored (its ladder tops at s = 24 while
  n = 14's tops at s = 32, and its s = 20..24 rows are first-campaign rows — ≥ 20 restart-verified,
  ≥ 25 on the full banked grid, Run 838's own provenance caveat). All fits are shape tests at toy
  scale, not asymptotics. The strata sizes at n ≥ 12 are pipeline artifacts and are not fitted
  (Q1's verdict, quoted).

---

## §1 THE CURVE (the assembled banked data)

```
minDNF(SAT_n)                                        CERT ●   LB ○ (floor)
  34 |                                            ○(33)
  28 |                                        ○(28)
  24 |
  20 |
  16 |
  13 |                            ●(13)
  12 |
   8 |              ●(6)
   6 |              ●
   3 |  ●(3)
   0 +--+----+----+----+----+----+----+
      7    8    9   10   11   12   14   16
```

| n | value | kind | the UPPER side (the collapse DNF) | the LOWER side (the witness) | provenance |
|---|---|---|---|---|---|
| 7 | **3** | **CERT** | the 3-term DNF `01*****/100****/10*001*`, kernel-checked on all 128 inputs | the receipt7 side | Run 183 |
| 8 | **6** | **CERT** | the landed 6-term DNF, verified on all 256 inputs | top rung s=5 (WITNESS) = 6−1 | Rung5+Rung6 / `receipt_collapse8` |
| 10 | **13** | **CERT** | the MILP-derived 13-term DNF (`01********, 1**100001*, …`, run 194 close) | the s=12 WITNESS at the 90-point set | Run 816 / run 194 |
| 12 | **≥ 28** | LB | none banked (the A-set at top rung s=27 is 264 points — the witness-side size datum, not an upper bound) | top rung s=27, nu* = 28 | Run 838 (Q2 §5) |
| 14 | **≥ 33** | LB | none banked (A-set 339 at s=32) | top rung s=32, nu* = 33 | Run 838 (Q2 §5) |
| 16 | **≥ 25** | LB | none banked (A-set 225 at s=24) | top rung s=24, nu* = 24.5; **≥ 20 restart-verified, ≥ 25 on the full banked grid** | Run 838 (Q2 §5), correcting Run 814's interim |

Reading discipline: the LB cells are FLOORS. `minDNF(12) ≥ 28` means every s-term DNF with s ≤ 27 errs
on the banked witness — the true minimum is somewhere at or above 28, unmeasured above. The upper side
is certified only where a collapse DNF landed (n = 7, 8, 10). The A-set sizes (264/339/225) are the
sizes of the banked witness SETS — witness-side data points about the certificate geometry, not bounds
on minDNF (Q1's standing verdict: the extraction sizes are pipeline artifacts).

---

## §2 THE TREND TESTS (computed by `scripts\watson_growth_law.py`)

### 2a. The doubling ratios minDNF(n)/minDNF(n−2)

| pair | ratio | kinds | honest reading |
|---|---|---|---|
| 8 → 10 | **2.1667** | CERT → CERT | the only fully-certified pair: the curve DOUBLES across this step |
| 10 → 12 | **≥ 2.1538** | CERT → LB | 28/13 against the FLOOR — the true ratio is ≥ this |
| 12 → 14 | ≥ 1.1786 | LB → LB | floor-vs-floor; an ≥-shaped lower bound on the ratio |
| 14 → 16 | ≥ 0.7576 | LB → LB | **CENSORED** — the n=16 floor comes from a SHORTER ladder (top rung 24 vs 32); the dip is a ladder-height artifact, not the growth law |

The two ratios with a CERT anchor straddle 2.0 (2.167 measured, ≥ 2.154 floor). The computed decay at
12 → 14 and 14 → 16 is the censoring speaking: at n=16 the campaign climbed to s=24, not to where
minDNF(16) sits. The banked grid cannot see the curve above its own ladders.

### 2b. The log-fit (the exponential-structure test)

- **CERT only** (7,3), (8,6), (10,13): log₂ slope **0.684 bits/n** (base ≈ **1.607**), R² = 0.975,
  residuals −0.126/+0.190/−0.063 bits. Three points, so the fit is a shape probe, not an estimate —
  but the three certified points are near-collinear in log space.
- **CERT + LB** (all six cells): slope 0.356 bits/n, R² = 0.799 — diluted by the censored LB cells;
  the naive all-points extrapolation predicts 16.3 / 26.6 / 43.6 at n = 12/14/16 and is dominated by
  the n=16 dip. Not the instrument.
- **Segment-wise bit growth**: 1.000 (7→8), 0.558 (8→10), 0.554 (10→12), 0.119 (12→14, censored),
  −0.200 (14→16, censored). The honest certified segments sit at ~0.55–1.0 bits/n — a per-step factor
  of ~1.47–2.0, i.e. the curve climbs EXPONENTIALLY-STRUCTURED through the certified region: each +2
  in n roughly doubles minDNF.

### 2c. The polynomial test (would a polynomial through the CERT points predict the LB cells?)

The quadratic through the three CERT points is **minDNF(n) ≈ n²/6 + n/2 − 26/3**:

| cell | polynomial prediction | banked LB | residual |
|---|---|---|---|
| n=12 | 21.33 | ≥ 28 | **+6.67 — the LB EXCEEDS the polynomial** |
| n=14 | 31.00 | ≥ 33 | **+2.00 — the LB EXCEEDS the polynomial** |
| n=16 | 42.00 | ≥ 25 | NOT COMPARABLE (censored floor, shorter ladder) |

**The polynomial through the CERT points UNDERPREDICTS the banked floors at both comparable cells.**
A polynomial-plateau world would show the floors falling BELOW the CERT-fit's predictions; the
corpus shows the opposite at every comparable cell. (The cubic through all six cells predicts
NEGATIVE minDNF by n=18 — proof by construction that the naive all-points polynomial is chasing the
censored n=16 dip, not the law.)

### 2d. The ratio-of-ratios (the acceleration)

| pair | acceleration | caveat |
|---|---|---|
| (8→10) \| (10→12) | **0.994** | essentially FLAT — the doubling holds across the CERT→LB boundary |
| (10→12) \| (12→14) | 0.554 | crosses into LB/LB cells (censored) |
| (12→14) \| (14→16) | 0.352 | LB/LB (censored; the n=16 ladder-height artifact) |

The only CERT-anchored acceleration is 0.994: the growth rate did NOT decay measurably where the
instrument can see it. The apparent deceleration lives entirely in the censored cells.

---

## §3 THE VERDICT AT TOY SCALE: **WITNESS-side strengthens — the alarm is QUIET**

**The curve climbs exponentially-structured at toy scale; the polynomial-plateau (COLLAPSE) alarm has
not fired.** The numbers:

1. **The certified curve doubles**: 3 → 6 → 13 (doubling ratios 2.0 to the receipt pair, 2.167 over
   8→10), and the floor ratio 10→12 is ≥ 2.154 — the doubling continued into the first LB cell.
2. **The polynomial undershoots the floors**: quadratic-through-CERT predicts 21.33 at n=12 vs the
   banked ≥ 28, and 31.00 at n=14 vs the banked ≥ 33. A plateau would need the reverse sign.
3. **The strata structure replicates at every new window** (the run-194 law, banked grid): integral
   rungs W = s+1 with the (s+1)-separated packing; dyadic episodes W = s+0.5; the finer 1/3-denominator
   episode at n14-s28 (nu* = 28.333); **slack positive at every banked rung** — every rung stays a
   witness; top rung = minDNF − 1 at both kernel-backed collapse points (n=8: 5 = 6−1; n=10: 12 = 13−1).
   The s=1..4 cells are IDENTICAL across windows (3, 5, 7, 10 at n=14/16, OFF ≤ 5) — the ladder's
   low-s invariant is n-uniform, exactly as the packing account predicts.
4. **No window's ladder plateaus**: each fully-banked fixed-n ladder terminates in COLLAPSE at
   minDNF(n), and the ladders extend FURTHER in s as n grows — top rungs 5 (n=8) → 12 (n=10) →
   27 (n=12) → 32 (n=14). The fractional episodes multiPLY with n (0 → 1 → 3 → 7 → 3 banked) — the
   flicker structure is where the growth lives, not a plateau.
5. **The alarm instrument reads QUIET**: poly residual +6.67 (n=12), +2.00 (n=14); the last
   CERT-anchored doubling ratio ≥ 2.15.

**The honest scope (stated, not hedged):**
- the verdict is about the TOY's five banked windows only — a curve with three certified points and
  three censored floors;
- the LB cells are floors, not minima: minDNF(12/14/16) sit somewhere at-or-above 28/33/25, and their
  true values could be higher (raising the curve) — the floors can only move UP as ladders extend,
  so every future extension either strengthens the WITNESS side or, if a full ladder certifies a
  small minimum, fires the alarm;
- the n=16 cell is doubly censored (shorter ladder; first-campaign rows; ≥ 20 restart-verified vs
  ≥ 25 full-grid, Run 838's provenance);
- a log-fit through three points is a shape probe: 0.684 bits/n with R² = 0.975 is consistent with
  exponential structure, and the polynomial test's undershoot is the discriminant that matters —
  both are toy-scale statements;
- **nothing here is a claim about the real SAT_n asymptotics, P=NP, or P≠NP — in either direction.
  The growth law is a WATCHABLE: the trend verdict describes the toy curve's shape and names what a
  new rung would do to it.**

---

## §4 THE WATCH STRUCTURE (what to measure at each NEW n)

**The next rung's build order** (the banked pipeline, run 194 → Run 816 → Run 838):
1. **The ladder**: run the greedy recipe (run-194's pipeline) s = 1, 2, 3, … until the first rung
   where no witness is found — the LP/MILP re-solve at every rung (the strata table IS the ground
   truth, Run 816's verdict).
2. **Per rung, bank the fields**: |ON|, |OFF|, |A|, the 2(s+1) test, nu* (W), the slack W−s, the dual's
   denominator class, the separated-set size — the banked grid's exact schema (`q2_grid_out.json`).
3. **The M_supp scan** at every rung with a w-map (chunked 3^n complete scan — the discriminator law:
   M_supp = 1 ⟺ integral, = the slack's denominator class; pre-registered refuter: any cell where
   M_supp disagrees with the denominator class).
4. **The s ≥ 6 strata the taker row covers**: the recipe sizes (n=10's 47/52/61/66/73/85 banked
   verbatim) and where the 2(s+1) size bound breaks — measured at s=5 EXACTLY for n ≥ 14 (OFF 8 > 6,
   the n-driven break, Q2 §2). A new window must re-locate its own break locus: the honest general
   form is |A| = (s+1) + |OFF| with the OFF side unbounded by the budget (the five structural facts,
   fact 1).
5. **The CERT at the top**: at the first COLLAPSE rung s* = minDNF − 1, land BOTH sides — the MILP
   DNF (the upper bound, the collapse witness) and the s* WITNESS (the lower bound). That converts
   the window's floor cell into a CERT point and is the only way the curve's kind column improves.
6. **Re-run the trend tests** (§2's four instruments) on the updated curve; update the alarm state.

**The alarm condition, defined precisely** (pre-registered):
- **POLY-RESIDUAL ALARM**: at any new CERT-anchored cell, the quadratic-through-CERT prediction
  EXCEEDS the certified minimum (residual ≤ 0) — the polynomial plateau's signature. Current state:
  +6.67, +2.00 (quiet).
- **DOUBLING-DECAY ALARM**: the doubling ratio at two consecutive FULLY-LADDERED windows (CERT or
  full-ladder floors at both ends) falls below 1.2. Current state: not evaluable beyond the CERT-
  anchored ≥ 2.15 (the decay seen at 12→14/14→16 is censored, not measured).
- **LADDER-STALL ALARM**: a new window whose ladder produces NO witness above the previous window's
  top rung — the OFF-geometry refusing to densify, the WITNESS mechanism's own failure mode.
  Current state: top rungs 5 → 12 → 27 → 32 (quiet).
Any alarm firing is a TOY-curve event; it changes the watchable's state, it decides nothing about
P vs NP.

---

## §5 WATCHABLE 2 — THE OPS WATCH (the Anti-Checker Hypothesis)

**Run 815's statement** (the SEARCHED stamp, Q10): the general-s object EXISTS in the literature
under the name antichecker/anti-checking set — **Lipton–Young 1994** (the origin: every s-hard f has
a poly(s)-size anti-checking input set killing all s-size circuits, via min-max theory);
**McKenzie–Pich** (the first magnification use); **Krajicek 2017** (ECCC TR17-144, Def 4.11 — the
formal antichecker definition); **Oliveira–Pich–Santhanam 2019/2021** (ECCC TR18-158; ToC 17(11)) —
the Anti-Checker Lemma and **THE ANTI-CHECKER HYPOTHESIS**: the field's own open statement that a
small collection of anticheckers witnesses all hard functions.

**What counts as evidence**: antichecker collections witnessing hardness for MORE CLASSES — more
function classes covered by explicit witness sets, and more of the collection's structure measured.
**Our contributions, mapped to that standard** (Run 815's four-part delta statement, plus the corpus
verdicts):
1. **The instrument differs**: the literature kills general s-size circuits; the toy kills s-term DNFs
   on the padded-SAT function — a different, sharper instrument with the same min-max spine.
2. **The construction status differs**: the literature is EXISTENCE (min-max/averaging); the toy is
   **EXPLICIT KERNEL-CERTIFIED CONSTRUCTIONS with mass arguments** — A5/A6/A7/Cert5, A12w, the
   canonical 3-point set (Run 183's `antichecker8`), and Campaign B's F-free n=10 source:
   **cover(A_max(10)) = 9 exact, killing s = 6, 7, 8, lift-KILLS-verified at every width 11..16**
   (watson_corpus_open_objects.md, Campaign B) — an explicit collection witnessing hardness for all
   widths ≥ 10 at s ≤ 8. This is the corpus's strongest single contribution to the OPS cell.
3. **The quantified LP-dual strata data** (integral → fractional at s=12, nu* = 12.5; the M_supp
   discriminator = the slack's denominator class, corpus-wide) — absent from the literature.
4. **The uniform-in-(n,s) generator is OPEN IN BOTH** — OPS's hypothesis is the nearest open object,
   and it is an EXISTENCE hypothesis, not a closed form. The secondary find (Run 815): the toy's A_s
   is an explicit small NO-instance of the NP-hard k-term-DNF CONSISTENCY problem (Pitt–Valiant 1988;
   Alekhnovich–Braverman–Feldman–Klivans–Pitassi 2007 — the Q7 bridge).

**The watch**: each new window's ladder (§4) adds one more class-cell an explicit collection covers;
each Campaign-B-style F-free source extends the collection's width range; the collection-size
question (a SMALL collection witnessing ALL hard functions — OPS's exact ask) is measured here by
the A-set sizes and the support-reduced certificates (§6, fact 4).

---

## §6 WATCHABLE 3 — THE CLOSED-FORM WATCH (the general-s generator)

The uniform-in-(n,s) generator is the corpus's central open question, now **constrained by the FIVE
certified structural facts** (Run 838's traversal summary — each fact a measured constraint):

1. **The OFF-geometry mechanism**: the 2(s+1) size bound is n-driven — at every packing cell
   |A| = (s+1) + |OFF|, so the bound holds iff |OFF| ≤ s+1; the break is the OFF-set outgrowing the
   packing (measured: met through the ladder at n=8; at s=5 EXACTLY for n=14/16; by s=6 at n=10;
   ≤ s=9 at n=12). Any closed form must SEE the OFF-geometry, not the budget alone.
2. **The cellwise integrality**: the dual's regime FLICKERS (n=12 integral→dyadic→integral→dyadic
   across s=9..12; 24 flip events enumerated corpus-wide); no single phase boundary on the s-axis;
   the density-threshold account refuted by its own pre-registered refuter twice (the non-monotone
   cell; the n=16 s=12→13 same-OFF-set cell — |OFF| = 75 BOTH, regimes DIFFER).
3. **The lift/collapse trichotomy**: every banked rung is a WITNESS (slack positive everywhere);
   every fully-banked fixed-n ladder terminates in COLLAPSE at minDNF = top rung + 1; the unbounded
   lift family extends exactly as far as the F-free reach (s ≤ 8 at all widths ≥ 10, Campaign B).
4. **The support-form certificates**: the banked sep lists ARE the dual supports; the
   dual-support-reduced certificates are strictly SMALLER than the extractions (281 vs 339 at
   n14-s32) — the closed form's output shape is the support list, not the greedy's A-set.
5. **The alpha-stall signature**: fractional ⟺ alpha(n,s) = s, where alpha is the integral packing
   number of the rung's OWN co-coverability hypergraph; **alpha(n,s) as a function of the incidence
   structure is the named missing object** (Campaign C: no (n,s)-closed form — the parity candidate
   10/10 on its fitting window, 30 structural failures corpus-wide; the best summary-class
   thresholds ≤ 67/80).

**Either outcome is informative**: a closed form FOUND specifies the generator — the growth law
(§§1–3) stops being an empirical watchable and becomes a predicted curve, testable rung by rung.
A closed form ABSENT (the current state, Run 838/Campaign C) leaves the growth law as the empirical
arbiter and names alpha(n,s)-as-incidence-function as the object — the per-cell signature
(M_supp = the slack's denominator class; alpha = s ⟺ fractional) is the pre-registered falsifier at
every untested cell. **The watch**: each new rung's M_supp/alpha scan is one more constraint cell;
the growth law's LB cells (§1) double as the closed form's output-value checks (any formula must
predict minDNF(n) > the banked floors).

---

## §7 WATCHABLE 4 — THE WITNESS-LEAF WATCH (the print chain)

**The record's truth table** (`TETHER_contact_object_truth_table.txt`, runs 171–175) fixes the leaf
structure, per fixed size parameter k, of the antichecker generator's outputs:

| state | SET exists | PRINTABLE (p-time f outputs it) | certified effect |
|---|---|---|---|
| **WITNESS** | yes | yes | the per-k receipt (SAT_n not in SIZE(n^k) — the truth table's own framing) |
| **GAP** | yes | no | the ell-gap: existence without printability |
| **COLLAPSE** | no | n/a | a circuit exists (the other leaf) |

**The print chain's requirements, per the table**: Run f(1^n) to completion at target k terminates in
WITNESS or COLLAPSE; GAP is the state where f cannot terminate (nothing to print, nothing to
circuit). Every chain to the receipt passes through **PRINT (O1)** — the explicit obstruction at
poly size; the O1-poly route carries two certified open premises (O2: EF not p-bounded AND S^1_2
provability); O2 ← O4 (explicit hard function in E ← OWF exist ← E hard for subexp circuits) —
and **no composition of the six output types generates any of the missing premises (run 175: no
second lever)**. The construction IS the proof (run 173): naming = PRINT = the proof (Fig 13 :135).
WITNESS and COLLAPSE are the two leaves; GAP is the only third state.

**The convergence point — where the four watchables meet**: the WITNESS leaf is the print chain's
terminal state, and each of the other three watchables feeds it.
- **The growth law** (§§1–3) is the toy's census of the WITNESS side: every banked rung is a witness
  (slack positive at all of them), the strata table IS a witness census, and the curve's shape says
  whether the witnesses keep structuring (exponentially-structured = WITNESS side strengthening) or
  stop (the plateau = the COLLAPSE alarm at toy scale).
- **The OPS watch** (§5) names the object whose printed collection would land at the leaf: an
  antichecker collection = the SET = the toy's A_n; PRINTABLE = the p-time f that outputs it —
  the toy's kernel-certified constructions are PRINT-side existence proofs at toy scale.
- **The closed form** (§6) is the generator f itself: if the five structural facts specify it, the
  print chain has its constructive front end at toy scale; the GAP state (exists, unprintable) is
  exactly "a witness family with no closed form" — the current state of the corpus.

**The honest scope**: the toy's per-s WITNESS/COLLAPSE verdicts are DNF-instrument statements at
fixed n — they are NOT the SIZE(n^k) claims of the trichotomy's rows; the truth table's own closing
line stands: *"the table enumerates the shape of a resolution; it does not decide which row is
true."* No ground-certified receipt exists; the four premises stay priced; the leaf watch measures
the toy's approach to the leaf, never the landing.

---

## THE SUMMARY

- **THE CURVE**: (7,3) CERT, (8,6) CERT, (10,13) CERT, (12,≥28) LB, (14,≥33) LB, (16,≥25) LB —
  every cell cited to its run (§1).
- **THE TESTS**: doubling 2.167 / ≥ 2.154 at the CERT-anchored pairs; log-fit 0.684 bits/n (base
  1.607, R² 0.975) over the CERT points; the polynomial-through-CERT UNDERSHOOTS both comparable LB
  cells (+6.67, +2.00); the CERT-anchored acceleration 0.994 — flat (§2).
- **THE VERDICT**: WITNESS-side strengthens at toy scale — exponentially-structured climb, no
  plateau, alarm QUIET; the LB cells are floors, the n=16 cell censored, three certified points,
  five windows, no P-vs-NP content in either direction (§3).
- **THE WATCH**: the §4 build order per new n, with the three pre-registered alarms (poly-residual,
  doubling-decay, ladder-stall) defined numerically.
- **THE FOUR WATCHABLES**: the growth law measured (§§1–4); OPS's Anti-Checker Hypothesis with the
  corpus's contributions mapped (§5); the closed form constrained by the five structural facts,
  either outcome informative (§6); the WITNESS leaf as the convergence point, the print chain's
  requirements per the truth table, scoped honestly (§7).

**NO P=NP OR P≠NP CLAIM ANYWHERE. The growth law is a WATCHABLE — the trend verdict is about the
toy curve's shape, never about the real question. This file does not stamp the transfer record
(the main session owns `TETHER_VPVNP_TRANSFER_RECORD.md`). Circle.**
