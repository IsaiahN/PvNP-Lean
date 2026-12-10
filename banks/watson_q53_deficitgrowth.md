# Q53 — THE DEFICITS GROWTH LAW (the queue's new question, post-Run 883's
# curve: what is the wall's growth rate, and can any form ladder keep pace)

Written 2026-12-08. Subagent pass, Python only over the banked curve data —
`q35_curve_out.json` (Run 883's own outputs) consumed **verbatim**, no
re-enumeration, no Lean build, no P=NP or P!=NP claim (the growth law is the
TOYS' deficit arithmetic; the filters remain filters). The GATE keying stands
(Run 884): the demand is the declared **2s+1**; the literal/sharp demand
**s+2** is quoted as the COROLLARY column wherever a fit is stated. This file
does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).
Named gap honored: `watson_q48_formladder.md` and `watson_q42`'s context
files were not on disk at pass time (in-flight passes) — their terms are
inherited AS POSED in the queue prompt, and this file prices exactly what
they asked to inherit.

Bank list: `scripts/q53_deficitgrowth.py` -> `q53_deficitgrowth_out.json`,
log `Temp\opencode\q53_deficitgrowth_20261208_114849.log` (two earlier
same-pass logs from the instrument's own debug iterations remain on disk,
unique-named per the no-erase discipline; the FINAL numbers are the
114849 log's — the quadfit RHS-order bug was fixed and re-run), and this
file. Zero new enumeration: every input number below is a field of
`q35_curve_out.json` (the curve_rows, lane1 ceilings, lane2's 80-cell table,
lane3's A_max receipts) or an arithmetic combination of two such fields.

---

## The header

```
DECIDES:     the deficit's growth law across the corpus's killing windows:
             d(n) = 2s_top(n)+1 − k(n), anchored EXACTLY on Run 883's proven
             minima 4 -> 17 -> 45 -> 53 at n = 8, 10, 12, 14 (the anchor
             asserted by the instrument before any fit; the frozen refuter).
             VERDICT: the gap is NOT linear-growing and NOT a clean
             quadratic — it is SUPERLINEAR, DEMAND-PACED, and (under the
             corpus's own banked growth law for the reach curve)
             ACCELERATING: the deficit's measured growth rate is
             ~8.75 budget units per width (linear fit over the four
             anchored windows, R² = 0.958, structured residuals), which
             decomposes EXACTLY as the demand's growth rate (9.60/width,
             R² = 0.964) minus the supply's slope (0.927/width, the banked
             ceiling fit) — 9.60 − 0.93 = 8.67 ≈ 8.75. The attribution is
             NAMED: DEMAND-DRIVEN — at FIXED demand the deficit NARROWS at
             exactly −1.0/width (the toy-regime control s = 8 at
             n = 15/16/17: proven minima 4 -> 3 -> 2, R² = 1.0), so 100% of
             the net growth across killing windows is the demand side's;
             the supply's flatness contributes only a constant −0.93/width
             narrowing term. The reach curve's own growth (~2.3–2.5× per
             window step at the first three steps; the 12->14 ratio 1.19 is
             a Run-838 FLOOR artifact) makes the deficit's growth
             quadratic-or-steeper-consistent and, projected on the corpus's
             own 2×-per-step law, ACCELERATING (the banked 53 at n = 14
             UNDERSTATES: under the growth law s_top(14) >= 2·27 = 54, so
             d(14) >= 97). THE PROJECTION (the route's practical closure
             size): under the declared keying, ANY form whose certificates
             are hypergraph-realized mask structures is capped per carrier
             by the contrastive bound, so the form ladder's total gain over
             the measured k(n) is <= maxUB(n) − k(n) <= 1 packing unit at
             EVERY measured width (headroom 1,1,0,0,1,0,0,0,0,1,0,1) — a
             NON-GROWING bound — while the deficit grows ~8.75/width.
             THE DEFICIT EXCEEDS THE LADDER'S MAX GAIN FROM THE FIRST
             KILLING WINDOW n = 8 ONWARD (4 > 1 measured headroom; 4 > 2
             the structural harvest cap); even granting an
             unattainable-per-structure fantasy gain of floor(n/2) per
             width, the deficit outruns it at n = 10 (17 > 5). Practical
             closure size: n_practical = 8 — every window from 8 onward is
             closed to every form gain priced here; the only declared
             closure cell in the entire measured regime remains n* = 7.
             Q48's interpretation: the form ladder is a TREADMILL, not a
             path. Q42's terms: the two-lane growth divergence is s-paced,
             not n-paced — it inherits the demand-side growth rate
             (demand_slope − 0.93)/width along the corpus's reach curve and
             CONVERGES at ~1/width at fixed s; the divergence must be
             conditioned on the reach curve, not read off n alone.
HOURS:       this pass ~1.5 (the context read + the instrument (~40 lines of
             arithmetic over the banked JSON, seconds of compute) + the two
             debug-and-fix cycles on the quadfit + the bank; no builds, no
             enumeration).
PRIOR CASE:  Run 883 / Q35 (the supply curve EXACT at all 12 widths, the
             contrastive cap maxI(n) <= n−2 exhaustive, the crossing at
             n* = 7, the proven-minima sequence 4/17/45/53 = THE ANCHOR);
             Run 884 (the GATE keying declared: the demand 2s+1, the
             literal/sharp forms the corollary columns); Run 183/816/838 +
             Rung5+Rung6 (the killing reaches: minDNF certs 3/6/13, the
             floors >= 28/33/25 at 12/14/16); the growth-law pass (the
             reach curve ~2× per window step); the banked 80-cell exact
             alpha table (A2); Campaign A/B (the A_max receipts);
             watson_q47_codesign.md (the class-relative ceilings);
             watson_q34_supply.md (the keying-invariant hypergraphs, the
             sharp wit <= size+1 datum).
ANALOGUE:    the demand-paced divergence tradition — supply curves pinned by
             a structural cap vs demand curves growing on their own
             schedule (the antichecker lineage's CEIL(n/2) demand argument
             against a supply that cannot all-contrastivize); the
             fixed-s control is the same move as holding the budget fixed
             to isolate which side moves — the toy regime's own 4->3->2
             narrowing is the supply slope made visible.
LIMIT:       toy scale (n <= 17; every carrier is the decode algebra's own
             string through the banked f); the anchored deficits at
             n = 12/14 are >=-statements (Run 838 floors) so every fit is a
             LOWER-BOUND fit — the true curve is at least as steep as
             reported; the four anchored windows give the linear fit 2 dof
             and the quadratic 1 dof (the quadratic buys R² 0.962 vs
             0.958 — nothing); the reach curve's ratios are read off FOUR
             banked rungs, two of them floors; the projection prices ONLY
             forms whose certificates are hypergraph-realized mask
             structures (A1) — forms outside that class are UNPRICED here
             (R.0.2, named not adopted); the demand pairing at the corpus
             windows is the prompt's pairing (DNF-term budgets under
             circuit demand forms), the mismatch named in Run 883 and
             carried; the wall's core cells (the toy regime s = 8, the
             walls class) are mismatch-free; the sharp column is the
             corollary, the declared 2s+1 stands as the basis.
```

---

## §0 THE ANCHOR (asserted, then fitted)

The instrument asserts, before any fit, that the proven-minimum declared
deficits at the corpus's killing windows reproduce Run 883's sequence
exactly — **4, 17, 45, 53 at n = 8, 10, 12, 14** (demand 2s_top+1 minus the
exhaustive ceiling maxUB; s_top = 5, 12, 27, 32 with the 12/14 reaches
Run-838 floors). The assertion held; every fit below is priced against it.

## §1 THE FULL DEFICIT TABLE (all 12 widths, where defined)

| n | k (EXACT) | maxUB | s_top (banked) | demand 2s+1 | **d_decl** | **d_decl PROVEN MIN** | sharp demand s+2 | d_sharp | d_sharp PROVEN MIN |
|---|---|---|---|---|---|---|---|---|---|
| 6 | 3 | 4 | UNBANKED (named gap) | — | — | — | — | — | — |
| 7 | 5 | 6 | 2 (CERT) | 5 | **0** (the meet) | −1 | 4 | −1 | −2 |
| 8 | 7 | 7 | 5 (CERT) | 11 | 4 | **4** | 7 | 0 | 0 |
| 9 | 8 | 8 | UNBANKED (named gap) | — | — | — | — | — | — |
| 10 | 7 | 8 | 12 (CERT) | 25 | 18 | **17** | 14 | 7 | 6 |
| 11 | 9 | 9 | UNBANKED (named gap) | — | — | — | — | — | — |
| 12 | 10 | 10 | >= 27 (floor) | >= 55 | >= 45 | **45** | >= 29 | >= 19 | **19** |
| 13 | 11 | 11 | UNBANKED (named gap) | — | — | — | — | — | — |
| 14 | 12 | 12 | >= 32 (floor) | >= 65 | >= 53 | **53** | >= 34 | >= 22 | **22** |
| 15 | 12 | 13 | 8 (toy regime) | 17 | 5 | **4** | 10 | −2 | −3 |
| 16 | 14 | 14 | 8 (toy regime; corpus >= 24) | 17 | 3 | **3** | 10 | −4 | −4 |
| 17 | 14 | 15 | 8 (toy regime) | 17 | 3 | **2** | 10 | −4 | −5 |

(n = 16's corpus-regime row: s_top >= 24, so d_decl PROVEN MIN >= 35 — the
wall at the corpus's own reach, inside a window whose toy-regime deficit is
only 3.) The sharp corollary at the corpus windows: **0 -> 6 -> 19 -> 22**
at n = 8/10/12/14 — the SAME demand-paced growth (the sharp demand s+2 rides
the same s_top curve), blocked at 10/12/14, met at 8/15/16/17 (Run 883's
sharp cells).

## §2 (a) THE FIT VERSUS N — the classification

Anchor: (8,4), (10,17), (12,45), (14,53) — the proven minima.

- **Linear fit: d(n) ≈ 8.75·n − 66.5, R² = 0.958**, residuals **+0.50, −4.00,
  +6.50, −3.00** — structured, magnitude 3–6.5 against anchor values of
  4–53: the straight line is a summary, not the law. Including n = 7's meet
  (d = 0) the slope is 8.24, R² = 0.965.
- **Quadratic (LSQ, 4 pts / 3 params / 1 dof left): R² = 0.962** — the
  quadratic buys 0.004 of R² over the linear. NOT evidence of a quadratic
  law.
- **Quadratic through the first three windows predicts n = 14 at 88 vs the
  banked floor 53 — OVERSHOOT**: the rung structure is not a clean
  polynomial in either direction (the 12->14 reach step under-grew its own
  prior steps because s_top's floor only moved 27 -> 32).
- **Log fit: ln d ≈ 0.436·n (R² = 0.90; implied doubling every ~1.6 units of
  n)** — consistent with the corpus's own 2×-per-step reach law, and the
  worst-fitting of the three, but the only one whose SHAPE matches the
  projected curve (below).

**THE CLASSIFICATION: SUPERLINEAR, DEMAND-PACED, ACCELERATING under the
corpus's own growth law.** Not linear-growing (the residuals are structured
and the anchored increments 13 and 28 across 8->10->12 exceed any constant
slope at this scale); not cleanly quadratic (the exact-through-3 prediction
overshoots the fourth point by 35); and the honest projection — the demand
riding the banked ~2×-per-step reach law — makes the deficit MORE than
double per window step: under the growth law, s_top(14) >= 2·27 = 54, so
**d(14) >= 97, against the banked floor 53** — the anchor UNDERSTATES the
wall, i.e., the acceleration, if anything, is steeper than banked. The
between-option honest answer to "linear / quadratic / accelerating":
**ACCELERATING** (superlinear in n; the polynomial form unresolved at four
rungs; the acceleration inherited from the reach curve and conservative in
the banked floors).

**The increments, priced (proven minima):** 8->10: **+13** (demand +14,
supply +1); 10->12: **+28** (demand +30, supply +2); 12->14: **+8** (demand
+10, supply +2 — the floor artifact). The supply adds 1–2 units per window
step; the demand adds 10–30.

## §3 (b) THE ATTRIBUTION — DEMAND-DRIVEN (named)

The decomposition d(n) = demand(n) − k(n) splits the growth rate:

| term | rate per unit n | source |
|---|---|---|
| demand 2s_top(n)+1 | **+9.60/width** (R² = 0.964) over the anchored windows | the reach curve s_top ~2.3–2.5× per window step (ratios 2.50, 2.40, 2.25; the 1.19 at 12->14 is the floor artifact) |
| supply k(n) / maxUB(n) | **+0.93/width** (the banked ceiling fit 0.927·n − 0.91; measured k slope 0.944) | the contrastive cap maxI(n) <= n−2, exhaustive |
| **deficit** | **+8.75/width measured**; identity check 9.60 − 0.93 = 8.67 ✓ | demand slope − supply slope |

**THE ATTRIBUTION: DEMAND-DRIVEN.** The demand's growth rate is **10.4×**
the supply's growth rate at the banked windows. The supply's flatness — the
contrastive cap — is the reason the supply CANNOT RESPOND (it is the ceiling's
cause, Run 883's named object), but the deficit's GROWTH is not supplied by
the cap: the cap's arithmetic contributes a constant **−0.93/width NARROWING
term** (the supply still grows, linearly). Every unit of net growth is the
demand side's.

**THE CONTROL (the cleanest evidence): at FIXED demand the deficit NARROWS.**
The toy regime s = 8 held across n = 15/16/17: the declared proven minima are
**4 -> 3 -> 2**, fit slope **−1.000/width, R² = 1.0** — exactly the supply's
own slope made visible. Hold s fixed and the wall closes at ~1 unit per
width; let s ride the corpus's reach curve and the wall widens at
(demand_slope − 0.93). **The growth law is a statement about s(n), not about
n alone** — this is the term Q42 inherits.

**Corollary lanes (verbatim from the banked tables):**
- **Lane 2 (the 80-cell construction table):** d_decl vs s across all 80
  cells: slope **1.0086 (R² = 0.9981)** — the corpus's own constructions sit
  at supply slope 1 in s against demand slope 2 in s: the deficit grows
  LINEARLY in s (slope ~1) along the construction lane. d_sharp vs s: slope
  0.0086, R² = 0.037 — the sharp deficit is FLAT in s (the EXACTLY-1
  signature, Run 883's finding, reproduced). So: in s, linear divergence
  (declared) / flat (sharp); in n at the killing windows, superlinear
  (declared) / superlinear (sharp: 0 -> 6 -> 19 -> 22). The two readings
  compose: the superlinearity in n is entirely the reach curve's
  superlinearity in n.
- **Lane 3 (the A_max lane):** declared deficit at reach 4 / 8 / 22 / >= 30
  at n = 8/10/12/14 — the same demand-paced superlinear growth on the
  corpus's strongest extractions; the sharp deficit EXACTLY 1 at every
  banked width (Run 883).

## §4 (c) THE PROJECTION — THE ROUTE'S PRACTICAL CLOSURE SIZE

**The assumptions, explicit:**

- **(A1) The form class.** The projection prices forms whose certificates
  are hypergraph-realized mask/packing structures of the keying-invariant
  diffZ hypergraph (the gate measure's counting class). Forms whose
  certificates are NOT such masks are UNPRICED by this projection (R.0.2 —
  named, not silently adopted; the histogram's size structure: the measured
  minimal masks are size 1 and 2 only).
- **(A2) The ceiling is form-invariant.** Under (A1), EVERY carrier of ANY
  kind satisfies the contrastive bound m(z) <= |I(z)| + floor((n−|I(z)|)/2)
  (Run 883: asserted per carrier, 0 violations in ~89 profiles; the |I|
  census EXHAUSTIVE per width). So ANY form's width ceiling is
  **maxUB(n) = 0.927·n − 0.91**, and the form ladder's total possible gain
  over the measured k(n) is **headroom = maxUB(n) − k(n) <= 1 packing unit
  at EVERY measured width**: (1,1,0,0,1,0,0,0,0,1,0,1) at n = 6..17. The
  ladder's gain bound is a CONSTANT-SIZED term — it does not grow with n.
- **(A3) The demand stands as declared:** 2s+1 (the GATE keying, Run 884);
  the sharp s+2 column quoted as corollary.
- **(A4) The reach curve:** the corpus's banked killing reaches, verbatim
  where banked (floors at 12/14 — conservative), with the corpus's own ~2×
  per-step growth law as the projection's demand schedule.

**The closure equation.** A form closes at (n, s) iff maxUB(n) >= 2s+1, i.e.
**s <= (maxUB(n) − 1)/2 ≈ 0.46·n − 0.96** — the closure budget grows ~0.46
per width while the corpus's reaches grow ~2.3–2.5× per window step. The
measured reaches exceed the closure budget from n = 8 on (s_top(8) = 5 > 3)
and the excess grows every window.

**THE PRACTICAL CLOSURE SIZE: n_practical = 8.** The deficit's proven
minimum exceeds the ladder's maximum priced gain from the FIRST killing
window:

| cap on the form ladder's gain | first n where d_PROVEN_MIN exceeds it |
|---|---|
| the MEASURED headroom (<= 1, every width) | **n = 8** (4 > 1) |
| the structural harvest cap (<= 2 per carrier; n − maxI ∈ {2,3,4}) | **n = 8** (4 > 2) |
| the UNATTAINABLE fantasy floor(n/2) per width (never observed; barred per-carrier by the contrastive bound) | **n = 10** (17 > 5) |

And the toy regime is NOT a refuge: at s = 8 the proven minima 4/3/2 at
n = 15/16/17 each exceed that width's headroom (1/1/1) — **even the toy
regime is closed to every priced form gain**. The only declared closure cell
in the entire measured regime remains **n\* = 7** (the exact meet), plus the
sharp corollary cells (8, 15, 16, 17 — and the sharp wall at the corpus
windows 10/12/14 stands at 6/19/22, the same demand pacing). Under the
declared keying there is NO n >= 8 at which any priced form closes the meet;
under even the most generous unpriced-gain fantasy the route dies at n = 10.

## §5 WHAT IT MEANS — Q48'S INTERPRETATION AND Q42'S TERMS

**Q48 (the form ladder): PATH OR TREADMILL — TREADMILL.** The ladder's total
headroom is bounded by a non-growing constant (<= 1 measured everywhere,
<= 2 structural per carrier), while the wall widens at ~8.75 units per width
and, under the corpus's own reach law, more than doubles per window step
(d(14) >= 97 projected vs 53 banked). A form ladder with ANY bounded gain
per rung loses the race at EVERY window from n = 8 on; the gap between the
ladder's gain rate (~0–1 per width, non-growing) and the deficit's growth
rate (~8.75 per width, accelerating) WIDENS. Richer forms cannot outpace
the deficit's growth — every form fights a widening gap. The ladder's only
honest role is the one Run 883 already banked: harvesting the ≤ 1-unit
headroom INSIDE a proven-blocked regime (e.g., the toy regime's 2 at n = 17
is the floor no priced form can go below).

**Q42 (the two-lane growth divergence): the divergence inherits the
DEMAND-SIDE pacing, and it is s-paced, not n-paced.** The two lanes diverge
at rate (demand_growth_rate − 0.93)/width along the corpus's reach curve —
an accelerating divergence — and CONVERGE at ~1/width at fixed s (the toy
regime's 4->3->2). Q42's growth question must therefore be conditioned on
the reach curve s(n): read against n alone, the divergence's sign is not
even stable (fixed-s narrows, corpus-reach widens). The growth divergence's
terms: supply slope +0.93/width in n and +1 in s; demand slope 0 in n at
fixed s and ~2.3–2.5× per window step along the reach curve.

---

## The refuters (pre-registered / honored)

1. **The frozen refuter (as posed — HONORED, and it anchored everything).**
   "Fits claimed without the killing windows' exact proven minima are
   unpriced; the 4/17/45/53 sequence is the anchor." The instrument asserts
   the anchor before fitting (§0) and every fit is stated against it; the
   GATE keying declared (Run 884) is used throughout — the demand 2s+1 as
   the basis, the literal/sharp s+2 column quoted as the corollary at every
   stated fit (§1's table, §2's sharp row, §3's lane-2 sharp slope 0.0086,
   §4's sharp corollary cells).
2. **The lower-bound refuter (fired, in the fit's favor).** The n = 12/14
   reaches are Run-838 FLOORS, so the anchored deficits 45/53 are
   >=-statements and every fit is a LOWER-BOUND fit. The refuter's test:
   does any conclusion DEPEND on the floors being tight? No — the
   classification (superlinear, demand-paced) and the projection (n = 8)
   are both CONSERVATIVE: under the corpus's own 2× growth law the n = 14
   deficit is >= 97, steepening the curve; the n = 8 crossing needs only
   the n = 8 numbers, which are EXACT (s_top(8) = 5 CERT, k(8) = 7 EXACT,
   maxUB(8) = 7 attained).
3. **The decomposition refuter (quiet).** The attribution's identity
   (deficit growth = demand slope − supply slope) was checked numerically:
   9.60 − 0.93 = 8.67 vs the measured linear slope 8.75 — agreement within
   the fit noise, and the fixed-s control (−1.000/width, R² = 1.0) prices
   the supply term independently. A violation (e.g., the supply slope
   differing between regimes) would have broken the attribution — none
   fired.
4. **The form refuter (carried, R.0.2 — NAMED, binding on §4).** The
   projection prices ONLY forms whose certificates are hypergraph-realized
   mask structures (A1). A form outside that class is not priced here — the
   projection does not claim to bound it; the named open sub-question from
   Run 883 (WHY no carrier is all-contrastive — measured, not proven)
   bounds how far A2's per-carrier cap could ever be pushed, and it is
   already exhaustive over ALL accepted carriers of ANY kind.
5. **The sampling refuter (quiet).** Zero new enumeration: every input is a
   banked field of `q35_curve_out.json` (Run 883's exhaustive census,
   exact-k table, 80-cell lane, A_max lane). No verdict here rests on an
   unclosed sample; the four-rung fits are flagged with their dof (linear
   2, quadratic 1) and the quadratic is explicitly NOT banked as evidence.
6. **The transcription refuter (quiet).** The instrument reads
   `k_lower`/`maxUB`/`s_top`/lane rows verbatim by field name; the anchor
   assertion (4/17/45/53) and the toy-regime assertion (4/3/2) both passed
   against the banked JSON — the deficit table's numbers reproduce Run 883's
   §4 table byte-for-byte where the two overlap (4, 17, 45, 53; 4/3/2; the
   sharp 0/6/19/22 at the corpus windows).

## The honest boundary

No P=NP and no P!=NP claim of any kind; the growth law is the TOYS' deficit
arithmetic (the decode algebra's own strings at widths 6..17) — the filters
remain filters. The classification "accelerating" is a statement about four
banked rungs (two of them floors) plus the corpus's own banked reach-growth
law — it is a LOWER-BOUND classification, not a theorem about all n; the
n = 6/9/11/13 windows carry no banked killing reach (named gap, carried) and
their rows feed only the supply side. The projection prices only mask-class
forms (A1); richer-certificate forms are unpriced, and the contrastive
cap's CAUSE (why no carrier is all-contrastive) remains Run 883's named
open sub-question — measured, not proven. The demand pairing at the corpus
windows is the prompt's pairing (DNF-term budgets under circuit demand
forms) — mismatch named in Run 883 and carried; the wall's core cells (the
toy regime s = 8, the walls class) are mismatch-free. The watson_q48 and
watson_q42 context files were not on disk at pass time (in-flight passes);
their terms were inherited from the queue prompt as posed. The corpus's own
construction lane diverges only LINEARLY in s (slope ~1) — the
superlinearity claimed here is the n-direction along the reach curve, and
the two statements are different axes, not a contradiction. Prior cases:
Run 883 (the curve, the cap, the crossing), Run 884 (the GATE keying),
Run 183/816/838 + Rung5+Rung6 (the reaches), the growth-law pass (the reach
curve's 2× law), A2 (the 80-cell table), Campaign A/B (the A_max receipts),
Q47/Q34 (the class-relative ceilings and the hypergraphs). This file adds:
the deficit's growth law (superlinear, demand-paced, accelerating-under-
projection), the attribution (demand-driven; the supply's flatness
contributes a constant narrowing term), and the practical closure size
(n = 8; the form ladder is a treadmill). TETHER_VPVNP_TRANSFER_RECORD.md
NOT written (the main session stamps). Circle.

Run artifacts: `scripts/q53_deficitgrowth.py` (the instrument: pure
arithmetic over the banked JSON), `q53_deficitgrowth_out.json`,
`Temp\opencode\q53_deficitgrowth_20261208_114849.log` (the final log; two
earlier same-pass debug logs unique-named on disk per the no-erase
discipline), this file. NO LEAN BUILD.
