# Q68 + THE CO-MOVEMENT CHECK (Run 1016; the light queued row)

DECIDES:     if the three series co-move on their overlaps -> the wrap's race frame stands unamended; if the growth factors are distinct beyond tier noise or the grids do not overlap -> bank DIFFERENT CLOCKS and draft the dated amendment(s) for the main session's stamp pass (delivered below; A = draft-only, no wrap edit fired by this run)
HOURS:       one light document/arithmetic pass, zero builds, zero census re-fires, zero new sampling; ~35 min of reads + arithmetic on banked JSONs (it tells us the race quote's health, nothing new about the wall itself)
PRIOR CASE:  Run 892 (the clause-(ii) dated-amendment pattern: original preserved, amendment banked, dated); Run 1002 (the band census, the banked counts/rates); Run 886 (the deficit's growth law, the +9.60/+0.93/+8.75 attribution); Run 884 (the gate keying, the proven growing gap)
ANALOGUE:    two ledgers in one firm - the auditor does not let the revenue line's growth rate stand in for the cost line's; each series is read on its own clock before any comparison (here: counts per width vs packing units per window; the analogue buys the category caution, nothing more)
LIMIT:       at 10^6 games the cost is flat - the check is pure arithmetic on already-banked files; its cost does not grow with width (the only width-scaling object, the demand series beyond n = 14, is named and priced, not sampled)

---

## 0. THE QUESTION (stated exactly)

**DO THE WALL'S TWO SIDES CO-MOVE ON THE BANKED DATA** — does the band's growth (the measured, growing failure minority: counts AND rates, Run 1002) co-move with the demand's growth (the accelerating-under-projection hardness bill, Runs 884/901) and with the deficit's proven minimum (Runs 884/898: 4 -> 17 -> 45 -> 53), or do the series move on different clocks (the band's count ratio ~2.32-2.6x/width vs the demand's +9.60/width arithmetic vs the deficit's slower proven minimum)?

Disciplines honored: no Lean builds; no census re-fire; no new sampling; arithmetic on banked data only; the eraseDups ban (unique log `q68_comove_doc.log`); **NO P=NP or P!=NP claims — the kernel is the arbiter**; no edit to `watson_q31_wrap.md`; `TETHER_VPVNP_TRANSFER_RECORD.md` NOT written.

---

## 1. THE THREE SERIES ON THE COMMON WIDTH AXIS (assembled from the banked files)

### (a) THE BAND — the measured, growing failure minority (Run 1002)
Source: `q67_band_out.json` (`census`, keys 6..22; instruments `scripts/q67_band.py` / `scripts/q67_final.py`; companion `watson_q67_band.md`, `q67_growth_out.json`).
**Coverage: widths 13..22 nonzero (the band opens at n = 13); 6..12 count 0. Tier caveats VERBATIM (wrap line 209): 6..19 full-exact; 20 tier-6 exact; 21-22 tier-4 with brackets.**

| n | accepted | fail (band count) | rate | count ratio (n-1 -> n) | rate ratio |
|---|---|---|---|---|---|
| 13 | 3,988 | 2 | 0.0502% | — | — |
| 14 | 8,124 | 18 | 0.2216% | 9.000 | 4.418 |
| 15 | 16,554 | 76 | 0.4591% | 4.222 | 2.072 |
| 16 | 33,609 | 279 | 0.8301% | 3.671 | 1.808 |
| 17 | 68,048 | 688 | 1.0111% | 2.466 | 1.218 |
| 18 | 137,528 | 1,814 | 1.3190% | 2.637 | 1.305 |
| 19 | 277,778 | 4,420 | 1.5912% | 2.437 | 1.206 |
| 20 | 560,749 | 10,699 | 1.9082% | 2.421 | 1.199 |
| 21 | 1,131,324 | 25,208 | 2.2282% | 2.356 | 1.168 |
| 22 | 2,280,240 | 58,437 | 2.5628% | 2.318 | 1.150 |

Tier receipts (byte-checked against the census JSON): 20 tier_depth 6, completion 2,140 cells / 0 FP, 0/300 hidden — EXACT; 21 tier_depth 4, 0/300 FN, 28 FP over the 2,101-cell completion = 1.33% (count bracket [24,880, 25,208], `watson_q67_band.md` line 247); 22 tier_depth 4, 2/300 hidden = 0.67% FN (the hidden-fail estimate ~14,900, the count bracket [~57,200, ~73,300]), 26 FP = 1.31% on the FP-exclusive 1,990 denominator (1.29% on the full 2,016 — a denominator-reading footnote, not a discrepancy in the counts).

### (b) THE DEMAND — the hardness bill 2·s_top(n)+1 (Runs 884/901 keying)
Source: `q53_deficitgrowth_out.json` (consumed verbatim from `q35_curve_out.json`, Run 883's banked reach; Run 884's GATE keying "declared demand 2s+1"; Run 901's word ACCELERATING-UNDER-PROJECTION).
**Coverage: the corpus's killing windows n = 8/10/12/14 (the toy regime's even widths), plus n = 7 (the crossing cell) and a corpus FLOOR at n = 16 (s_top_corpus >= 24, a floor not a datum); s_top is None (not banked) at n = 6, 9, 11, 13, 15, 17 and absent entirely at 18..22.**

| n | s_top | s_top status | demand 2s_top+1 | supply k | deficit d_decl (proven min) |
|---|---|---|---|---|---|
| 7 | 2 | exact (the crossing) | 5 | 5 | 0 |
| 8 | 5 | exact | 11 | 7 | **4** |
| 10 | 12 | exact | 25 | 7 | **17** |
| 12 | 27 | floor | 55 | 10 | **45** |
| 14 | 32 | floor | 65 | 12 | **53** |
| 16 | >= 24 | corpus floor | >= 49 | 14 | >= 35 |

Banked fit lines (Run 886): demand **+9.60/width (R^2 = 0.964)**; supply +0.93/width (0.9266 banked); deficit +8.75/width (R^2 = 0.958); the reach ratios per step **2.50** (+1 width), **2.40**, **2.25**, **1.19** (12->14, the Run-838 floor artifact); the honest projection d(14) >= 97 under the corpus's own ~2x-per-step reach law vs the banked floor 53.

### (c) THE DEFICIT'S PROVEN MINIMUM (Runs 884/898; Run 883's anchor)
**4 -> 17 -> 45 -> 53 at the attested widths n = 8/10/12/14** — banked in `q53_deficitgrowth_out.json` (`anchor_asserted`: windows [8,10,12,14], proven_minima [4,17,45,53]) and restated in the wrap line 326. Arithmetic identity verified here: each deficit = demand − supply exactly (11−7=4, 25−7=18 measured with 17 proven, 55−10=45, 65−12=53).

---

## 2. THE CO-MOVEMENT COMPUTATION (per pair, on the overlap)

### Pair 1: demand <-> deficit (overlap n = 8/10/12/14; four points) — **CO-MOVING**
- Pearson r = **0.9998**; Spearman rho = **1.0** (both monotone).
- The identity checks: 9.60 − 0.93 = 8.67 vs the measured deficit slope 8.75 (the residual the Run-838 floors' non-linearity prices).
- Honest note: near-collinearity is expected by construction (deficit = demand − supply with the supply near-linear at +0.93/width); the pair co-moves because it is one arithmetic, not two clocks. This pair passes.

### Pair 2: band counts <-> band rates (widths 13..22; ten points) — **CO-MOVING directionally, DECELERATING in the rate**
- Spearman rho = **1.0** (both monotone increasing, 13..22); Pearson on raw values 0.784 — the count's exponential outpaces the rate's decelerating relative growth.
- Growth factors side by side: count ratios stabilize **2.318–2.637x/width** (log-linear top window 17..22: slope 0.885/width = **2.42x/width, R^2 = 0.99944**; banked fit `q67_growth_out.json`: top-window factor 2.5238x/width, R^2 = 0.99974); rate ratios fall **4.42 -> 1.15** (log-rate slope 17..22 = 0.183/width, R^2 = 0.987) — the RATE still rises every width but its relative growth is slowing; the COUNT holds ~2.4x/width. Both the size and the density rise (the wrap P-5 verdict), at different per-width factors.

### Pair 3: band <-> demand (the overlap) — **DIFFERENT CLOCKS (grid mismatch); the check banks PARTIAL on this pair**
- The demand series is banked ONLY at n = 7/8/10/12/14 (+ the n = 16 corpus floor); the band is nonzero only from n = 13. **The shared grid is exactly {14}** (one width, and at 12/14 the demand's s_top is itself a floor per `s_top_is_floor`) — a one-point overlap carries no Pearson/Spearman.
- Growth-factor comparison (the substitute test): band counts **~2.42x/width** (top-window log-linear; the banked 13..19 fit 3.43x/width full-window, 2.52x/width top-window) vs the demand's reach **~2.25–2.5x per window STEP of Δn = 2 ≈ 1.5x/width** (the deficit's banked log-fit slope 0.436/width, implied doubling width 1.59) — the factors are **distinct well beyond tier noise** (2.42x vs ~1.5x per width), on different units (carrier fractions vs packing units).
- Verdict: **DIFFERENT CLOCKS** — directionally both sides grow and at the single shared width n = 14 both sit at their banked maxima, but the series do not co-move on a common grid and their per-width growth factors differ by ~1.6x. The band↔deficit pair inherits the same verdict (overlap = {14}).

**HEADLINE VERDICT: the wall's two sides both GROW and both grow through every banked width (direction co-movement holds everywhere measurable), but they DO NOT CO-MOVE ON A SHARED CLOCK on the banked data: the band's count ratio (~2.32–2.64x/width) is a per-WIDTH clock on widths 13..22, the demand's +9.60/width is an absolute-units clock on the killing windows 8/10/12/14 (+the 16 floor), and the deficit's proven minimum (+8.75/width, 4->17->45->53) is the slowest and the most conservative of the three (a proven floor, accelerating under projection: d(14) >= 97 under the corpus's own 2x law vs the banked 53). The wrap nowhere claims a band↔demand co-movement sentence (checked: no sentence in `watson_q31_wrap.md` joins the two within one claim), so no wrap sentence asserts what the data cannot show.**

---

## 3. THE RACE-QUOTE AUDIT (the wrap's sentences, checked line by line)

| # | Sentence (wrap line) | Claim checked | Verdict |
|---|---|---|---|
| S1 | lines 122–125: "The wall is the race between a FIXED loss rate and a DOUBLING demand that accelerates under projection. The demand is the projection. The cap is the theorem. The race is between them, and only one of them is allowed to be real." | (a) "FIXED loss rate": Run 1002 measures the loss NON-UNIFORM across carriers — the losing band's rate grows 0.05% -> 2.56% monotone 13..22, its count ~2.3–2.6x/width; "fixed" holds only on the ~97–99% satisfied majority (the wrap's own P-5, line 209). **The sentence overstates the uniformity — AMENDMENT NEEDED.** (b) "DOUBLING demand": passes within the record's own scope — the banked reach ratios per window step 2.50/2.40/2.25 (the 1.19 at 12->14 the Run-838 floor artifact); scope note banked here: per WIDTH the reach is ~1.5x, "doubling" is per Δn = 2 step (and the keying's own 2s+1 doubling). (c) "The cap is the theorem": consistent (Run 908's slope-exactly-1/2 range theorem; Run 905's zero-exception enforcement). | **S1 FAILS as written (the "FIXED" clause); S1(b), S1(c) pass** |
| S2 | line 114: "the demand's reach-riding curve grows +9.60/width (R^2 = 0.964) against a supply slope of +0.93/width" | Recomputed from the banked windows (11/25/55/65 at 8/10/12/14): slope exactly 9.60, R^2 exactly 0.9640; the banked supply slope 0.9266 -> the quoted 0.93. | **PASS (byte-exact)** |
| S3 | line 209 (P-5): the band counts "13: 2; 14: 18; 15: 76; 16: 279; 17: 688; 18: 1,814; 19: 4,420; 20: 10,699; 21: 25,208; 22: 58,437", the rates "0 -> .05% -> .22% -> .46% -> .83% -> 1.01% -> 1.32% -> 1.59% -> 1.91% -> 2.23% -> 2.56%", "the count ratio stabilizing at ~2.32-2.6x/width" | All ten counts byte-exact vs `q67_band_out.json`; all ten rates match to the quoted rounding (computed 0.0502/0.2216/0.4591/0.8301/1.0111/1.3190/1.5912/1.9082/2.2282/2.5628%); tier caveats match the census JSON (20 tier-6/0 FP/0-300 hidden; 21 tier-4/0-300 FN/1.33% FP; 22 tier-4/0.67% FN/~14,900/1.31% FP on the 1,990 denominator); the late count ratios 2.3182–2.6366 — the stabilized window 19->22 sits inside [2.32, 2.6], the 17->18 ratio 2.637 a rounding hair above the quoted upper — PASS with the rounding note. **ONE COUNT FAILS byte-level: "544,391 carriers" (the 6..19 total) — the census's accepted column sums to 549,419 (the band doc's own §2.1 rows agree); the TOTAL line in `watson_q67_band.md` line 239 is 5,028 low (mechanism consistent with a stale partial n = 19 accepted of 272,750 = 277,778 − 5,028; unverifiable from disk, flagged as hypothesis only).** The 4.69e10 f-eval claim passes (probes 6..19 = 4.689e10). | **S3 PASSES on counts/rates/ratios/tiers; the 544,391 total FAILS — correction drafted** |
| S4 | line 326: "the deficits' proven minimum growing 4 -> 17 -> 45 -> 53 across the corpus's killing windows" | Matches the banked anchor (`q53_deficitgrowth_out.json` anchor_asserted; Runs 883/884/886/898) at exactly n = 8/10/12/14. | **PASS** |

No wrap sentence claims the band's growth and the demand's growth co-move or reinforce (grep: no band↔demand co-occurrence inside one claim row) — nothing to check there beyond S1's "FIXED" clause.

---

## 4. THE AMENDMENT BLOCK (DRAFTED, NOT APPLIED — for the main session's stamp pass per the two-writers law; this run does NOT edit `watson_q31_wrap.md`)

### AMENDMENT Q68-A (the race quote's loss-rate clause)

> **ORIGINAL (preserved verbatim, `watson_q31_wrap.md` lines 122–125):** "The wall is the race between a FIXED loss rate and a DOUBLING demand that accelerates under projection. The demand is the projection. The cap is the theorem. The race is between them, and only one of them is allowed to be real."
>
> **AMENDED (the first sentence amended; the rest unchanged):** "The wall is the race between a loss rate FIXED ON THE SATISFIED MAJORITY and a DOUBLING demand that accelerates under projection — the loss rate is NON-UNIFORM on a measured, GROWING band (Run 1002: the tau > nu minority's count ratio ~2.3–2.6x/width and its rate 0.05% -> 2.56% monotone across 13..22), which does not move the cap (the theorem side) but prices the loss's incidence."
>
> **Provenance:** Run 1016's Q68 co-movement check (this document); data: `q67_band_out.json` census 6..22 (tier receipts per width), `watson_q67_band.md` §2.1–2.2; the amendment pattern: Run 892's (original preserved, amendment banked, dated); the wrap's own P-5 (line 209) already carries the non-uniformity — this amendment aligns the race quote with the wrap's own banked row.

### AMENDMENT Q68-B (the 6..19 carrier total; secondary, a count correction)

> **ORIGINAL (preserved verbatim, `watson_q31_wrap.md` line 209):** "6..19 the FULL-EXACT census (every minimal mask of every size, 544,391 carriers, 4.69e10 f-evals through the banked f)"
>
> **AMENDED:** "6..19 the FULL-EXACT census (every minimal mask of every size, 549,419 accepted carriers — the census's accepted column summed 6..19, agreeing with `watson_q67_band.md` §2.1's own per-width rows; the 544,391 figure is 5,028 low, 4.69e10 f-evals through the banked f)"
>
> **Provenance:** Run 1016's byte-level check: `q67_band_out.json` census accepted 6..19 sums to 549,419 (identical sum from the per-width rows of `watson_q67_band.md` §2.1 and `q67_band_out_full_census_5to19.json`); the same doc's TOTAL line (line 239) carries 544,391 against its own table — an internal inconsistency caught at the byte level, corrected here to the table-summed value.

---

## 5. THE PARTIAL-COVERAGE PRICING (the demand series is incomplete on disk)

The check banks as **PARTIAL** on the band↔demand and band↔deficit pairs. Missing series, named and priced in one line: **the demand's s_top(n) is unbanked at the odd widths 15/17 (None in `deficit_table_all_widths`) and absent at 18..22, and the n = 16 corpus floor (>= 24) is a floor, not a datum — the reach curve beyond n = 14 is the missing series; its completion rides the Q71b-class scaled-sweep dependency (23–24 already priced pending Q71b per the wrap P-5; 15/17..22 not priced on disk), NOT fired here** — this run's disciplines bar the new sampling that would complete it.

---

## 6. WHAT THIS CHECK DOES NOT CLAIM

It compares growth behavior of banked series on a width axis; it asserts nothing about P vs NP, nothing about the kernel's verdicts, nothing not already in a banked file. The band's growing minority does not move the cap's theoremhood (Run 908/905 stand); the demand side remains the classified projection (Run 901's word, enforced); the amendment changes a qualifier's scope, not a verdict's direction.

*Run 1016 stamp pending with the main session (the two-writers law). Log: `C:\Users\Admin\AppData\Local\Temp\opencode\q68_comove_doc.log`.*
