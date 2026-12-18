# Synthesis — candidate 2's C4 failure structure, the PRICED-NOT-PROMOTED stamp, and what C4 contributed

- DECIDES: main-session synthesis over CR/CS/CT/CU (Runs 1623–1626), prompted by user review of the candidate-2 report. Three questions: (1) did the four tests fail for one reason or four? (2) what does PRICED-NOT-PROMOTED mean precisely? (3) what did C4 contribute, if anything? NOT a new source pass, NOT a receipt, NOT a verdict about the atom. No averaging; each answer stands on its own rows.
- PRIOR CASE: CR 1623 [law], CS 1624 [space], CT 1625 [witness], CU 1626 [gates], C4 kill-map row [Tal CCC 2017 / LMN], Runs 1552 [FOI control], 1613 [CJ break map], route ceiling.
- LIMIT: no P=NP or P!=NP claim, no circuit lower bound (route ceiling), no collapse, two grades never merged; a named failure cause is not a receipt; NOT FOUND never ABSENT, NOT SEARCHED never ABSENT; kernel arbiter.

## 1. TETHER — verbatim, before any answer

- **Fig 1 :22** — "Aggregating across slots is how a live signal disappears into an average."
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool." → all four tests draw on the single Tal/LMN C4 row; agreement among them is one pool, not four confirmations.
- **Fig 9 :55-58** — "a case in two conditions is not a harder case of either... becomes a specific compound." → where causes differ, name the compound, do not merge the counts.
- **Fig 8 :39** — "a search that finds nothing is never a proof of absence."

## 2. Q1 — one failure or four? Neither; a three-test cluster plus two distinct causes

Per-test cause, read from the artifacts (not re-derived):

| Test | Named failure cause | Coordinate |
|---|---|---|
| CR (law) | genuine size⇒bounded-envelope law but `log^{d−1} m` index ties the envelope to size **and depth**; vacuous at unbounded / polylog depth | depth → grade |
| CS (space) | envelope finite/ordered only for **constant d**; degrades to vacuity, not a space in algorithm size *s* | depth → grade |
| CT (witness) | restricted-class witness; **PASS-1 holds only inside AC⁰**, PASS-2 fails at general grade; needed witness = cheapness that does not degrade with depth | depth → class/grade |
| CU (gates) | G5 general-grade fails (same `log^{d−1} m` vacuity); **G2** fails non-algebrizing (Fourier/algebraic = AW-excluded technique); **G6** fails right terminus (AC⁰ only, **TC⁰ ceiling — MAJORITY ∈ TC⁰**, degree measure is a filter, not a separator) | G5: depth → grade; **G2: technique-excluded**; **G6: wrong terminus** |

**Answer:** three tests (CR/CS/CT) plus CU's G5 fail on **one shared structural coordinate** — depth-restriction becoming grade-vacuity. CU additionally carries **two distinct causes**: G2 (algebrizing, excluded by the AW barrier row) and G6 (wrong terminus TC⁰, a different banked fact — MAJORITY ∈ TC⁰). So the failure is **a cluster of one cause across four tests plus two independent causes in one test** — not four independent failures, not one uniform failure.

**Evidence-axis fence (separate from the cause axis):** all four tests draw on the single Tal/LMN C4 row (Fig 2 :40), so they count as **one pool, not four witnesses**. G2 and G6 invoke additional banked barrier rows (AW / BGS / RR, MAJORITY ∈ TC⁰), but those are *different criteria* on the same candidate, not independent confirmations that C4 fails. Cause-count and witness-count are different quantities; neither is inflated here.

## 3. Q2 — definition of PRICED-NOT-PROMOTED

A three-part stamp, situated between "nearest miss" and "lead":

1. **PRICED** — the gaps and costs of the candidate were **named** per test (depth index, constant-d boundedness, restricted-class witness, six-gate disposition with TC⁰ terminus).
2. **NOT PROMOTED** — the candidate **did not pass the four tests** at general grade; it is not a receipt and not a general-grade field.
3. **Lead distinction** — the rooms named a **frame type** to seek (e.g., a size-only envelope at general grade; a size-respecting bounded space for all PPT; a witness whose cheapness does not degrade with depth) but **not a specific frame with a kernel-build gap**. So it does **not** rise to LEAD status (cf. the three crossings CH/CG/CF and the F4 OUTWARD import, which named a specific target). It stays a priced miss with a named search direction.

## 4. Q3 — what C4 contributed (named residuals, not "folded into PRIOR CASE")

| From | Contribution (substantive, reusable) |
|---|---|
| CR | the **grade partition** stated per object; the **depth-restriction index** named (`log^{d−1} m` ties envelope to size and depth); the **vacuity-at-polylog-depth reason** fixed (Fig 3 :22-23) |
| CS | the per-coordinate price distinction — **S alone cannot discharge the ∀**; boundedness indexed by (d, m) vs. required boundedness in algorithm size s |
| CT | the **effect-terms description of the needed residual R**: a witness whose cheapness does not degrade with depth, whose verifier cannot produce what it checks at a fixed explicit family, plus the **shadow test** that would admit it |
| CU | every gate's **failing coordinate typed per object** with actor/currency/anchor; the **terminus failure separated from any separator claim**; the **TC⁰ ceiling** named as a filter, not a separator |

So C4 contributed a **typed failure-coordinate map**, not just a negative: the depth→grade vacuity coordinate, the AW technique-exclusion, the TC⁰ wrong terminus, an effect-terms spec of the missing witness, and an admission shadow test. These are the residuals that CV/CW's PRIOR CASE should name specifically, not merely cite as "C4 residuals."

## 5. What this does not do

No receipt, no grade crossing, no slot fill. C4 remains PRICED-NOT-PROMOTED; the atom remains OWED. This synthesis sharpens the *account* of a banked failure; it is not traction toward the atom (five-failures item 5 checked).

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). THE KERNEL IS THE ARBITER.
