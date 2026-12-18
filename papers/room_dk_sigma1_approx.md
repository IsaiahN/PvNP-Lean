# ROOM DK — the sigma_1 no-OWF approximator (candidate 5d, algorithm side 1)

**Said first: an OWED item is not a receipt. Closing this component gives only Pessiland's exclusion — an OWF CONDITIONAL on average-case hardness — NOT slot (ii)/(iii), not an unconditional OWF.**

## Five-line header (verbatim from ROOM DK, room_registrations.md :1364-1368)

```
- DECIDES: WATSON pass on ONE component: the sigma_1 approximator under NO OWF, Run 1440 standing OWED. Verbatim: 'the no-OWF approximator at sigma_1 is Run 1440 standing OWED'; and Run 1440: 'OWED - a sigma_1 approximator under NOT OWF [equivalently a polylog improvement]'. TASK: is the sigma_1 no-OWF approximator still OWED, and what exactly would discharge it (the polylog improvement at l^{1-o(1)})? Per object actor/currency/anchor, never averaged. FENCES: an OWED item is not a receipt; under NOT OWF GapLearn in HeurBPP at O(l) is HELD; closing gives only Pessiland's exclusion; NOT FOUND never ABSENT, two grades never merged, no P/NP claim, route ceiling, kernel arbiter. HONEST CEILING before search: SIGMA1-APPROXIMATOR-STILL-OWED-IN-OPENED-SOURCES with the discharge condition named; no existence/impossibility. A = B -> do not run it.
- HOURS: one document/source pass over banked rows; opened primaries only where ambiguous; failures NOT SEARCHED never ABSENT.
- PRIOR CASE: Run 1440 [sigma_1 approximator OWED, polylog improvement, HELD rows], Run 1587 [algorithm-side OWED], Run 1431 [Pessiland exclusion only], route ceiling.
- ANALOGUE: a step still missing one rung - the rung is named, the step is not taken [actors / currency / anchor = sigma_1 approximator / polylog factor / the OWF absence].
- LIMIT: no P!=NP claim, no circuit bound, no collapse, two grades never merged; no kernel build; scratch under C:/Users/Admin/Documents/PvNP-thread/ only.
```

## Honest ceiling (stated before search, held throughout)

**SIGMA1-APPROXIMATOR-STILL-OWED-IN-OPENED-SOURCES**, with the discharge condition named:

> The component is discharged exactly by exhibiting/proving a **sigma_1 approximator for the minimum description length of programs in agnostic learning under NOT OWF** — i.e. an improvement of the no-OWF learner's approximation factor from the algorithm endpoint **O(l)** to the hardness endpoint **l^{1-o(1)}** (Revision #1, ECCC TR26-052, 23 Jun 2026) or equivalently **l/polylog l** (original, 7 Apr 2026), for **every polynomial-time samplable distribution**. By HN26 Thm 1.5 / Cor 1.6 this is *exactly equivalent to closing the gap and ruling out Pessiland* (hard at sigma_1 AND easy at sigma_2 = C*l). The two endpoint versions are registered side by side, never merged.

No existence claim, no impossibility claim. A sigma_1 approximator under NOT OWF is NOT FOUND in the opened sources — that is NOT ABSENT (Fig 8 :39, quoted below).

## A != B check

- **A** = "still OWED, with the discharge condition now named precisely" (the ceiling above); **B** = "discharged — a source actually supplies the sigma_1 approximator / the gap is closed."
- These are different acts: A keeps the atom open and prices the next piece; B would bank a *conditional* Pessiland exclusion. A != B, so the pass is worth running.
- A second guard: **"closing gives Pessiland's exclusion" != "slot (ii)/(iii) discharge."** Closing yields an OWF conditional on "NP hard on average", never an unconditional OWF (Runs 1431/1440/1587). Keeping these apart is the fence against a receipt claim.
- If the only possible outcome were "still OWED" regardless of evidence, A = B and this would be repetition (five-failures guard #5) — do not run. The fresh primary read below distinguishes the outcomes, so the pass proceeds.

## QUESTION

Is the sigma_1 no-OWF approximator (Run 1440 OWED) still OWED, and what exactly would discharge it — the polylog improvement at l^{1-o(1)}? Decided per object, actor / currency / anchor, never averaged.

## DOMAIN CENSUS (before any figure line is chosen)

**R by arity · symmetry · scale:** the residual R = "algorithm-side factor stuck at O(l) under NOT OWF".
- *Arity*: the factor is a binary **comparison** between two quantities — hypothesis length l/s and the sample/action budget (Fig 9 :22). The learner is a 2-place relation (D, samples) -> h; the premise is an iff between hardness and OWF-existence.
- *Symmetry*: the comparison bond ⋛ is **non-symmetric** (Fig 12 :88 "no"); swapping hypothesis length and sample budget changes the thing being priced. The two currencies are not interchangeable (Fig 12 :125-130).
- *Scale*: step (one sample / one hypothesis) -> game (learner vs samplable D) -> level (algorithm factor vs hardness factor) -> seat (kernel arbiter).

**Domains (actors / currency / anchor), one line each — never averaged:**

| Object | Actors | Currency | Anchor |
|---|---|---|---|
| O1 — the sigma_1 approximator (no-OWF learner) | the agnostic learner h / its universal-extrapolation construction | samples + time (actions) | HELD: under NOT OWF, GapLearn in HeurBPP at O(l) for every samplable D (Run 1440) |
| O2 — the factor / comparison | the comparison bond ⋛ between l/s and samples; rev.0 ℓ/polylog ℓ vs rev.1 ℓ^{1-o(1)} | **bits** (MDL of the relation) and **actions** (samples) — two currencies, never summed (Fig 12 :125-130) | Fig 12 :85-89 / :99-102: the factor is a threshold relation priced by MDL on the relation |
| O3 — the OWF-absence premise / endpoints | NOT OWF premise; the hardness side | hardness (NP-hard l/polylog l Thm 1.8; coAM C·l Thm 1.9) | Thm 1.5 iff; Cor 1.6 Pessiland iff hard at sigma_1 AND easy at sigma_2 |

- **Partition or union?** O1 ∩ O3 is a **union**, not a partition: both conditions bind at once (a sigma_1 approximator *under NOT OWF*). It is a compound with its own loop — the discharge compound (Fig 9 :54-57). O2 is the shared field between O1 and O3 (Fig 10 seam).
- **Order by dependency (Fig 3):** O3 (premise + endpoints) -> O2 (factor/currencies) -> O1 (learner improvement) -> O1 ∩ O3 (discharge compound). Upstream first; a reading taken below a break is a reading of nothing.

## TETHER (primary — quoted verbatim BEFORE verdicts)

**Fig 12 :85-89** — the factor is a comparison bond:
```
  85  ⋛
  86  comparison
  87  a threshold relation between two quantities
  88  no
  89  is it about which is larger, rather than both being present? Yes.
```
→ O2: the l-factor is a *threshold relation*, not a mere quantity; it decides O2's currency (a comparison of two quantities), not O1's runtime.

**Fig 12 :99-102** — the factor priced by MDL on the relation:
```
  99  A bond costs what it could have been, and nothing more.
 100  The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available. With one bond type the term is zero, and it rises
 101  as the vocabulary of bonds grows, and only then. A bond that costs nothing is a bond that carries nothing, which is the flat case.
 102  Which is the same bargain as the term itself, one level in: Rissanen's minimum description length applied to the relation rather than to the operands.
```
→ O2: the polylog factor is the *price of the comparison in bits* (MDL on the relation). It prices description bits, not sample/action budget.

**Fig 12 :125-130** — two currencies, never summed:
```
 125  A composition costs in two currencies, and they do not add.
 126  Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them
 127  and will not notice the shortfall. It proposes arrangements it cannot afford to test, and the budget is what decides how much of the space is reached at all.
 128  The two readings come apart in both directions. A long chain of cheap parts is expensive to describe and may cost one action to refute. A short arrangement
 129  over a costly operand is cheap to state and may take a whole budget to settle. Neither figure predicts the other, so both are read or the choice is made blind.
 130  Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart.
```
→ O2 and the union: hypothesis length (bits) and samples (actions) are two readings; the O(l) and l^{1-o(1)} factors must not be averaged into one number.

**Fig 6 :23** — wall-moving is import:
```
  23  No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs.
```

**Fig 8 :39** — not-found is not absence:
```
  39  So a search that finds nothing is never a proof of absence.
```
→ O1/O2: the polylog improvement NOT FOUND in opened sources is never ABSENT; OWED stays OWED.

**Fig 9 :60** — filters vs witnesses:
```
  60  Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict.
```
→ O1: the O(l) coAM/HeurBPP guarantee is a *filter/bound*; the sigma_1 approximator is the *witness*. A bound must not hand the discharge verdict.

**Fig 2 :40** — one evidence pool (the required single witness check):
```
  40  disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool
```
→ Run 1440, Run 1431, Run 1587 and this pass all read the same HN26 line; their agreement that the algorithm side is OWED is **one** evidence pool, not two independent confirmations. No second witness is banked.

### Strain tests (per object; re-census where strained)

- Fig 12 :85-89 / :99-102 govern **O2's factor** (comparison / bits), strain-free. Applied to O1's **action** cost (sample budget) they are strained — they price description bits, not actions; do not use them to price the learner's runtime.
- Fig 12 :125-130 governs the **two-currency** split, strain-free for O2 and the union. Using it to merge the O(l) and l^{1-o(1)} factors into one averaged quantity would be a strain — they are kept apart.
- **Fig 6 :23 strained for the improvement itself**: the polylog improvement is a **mint** (a composition/algorithm improvement inside the learner's closure), not a wall-moving import, so Fig 6 :23 must NOT be used to declare it unreachable. Re-census: for the *improvement* the governing line is Fig 8 :39 / Fig 9 :60 (not-found != absence; witness needed); for the *question of an unconditional OWF (slot ii/iii)* Fig 6 :23 governs correctly — that would move the wall and requires an import, which closing the factor gap does not supply. Strain recorded, not papered over.
- Fig 8 :39 and Fig 9 :60: strain-free for O1/O2 — govern search-vs-absence and filter-vs-witness, exactly the quantities at issue.
- Fig 2 :40: strain-free — governs evidence-pool independence, exactly the banked-row agreement at issue.

### Triangulation

Low-overlap figures agree on the verdict: Fig 12 (factor is a comparison / two currencies), Fig 8 (not-found != absence), Fig 9 (filter != witness), Fig 6 (mint vs import), Fig 2 (one pool). **Triangulated at the figure level**, but the *world-level* support is a single evidence pool (HN26), so it is **one witness**, not corroboration by independent frames. No figure names the l-factor, CMMSA, coAM or OWF directly — that part is a GAP for Isaiah, not a licence for the world to decide.

## WORLD (secondary — corroboration only; opened source + banked rows)

- **ECCC TR26-052 report page, opened this pass (18 Dec 2026)** — Shuichi Hirahara, Mikito Nanashima, *A Sharp Characterization of Pessiland*, ECCC 2026. Rev. #1 abstract (23 Jun 2026), verbatim: "Pessiland is ruled out if and only if the small quantitative gap in approximation factors $\ell^{1-o(1)}$ and $O(\ell)$ is closed." Original abstract (7 Apr 2026), verbatim: "Pessiland is ruled out if and only if the small quantitative gap in approximation factors $\ell/\mathrm{polylog}(\ell)$ and $O(\ell)$ is closed." "Changes to previous version", verbatim: "We identified a technical flaw in the original proof of Lemma 5.10. The revised version recovers the main result (i.e., the sharp characterization of Pessiland) using different PCP machinery and a simpler proof. In the revised version, the theorem is established in the regime where $\ell$ is a sufficiently large constant, rather than in the small-superconstant regime claimed in the previous version." → **Predicts** the discharge condition exactly (gap close); corroborates Fig 12's "factor is a comparison priced in bits" and Run 1440's OWED. The two endpoint versions are kept side by side (provenance trap, Run 1587).
- **HN26, STOC 2026 / ECCC TR26-052 rev.1** — banked primary read at Run 1440 (§3), **not re-opened this pass**: Thms 1.3, 1.5, 1.8, 1.9, 1.10; Cors 1.4, 1.6; §1.3 barriers. Thm 1.5: NP-hard-on-average iff hard at sigma_1; OWF iff hard at sigma_2 = C·l. Cor 1.6: Pessiland iff hard at sigma_1 AND easy at sigma_2. Thm 1.8: NP-hard at l/polylog l. Thm 1.9: coAM at C·l. → Predicts HELD rows; corroborates figures.
- **HN23, FOCS 2023 / ECCC TR23-100** — banked at Run 1440 (Thm 2.3, the no-OWF agnostic learner); **not re-opened**: the O(l) algorithm endpoint. → Predicts the O(l) filter; corroborates O1 HELD.
- **IL90 "Proposition 1"** — banked fifth provenance cell: claims without proof the no-OWF / average-case Q^t approximation equivalence. → historical precedence of the OWED item, not a receipt.
- **Atserias–Muller 2025**, arXiv 2503.24061 — cited from Run 1587, **NOT re-screened as reach**: magnification terminus NP not subset NC1, a circuit lower bound — a **route ceiling**, not a close.
- Fresh body reads of HN26 rev.1 PDF / HN23 bodies this pass: **NOT SEARCHED** (banked rows are unambiguous; HOURS = one pass over banked rows). NOT SEARCHED never ABSENT.

No world source supplies the sigma_1 approximator. A world conflict would send us back to the census; there is none; the verdict stays with the figures.

## PER-OBJECT VERDICT (never averaged)

| Object | Verdict | Content |
|---|---|---|
| O1 — sigma_1 approximator / learner | **OWED (still)** | HELD: under NOT OWF, GapLearn in HeurBPP at O(l) for every samplable D. NOT FOUND (never ABSENT): any source improving O(l) to sigma_1. REVERSED BY: a sigma_1 approximator under NOT OWF; averaging/derandomizing the coAM protocol to sigma_1; sigma_1-hardness implies sigma_2-hardness (contrapositive); an exact-factor theorem; a relativizing barrier (would push toward UNREACHABLE). NOT reversed by NP-within-coAM collapse, an oracle separation, or a finite-band census (Run 1440). |
| O2 — factor / currencies | **OWED (endpoint reconciliation); HELD (grammar)** | HELD: factor is a comparison bond priced in bits; bits/actions do not add. OWED: exact endpoint — rev.1 ℓ^{1-o(1)} / ℓ sufficiently large constant vs original ℓ/polylog ℓ / small-superconstant; registered side by side, never merged. |
| O3 — premise / endpoints | **HELD (rows) + OWED (relativization)** | HELD: Thm 1.5 iff, Thm 1.8 NP-hard l/polylog l, Thm 1.9 coAM C·l, Cor 1.4 DistNP-complete, Cor 1.6 Pessiland iff. OWED: whether the improvement relativizes (HN26 §1.3 open; Wee-oracle h^O convention settled OWED at Run 1444). UNREACHABLE (named readings / route ceiling): closing worst-case interval at hard end (forces NP within coAM), improving coAM to P, magnification — none banked. |
| O1 ∩ O3 — discharge compound | **OWED** | A sigma_1 approximator under NOT OWF = the polylog improvement = the gap close. Closing gives ONLY Pessiland's exclusion (conditional "NP hard on average => OWF"), NOT slot (ii)/(iii). An OWED item is not a receipt. |

**Whole-component verdict:** SIGMA1-APPROXIMATOR-STILL-OWED-IN-OPENED-SOURCES. The discharge condition is named; the improvement is not banked. Cost if wrong: a conditional OWF receipt would be claimed where only a tighter premise-side pin exists (Fig 2 :42: buy independence in proportion to the cost of being wrong). Undoable: yes — no receipt stamped. Reversed by: the REVERSED-BY list on O1 above.

## Six-question audit (run after the loop, in order)

1. **Where did you start, and how far have you come?** Started with residual "sigma_1 approximator OWED, discharge vague". Now: status **unchanged (still OWED)**, but **narrowed** — discharge condition named exactly, both endpoint versions pinned verbatim from a fresh primary, provenance trap re-confirmed. Not widened.
2. **What traction has been found?** HELD rows reproduced (O(l) in HeurBPP for every samplable D; Thm 1.5 / 1.8 / 1.9 / Cor 1.4 / 1.6). Refused terms with what refused them: "O(l) is optimal under NOT OWF" refused as worst-case-only (Run 1440); "closing gives an unconditional OWF" refused (slot ii/iii, Runs 1431/1440/1587); endpoint merge refused (Run 1587 provenance trap).
3. **What is still open, and what would close it?** O1 — closed by a sigma_1 approximator under NOT OWF / polylog improvement / coAM->sigma_1 derandomization; O2 — closed by an exact-factor theorem settling rev.0 vs rev.1 and the ℓ-regime; O3 — closed by a relativizing proof or barrier (HN26 §1.3); union — closed by the gap close (Pessiland exclusion only).
4. **What did the aggregate surface?** Unbundled, one per line: (a) the factor's value (ℓ/polylog ℓ vs ℓ^{1-o(1)}); (b) the learner's improvement O(l)->sigma_1; (c) coAM->P protocol; (d) the ℓ-regime (large constant vs ω(1)); (e) relativizing or not; (f) Pessiland exclusion vs slot (ii)/(iii); (g) provenance (original vs rev.1).
5. **What is each one's status?** *Must remain true*: HELD iff rows, two-currency split, not-found != absence, one evidence pool. *Possibly true*: a sigma_1 approximator exists; the improvement relativizes / does not; an exact factor is provable. *Excluded*: unconditional OWF from closing; O(l)-optimality under NOT OWF; NP within coAM as a route (ceiling).
6. **Which of them is a room?** The **discharge compound** (a sigma_1 approximator under NOT OWF — the polylog improvement) is neither forced nor excluded: it is the one open room and the smallest live piece. (a)/(d)/(g) fold into its endpoint specification; (c)/(e) are separately named OWED faces, not new rooms this beat; (f) is a fence, not a room.

## Five-failures check

1. **Renamed closure** — Closure searched: the sigma_1 approximator alone (registration). Atom hoped for: OWED disposition + discharge condition. Risk flagged: Run 1440 and Run 1587 already banked the algorithm-side OWED, so this is near the repetition boundary; it is **counted as ONE reading, not new reach**, distinguished only by a fresh primary (ECCC page) that pins both endpoint versions and the flaw note. A second pass on this closure would be A = B — do not run. Not a renamed closure; not spent twice.
2. **Anchor read too narrowly** — Anchor is the literature's theorem statements + figure lines; no formal/kernel receipt demanded of a citation claim. Kernel arbiter retained for any eventual landing. Currency matched to claim (empirical/citation for the world, figures for the verdict). Two grades unmerged: worst-case/average-case, rev.0/rev.1, conditional/atom.
3. **Inert vocabulary** — Every framework term used maps to a figure and a deciding step: comparison bond (Fig 12 :85-89, O2), MDL-on-relation (Fig 12 :99-102, O2), two currencies (Fig 12 :125-130, O2/union), mint vs import (Fig 6 :23, strain test), not-found!=absence (Fig 8 :39, O1), filter vs witness (Fig 9 :60, O1), one evidence pool (Fig 2 :40, triangulation), route ceiling (Atserias–Muller, O3). No deletable term retained.
4. **Pricing that is descriptive** — The "polylog improvement" is priced: *unit* = approximation factor in ℓ; *count* = one polylog factor from O(ℓ) to ℓ/polylog ℓ (rev.0) / ℓ^{1-o(1)} (rev.1); *source* = HN26 abstract endpoints opened this pass; *arithmetic* = gap closes iff the two factors meet (Cor 1.6). Bits and actions are NOT summed (Fig 12 :125-130). Circuit-LB terminus is explicitly left unpriced as a close (route ceiling).
5. **Repetition as traction** — This pass re-derives Run 1440's OWED but with a fresh primary that pins both version factors and the "Changes to previous version" note verbatim; banked as ONE reading, not counted as reach. No new room claimed beyond the already-named discharge compound. Guard #1/#5 satisfied.

## NEXT PIECE

The discharge compound itself, named and not run: **prove or exhibit a sigma_1 approximator under NOT OWF** — the polylog improvement of the no-OWF learner from O(l) to the hardness endpoint (ℓ/polylog l or ℓ^{1-o(1)}), for every polynomial-time samplable distribution. It is discharged by any one of Run 1440's REVERSED-BY items: (i) a sigma_1 approximator under NOT OWF; (ii) averaging/derandomizing the coAM protocol to sigma_1 (route-ceiling-fenced: coAM->P); (iii) a proof that sigma_1-hardness implies sigma_2-hardness (contrapositive); (iv) an exact-factor theorem settling rev.0 vs rev.1 and the ℓ-regime; or (v) a relativizing barrier / proof resolving HN26 §1.3 (Wee-oracle h^O convention settled OWED at Run 1444). Each is a distinct question, one loop each; none is a receipt. Discharge yields **only Pessiland's exclusion**, never slot (ii)/(iii).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO P=NP OR P!=NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). TWO GRADES NEVER MERGED. NOT FOUND NEVER ABSENT, NOT SEARCHED NEVER ABSENT. THE KERNEL IS THE ARBITER.
