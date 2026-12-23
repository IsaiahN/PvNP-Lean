# WATSON-8 — Tier-3 recursive route: the SHAPE of the underlying recursion implied by the exact data (dial_48–58), and whether the Tether names it

Date: 2026-12-23. HEAD at start/finish **`c0f919a7`** (`loop_settlement_dial_45+46: ... S54 Tier B framing ... carried blocker ... no P=NP/P!=NP claim`). This room commits **only its own record** (`papers/watson_tier3_recursive.md`). Working tree uncommitted throughout (sister session's `lean/SettlementDialShadow.lean` edit; untracked `lean/FrontierB3bShadow.olean`, `lean/SettlementDialA.lean`, `lean/SettlementDialB.lean`, `lean/buildlog.txt`) — **untouched by this record**. `lean/*.lean` NOT edited.

Scope: **CARRIED-BLOCKER side-investigation** into the depth-3 TC0 object. Per user ruling 2026-12-23, **TIER B** (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; **depth-3 TC0 is a MILESTONE toward Tier C, UNABANDONED but carried open, NOT the settlement gate** (the milestone's full done-when governs). NOT frontier-link work; carries **NO kernel evidence**. **Records + websearch/webfetch only**; python scratch in `Temp\opencode\watson_recursive\` **uncommitted, illustrative, NOT evidence**. **No Lean build, no Lean edit, no slot.** No P=NP/P!=NP claim, no TC0 claim. Mode: **specified** (the object is the recursion; the exact data dial_48–58 is the ground).

Reader note. **User steer (2026-12-23):** *"its likely not known, but i want you to use the brute force work we did to derive the pattern."* So this record is **brief on the literature leg (i)** and **spends itself on (ii)/(iii)**: the **SHAPE** of the recursion the exact data (dial_48–58) implies, and whether the Tether figures name it. A separate generation room (**dial_59**) derives the recursion directly from the exact data; **this room is the SHAPE/FRAME leg** — it states the recursion's slots/bonds/falsifiers/prices, the frame that holds it (or "import unavailable here"), and whether the recursion must be **NEW (not literature)**.

Predecessors read first, in order: `papers/tier3_loop_cycle12.md` (TERMINATION: wire paradigm exhausted at 7/2), `papers/watson_tier3_residualcharge.md` (WATSON-7), `papers/watson_tier3_boundaryband.md` (WATSON-6), `papers/tier3_loop_cycle01.md`..`cycle11.md`, `papers/watson_tier3_parallels.md`, `papers/watson_tier3_import.md`, `papers/watson_tier3_degree_relocated.md`, `papers/watson_tier3_beyond35.md`; plus the Tether article *How Intelligence Actually Works* (Isaiah Nwukor, 16 Sep 2026).

---

## QUESTION (effect terms)

The wire-charged restriction route is **EXHAUSTED at E = 7/2** (dial_55/56/57/58 + WATSON-6/7; `tier3_loop_cycle12.md` TERMINATION). That route is **flat**: one restriction, one level, the wire exponent `E`. The user hopes the depth-3 TC0 CAPP has an **UNDERLYING RECURSIVE ALGORITHM** — a recursive structure that computes/estimates the depth-3 acceptance probability, rather than a single-level restriction — and expects it is **NOT known**.

This room's job (the SHAPE/FRAME leg):

- **Q2.** What **shape** of recursion does the **exact brute-force data (dial_48–58)** imply — i.e. what must the recursion's **slots / bonds / falsifiers / prices** be so that it is NOT a re-parameterization of the flat object? And **why did the flat route fail where a recursion might not?**
- **Q3.** Do the **Tether figures** (Fig 12 :103-104 "the level decides what is irreducible"; Fig 4 :20-21 "the same machine at two sizes"; Fig 13 the one-chain / lineage) **name** the recursion the user seeks? And is the recursion **NEW (not literature)**?

(Q1 — what recursive CAPP algorithms are known — is answered **briefly** in the WORLD section: the answer is that the known ones are the **same evidence pool** as the flat route, so a known recursion is a re-mint; the recursion the user seeks must be **NEW**.)

Options and where each leads:
- **THE RECURSION IS NEW, ITS SHAPE IS FIXED BY THE EXACT DATA, AND THE TETHER NAMES IT:** the flat route's exact cap (both axes at `√`, one pool) forces the recursion to change the **level** and carry a per-level object that is NOT the flat variance; the Tether's own recursion (Fig 12 :103-104; Fig 14; Fig 13 one-chain) names the shape.
- **THE RECURSION IS A RENAME:** a recursion that only re-parameterizes inside the flat closure is a Fig 6 :21 re-mint; then the flat exhaustion stands.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** Two readings of the same missing object:
  - **FLAT reading (exhausted):** one restriction family at one level; the object is the **wire exponent** `E = (1+α) + 1/β`; both axes cap at the square root, `E = 7/2`.
  - **RECURSIVE reading (this room):** a **level recursion**. Reduce a depth-d circuit to a depth-(d-1) estimator by a restriction family, recurse to the solved base case (depth 2), carrying a **per-level object** (the middle-law summary) such that the depth-(d-1) estimate is accurate for the **original** `acceptProb` to `o(1)`. This is the in-repo **C2** (`MissingLemma_MidWireRestrictionHyp`, `lean/FrontierTC0Shadow.lean:123`: `restrict : Circ → CircPrev`, `estimatePrev`, `accurate`) composed with **C8** (`MissingLemma_MiddleDecorrelationHyp`, `:148`: `toPrev : Circ → CircPrev`, `acceptProbPrev`, `accurate`) — the C8 object stated verbatim in-repo as *"A depth-(d-1) estimator applied to the restricted circuit is accurate for the ORIGINAL acceptProb, i.e. middle variables may be treated as the inputs of the recursion."*
- **arity** = the **depth `d`** (the number of composed levels; the recursion's "slot" is the level). At depth 3 the middle layer has arity `m = n^c`; the top gate is a high-degree function of the middle law.
- **symmetry** = the top gate is **symmetric** (count-vector); the two-half `a ⊗ b` absorption (one-sided behaviour free; only left-right coincidences charged). The exact data's sharpest symmetry fact: under the symmetric counting gate the mixed difference depends only on the **joint weight histogram** (dial_57).
- **scale** = `n → ∞`, depth `d` fixed (constant). The recursion's scale is the **level**, not `n`.

- **Domains, actors / currency / anchor (dependency order, upstream first):**
  1. **the exact data (the ground):** actors = the restriction families, the count-move cells, the residual contractions; currency = the exact exponents (`c = 3/2`, `β = 1/2`, `B`) and the exact identities (variance/Pythagoras; weight-histogram reduction); anchor = the brute-force enumeration. **The ground for this room's shape.**
  2. **the recursion / level structure (the object):** actors = the depth-d circuit and its depth-(d-1) restriction; currency = the level / the round-trip gap `R_T`; anchor = the base case (depth 2).
  3. **restriction + switching (combinatorics):** actors = the bottom gates, the random restriction; currency = the switch probability / the boundary measure; anchor = Håstad's (Extended) Switching Lemma.
  4. **the Tether's own recursion (the framework):** actors = the level, the settled molecule/reading, the lineage; currency = the residual `R_T`; anchor = the ground.

- **Partition or union.** The recursive object is a **UNION of two pieces**: **(A)** the depth-reduction step (C2: restrict + collapse the bottom layer, depth `d → d-1`) and **(B)** the decorrelation step (C8: the depth-(d-1) estimator is accurate for the original). Keep them separate: (A) is the standard switching step; (B) is the wall, and the exact data says (B) is where the flat route's cap lives.

- **Interchangeable? (the sharp reading).** The **flat route** (restriction + anti-concentration) and the **known depth-reduction recursions** (restriction + switching/active-plank simplification) draw on the **same evidence pool**: restriction + a concentration/anti-concentration step (Fig 2 :40). Their agreement is **ONE witness**. This is why a **known** recursion cannot beat the flat route: it re-mints the same closure (Fig 6 :21). **The recursion the user seeks must be NEW.**

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted line must govern the **level / arrangement / cost-open / closure-differs / round-trip / one-chain** quantity, not a different one, or the domain is re-censused.

- **Fig 12 :103** "Composition is recursive, and the level decides what is irreducible."
  **Fig 12 :104** "A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world, and there is no bottom for the same reason Figure 4 says there is no top: the transform between levels is lossy, and the level a composition lands on remakes it."
  **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  -> **The recursion charter.** The depth-(d-1) estimator is the **settled molecule**; the depth-d circuit composes over it. "Irreducible is a fact about a level": the square root is irreducible at the **wire-charged level** (the flat route), but a recursion level is a **new level**. Depth-3 vs depth-2 is a **bond (arrangement)**, not a new ingredient. *Governs the level/arrangement quantity -> the recursion is licensed as a new arrangement.* **STRAIN flagged below.**

- **Fig 4 :19-20** "The kernel is the part that does not change with size: the same loop and the same rule for naming what worked, whether one agent is running it or a thousand. Only the actors, the currency and the anchor change."
  **Fig 4 :28-29** "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
  **Fig 4 :31-32** "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."
  **Fig 4 :33** "Which is why there is no top and no infinite regress."
  -> The recursion is the **same machine at two sizes** (depth-d and depth-(d-1)); only the actors/currency/anchor change. The **round-trip gap `R_T`** is the recursion's per-level error signal (`R_T = gap(x, (T_E ∘ T_A)(x))`, Symbols table): the depth-(d-1) estimate brought back down will not match what was sent, and the **gap is the measurement**, not an error to eliminate. **This is exactly C2/C8's `err`** — and the exact data (dial_49) says the **flat** round trip is NULL, so the recursion's round trip must carry a **non-null remainder**. *Governs the round-trip / level-invariance quantity -> the recursion's correctness IS the round-trip gap.*

- **Fig 13 :28-32** "They alternate, and the alternation is where both the recursion and the randomness come from. ... And because each turn leaves a remainder (the residual) that re-enters the next, it is also where the randomness comes from: a remainder compounding through a chain that amplifies is chaos, and the detail a crossing discards reappears above it as noise."
  **Fig 13 :110-111** "And each composition becomes an atom for whatever composes over it. A settled composition enters the library as a term, and is then an operand like any other."
  **Fig 13 :127-130** "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term."
  **Fig 13 :142** "The seed was always the seedline."
  **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why import exists."
  **Fig 13 :118** "So a frame can search without end and still not arrive: infinite effort inside a finite reach."
  -> **The one-chain / lineage names the recursion.** The remainder **re-enters** the next turn (the round-trip residual is the recursion's error signal); the settled composition is an **operand**; the recursion's per-level objects **are the lineage**, and the **record is the term** (which is why the exact data dial_48–58 is not documentation — it IS the recursion's content). The **arrangements (levels) do not run out**, but the reach is finite: the recursion adds no **kind**. *Governs the one-chain / lineage / closure-reach quantity -> corroborates Q3.*

- **Fig 14 :176-177** "Every projection is banked with its instrument named, and the loop applies the readings recursively, each settled reading an operand at the next level, until the residual stops registering against the ground."
  **Fig 14 :210-214** "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it. ... there is no bottom and no top, and the composition of readings is itself read, at the next level, by the same six."
  **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost is the open question."
  **Fig 14 :154-155 (R14-2)** "A reading-transform is that class's central case: it changes the bond, not the operands."
  -> **The recursion, explicitly.** "The loop applies the readings recursively, each settled reading an operand at the next level" and "at every stratum ... the same six" is the **level recursion**: the depth-reduction step is a **reading-transform** (it changes the bond — the restriction/estimator map — not the operands — the gates), its **cost is OPEN**, and its composition is **legal and unbounded**. *Governs the cost-open / level-recursion quantity -> corroborates Q2/Q3.*

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
  **Fig 6 :32** "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  -> A recursion that only re-parameterizes **inside** the flat route's closure (a restriction-parameter change) is a **re-mint** (Fig 6 :21; WATSON failure mode 1, rename). The recursion that beats the flat route must be an **import from a differing closure** (a new level, Fig 6 :23). AND the recursion is **improved from the flat route's instrument**, which already returns something (`E = 7/2`) (Fig 6 :32). *Governs the closure-differs quantity -> forces the recursion to be NEW.*

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  -> The decorrelation witness (C8) is **imported**; the recursion's object is described in **arity · symmetry · scale** before any frame is matched; the flat route's `√` is a **filter**, never the **verdict**. *Governs the filter/witness quantity -> corroborates.*

- **Fig 5 :65-66** "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else."
  **Fig 5 :42-43** "The acceptance test is a bargain, not a threshold. A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."
  -> The recursion is written as an ordinary term (the SHAPE block below) and admitted iff it pays the MDL bargain. *Governs the mint/pricing quantity -> corroborates.*

- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
  -> **The sharpest line here.** The flat route's band/charge and the **known** depth-reduction recursions **share one evidence pool** (restriction + concentration). Their agreement is **ONE witness**. *Governs the independence-of-evidence quantity -> forces the literature leg to count one pool; forces the recursion to be NEW.*

**Triangulation.** Fig 12 (:103-104 level decides irreducible; :5/:94 arrangement is the substance), Fig 4 (:19-20 same machine at two sizes; :28-32 the round-trip gap; :33 no top no regress), Fig 13 (:28-32 the alternation is the recursion, the remainder re-enters; :110-111 settled composition is an operand; :127-130 the lineage is the term; :142 the seed is the seedline; :115/:118 arrangements unbounded, reach finite), Fig 14 (:176-177/:210-214 the loop applies the readings recursively, at every stratum; :147 cost open; R14-2 reading-transform changes the bond), Fig 6 (:21 closure; :23 closure differs; :32 instrument improved), Fig 9 (:19 witness imported; :22 arity-symmetry-scale; :60 filter not verdict), Fig 5 (:65-66 shape as ordinary term; :42-43 bargain) concur with **LOW mutual overlap** on four independent points: composition/reading is **recursive and the level decides what is irreducible** (12, 14); the **remainder re-enters** and the settled reading is an operand and the **lineage is the term** (13); the **round-trip gap** is the recursion's error signal (4); a recursion that only re-mints is not the object (6). **TRIANGULATED.** The single-pool warning (Fig 2 :40) applies to the WORLD sources, not to these figures.

**Gap named.** No figure fixes the recursion's **runtime** or its **base case**; the figures name the recursion's **SHAPE** (level / arrangement / round-trip / cost-open / closure-differs / one-chain / filter-not-verdict) and are **SILENT** on the numbers. That silence is information: the **exact data (dial_48–58)** supplies the numbers and the exact identities, the figures fix the shape. No figure is strained.

**Strain test (one flag).** Fig 12 :103-104 "Composition is recursive" and Fig 14 :210-214 "the readings apply at every stratum" name a recursion over **terms/readings in a library**, not an **algorithm** over a circuit. Tension: is the depth-d -> depth-(d-1) recursion the same object as the term recursion? Resolution: Fig 4 :19-20 says it is **the same machine at two sizes** ("only the actors, the currency and the anchor change"); the depth-(d-1) estimator is a **settled molecule** (a term) that becomes an **atom** for the depth-d circuit — the **algorithm recursion is the level recursion read as a procedure**, and the round-trip gap (Fig 4) is its error signal. So the line governs the **level/arrangement** quantity at the procedure zoom. The flag: the figures fix the **shape**, not the runtime; the runtime is the world's (and the exact data's). Flagged, not strained.

**All-figures compliance (each figure, governing line or silence).**

| Fig | Governing line (verbatim, abbreviated) | Applies here |
|---|---|---|
| 1 | :13 "a global R near zero with one live slot residual is a legal state"; :22 "Aggregating across slots is how a live signal disappears into an average." | The recursion's residual is measured **per level** (per slot), never averaged; a flat average hides the live level. |
| 2 | :40 "agreement ... is worthless when the agreeing frames share an evidence pool" | One evidence pool (restriction + concentration); the known recursion relocates, so it must be NEW. |
| 3 | :20-21 "The chain is ordered by dependency ... each link consumes what the one above produces." | The recursion is ordered by level; the depth-(d-1) estimator consumes the restriction's output. |
| 4 | :19-20 same machine at two sizes; :28-32 round trip measures the gap; :33 no top no regress | The recursion's level-invariance and its error signal (R_T). |
| 5 | :42-43 bargain; :65-66 shape as ordinary term | The recursion admitted iff it pays MDL; written as an ordinary term. |
| 6 | :21 mint inside closure; :23 bound moves on differing closure; :32 instrument improved | Re-parameterization is a re-mint; the recursion must be a new level; improved from the flat instrument. |
| 7 | :35-36 "The next room must differ from the last, and match the residual it surfaced." | Each recursion level must differ from the last and match the residual (a repeated level is one long room). |
| 8 | :39 "a search that finds nothing is never a proof of absence"; :45-46 union surplus; :53 residual first | The flat negative is not an absence proof; the recursion is the surplus where closures differ. |
| 9 | :19 witness imported; :22 arity-symmetry-scale; :60 filter not verdict | C8 witness imported; describe in arity/symmetry/scale; √ is a filter. |
| 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it." | The recursion's base case is a checker it cannot itself produce; the ground (the base-case algorithm) is separate. |
| 11 | :39-40 capability is agent-and-habitat; :70 harness is a substituted habitat | The recursion's base case is a substituted habitat (a synthetic solve proves wiring, never capability). |
| 12 | :5/:94 arrangement is the substance; :103-104 composition is recursive; :125-126/:130 two currencies not summed | The recursion is a new arrangement; two prices (bits/actions) held apart. |
| 13 | :28-32 the alternation is the recursion; :110-111 settled composition is an operand; :127-130 the lineage is the term; :142 the seed is the seedline; :115/:118 arrangements unbounded, reach finite | The remainder re-enters; the settled level is an operand; the lineage IS the recursion's content; levels do not run out but add no kind. |
| 14 | :147 cost open; R14-2 reading-transform; :176-177/:210-214 the readings apply recursively, at every stratum | The recursion is a reading-transform whose cost is OPEN; the recursion is the framework's own law. |
| Operators | :53-58 subtraction "progress is a subtraction"; :41-46 sequence "A then B" | The recursion's step is a **sequence** (`→`) and progress is a **subtraction** (`−`) — a route, not a state. |
| Symbols | `R_T` "the gap between what was sent up and what came back down"; `T_A`/`T_E` abstraction/concretisation | The recursion's error signal is `R_T`; the level transform is `T_A`/`T_E`. |

No figure is strained; Fig 12 :103-104's "recursive" is flagged (shape vs runtime).

---

## THE EXACT DATA (dial_48–58) AND WHAT IT IMPLIES FOR THE RECURSION'S SHAPE

This is the room's ground (Fig 11 :43 "The habitat is enumerated, never composed" — the exact data is read off, not invented). Five exact facts, and the shape each forces.

**F1 — the flat object is a SCALAR collapse, and it fails exactly.** dial_48: depth-3 scalar collapse `≤ 2.4e-06 @ n=80`, dense nonconstant `≥ 0.98`. The top gate reads only the tail `P[S ≥ θ]` (cycle 01), not the density.
-> **Forces:** the recursion's per-level object is **NON-scalar** (a law, not an offset). A scalar collapse is the flat object; the recursion must carry the middle-layer **distribution**. (Slot: the level object is a law.)

**F2 — the flat round trip is NULL / measure-preserving.** dial_49: the restriction is *exactly* measure-preserving (`n=8` enum diff `0.00`); NULL coupling; restriction does **not** move the families into any success region.
-> **Forces:** the recursion's round trip must carry a **NONZERO remainder `R_T`** (Fig 4 :28-32). A recursion whose round trip is also measure-preserving (null) measures nothing and is a **re-mint** (Fig 6 :21). (Bond: the level transform leaves a non-null remainder; falsifier: null round trip.)

**F3 — the flat cap is the gate's BOUNDARY MEASURE.** dial_55/56: `c = 3/2 = 1 + 1/2`; the capping term is the **threshold boundary band** `p = Θ(K/√L)` (`ones(z) ~ Bin(2L,1/2)`); `α = 1/2` is fixed by the **gate's boundary measure**, a property of the **threshold operand**, not the cell.
-> **Forces:** the recursion's per-level object must record the **boundary/weight structure** of the middle gates, and the level's irreducible quantity is the **boundary measure**. The recursion must move the boundary measure, or it caps with the flat route. (Slot: the level object carries the middle gates' boundary structure.)

**F4 — the flat bond is the JOINT WEIGHT HISTOGRAM, and product-breaking is INERT.** dial_57: `B(V) = max_θ Pr[Δ≠0]` depends **only** on the leaf's joint weight histogram `N(w1,w2)`; breaking the product `A_L × A_R` is inert; 14 non-product leaves all have `B(V)·√L → const > 0`.
-> **Forces:** the recursion must **break the weight-histogram reduction** — it must carry a richer object than counts (an **asymmetric gate**, or **phase/correlation** beyond the histogram). A recursion whose per-level object is a weight histogram is inert by F4. (Bond: the level object breaks the histogram; slot: correlation/phase, not counts.)

**F5 — the flat charge is EXACTLY the VARIANCE, and the structure that would beat it is ABSENT.** dial_58: the capping term is the **variance/Pythagoras identity** `E‖Σ X_i‖_F² = Σ E‖X_i‖_F² = B` **exactly**, so the RMS charge is `B^{1/2}`; 7/7 applicable contractions have `β ≥ 1/2`; genuineness: **S1 orthogonality ABSENT, S2 negative correlation ABSENT, S3 high-rank/whitening ABSENT**; the residual for `β < 1/2` is *"a contraction with exploitable correlation / orthogonality / high rank."*
-> **Forces:** the recursion's per-level object must **SUPPLY the absent structure** — orthogonality / negative correlation / high rank. A recursion whose per-level object is a **variance** is the flat charge and relocates to the same pool (Fig 2 :40). (Slot: the level object is a structure witness; falsifier: the level object is a variance.)

**The pattern the exact data derives.** The flat route records the **ingredients** (the gates) and a **scalar collapse**, and both its axes cap at the variance `√` **exactly** (F1, F5), with a **null** round trip (F2) and an **inert** product-breaking (F4). A recursion that beats it must therefore: (a) carry a **non-scalar** per-level object (F1); (b) leave a **non-null** round-trip remainder (F2); (c) record and move the **boundary measure** (F3); (d) **break the weight-histogram reduction** (F4); (e) **supply the correlation/orthogonality/high-rank structure** the flat charge denies (F5). That object is a **middle-law summary that is not a variance** — the C8 import (Fig 9 :19). The exact data thus **fixes the recursion's shape** and shows it must be **NEW**: every object the literature's depth-reduction recursions carry (a restriction parameter, a fan-in bound, a variance-type charge) is denied by F2/F4/F5.

---

## WORLD (secondary — brief; the literature leg)

Per the user steer, the literature leg is **brief**. For each: **PREDICTS** here, then corroborates | conflicts. **Fig 2 :40 governs the tally:** every source below shares **one evidence pool** (restriction + concentration), so a recursion built from them **re-mints the flat closure** (Fig 6 :21) and is **not** the object the exact data (F1–F5) demands.

| # | Source (read) | Recursion it gives | Why it is the same pool / a re-mint |
|---|---|---|---|
| 1 | Impagliazzo–Matthews–Paturi, "A Satisfiability Algorithm for AC0", SODA 2012 | restrict + (Extended) Håstad Switching Lemma; depth `d → d−1`, recurse to the depth-2 base case | switching needs small fan-in; thresholds do not switch (F3 band). Same pool. |
| 2 | Calabro, "Complexity of Satisfiability of Small Depth Circuits", IWPEC 2009 | "collapse the circuit to depth `d − 1` and recurse" | random restriction; same pool. |
| 3 | Kabanets–Lu, "#SAT for Small Constant-Depth Circuits with PTF Gates", ITCS 2019 | recursive `A5(n,d,...)`, base case `d=1` | same restriction/switch pool; stalls at THR decorrelation. |
| 4 | "Average-Case Lower Bounds and Satisfiability Algorithms for Small Threshold Circuits", ToC 14 (2018) | recursive depth-d -> depth-(d−1) AND∘THR-skew by restriction, base case `d=1` | same pool; the decorrelation (C8) is exactly where it stalls. |
| 5 | "Satisfiability and Derandomization for Small PTF Circuits", APPROX-RANDOM 2018 | restrict -> "approximated" by depth-(d−1) -> recurse | the word "approximated" IS C8; same pool. |
| 6 | Tamaki, "A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits", FOCS 2013 | depth-2 base case solved; generalizes to arbitrary constant depth | base case only; same pool. |
| 7 | Williams, "Self-Improvement for Circuit-Analysis Problems", STOC 2024 | apply the algorithm **to itself** (over sizes) | size recursion, not depth; does not touch the decorrelation. |
| 8 | Williams, ICM survey 2014 / JACM 2014 | C-SAT -> lower bound; `2d`-depth SAT gives `d`-depth LB | framework; same pool. |
| 9 | IKW 2002; Murray–Williams STOC 2018 (easy witness) | witness -> circuit -> witness compression | same pool; no depth-level object. |
| 10 | SAT self-reduction (Karp–Lipton) | variable-by-variable recursion | variable recursion, not depth; same pool. |
| 11 | Iterative compression (Cygan et al., Ch. 4) | compression recursion over subinstances | not depth-level; same pool. |
| 12 | Chen–Tal–Wang, STOC 2026 (TR26-039) | depth-2 base case solved (`2^{n−n^{Ω(ε)}}`) | base case only; same pool. |
| 13 | Tether repo (`general-agent`) | fixed-kernel / variable-vocabulary recursion (the seed) | the **framework's own** recursion (Q3), not a circuit algorithm. |
| 14 | Nwukor, "How Intelligence Actually Works", 16 Sep 2026 | the replicator: "each recursive cutting adds content, not just constraint ... That's why the gap closes" | the recursion needs a **per-level content supply** (F1/F5) — corroborates the shape. |

**World tally (brief).** The literature supplies a **depth-reduction recursion** (1–6, 12) that is **the same evidence pool** as the flat route (Fig 2 :40): restriction + concentration/switching. It works for AC0 and depth-2 THR and **stalls at depth-3 THR at the decorrelation** (thresholds do not switch; F3). Sources 7–11 are the algorithmic-method pool (size/variable/compression recursions, none depth-level). Sources 13–14 name the **framework's** recursion and its requirement (each pass adds content). **No source supplies a recursion whose per-level object is a non-variance middle-law summary** (F1/F4/F5). **Verdict on Q1:** a recursion for depth-3 THR∘THR∘THR CAPP that beats the flat route is **NOT known** — and per Fig 2 :40 it **cannot** be borrowed from the same pool. **The recursion must be NEW.**

---

## VERDICT (from the figures)

The figures decide; the world (brief) corroborates. The **exact data (dial_48–58) is the ground** that fixes the shape.

**Q2 — the shape of the recursion the exact data implies, and why the flat route failed where a recursion might not.** The flat route failed **exactly**: its object is a **scalar collapse** (F1) with a **null round trip** (F2) and an **inert product-breaking** (F4), and both its axes cap at the **variance `√` exactly** (F5, the Pythagoras identity). The recursion is a **different arrangement** (Fig 12 :103-104): it does not require one level to hold the collapse; it carries a **per-level object**, and "the level decides what is irreducible" — so the `√` is a fact about the **wire-charged level**, not about a recursion level. **But** the recursion **relocates** the wall to **C8** (the middle layer must be treated as independent inputs), and it beats the flat route **only if** its per-level object satisfies **F1–F5** — non-scalar, non-null round trip, boundary-aware, histogram-breaking, structure-supplying. Otherwise it is a **Fig 6 :21 re-mint**.

**Q3 — the Tether names the recursion.** YES, with low-overlap triangulation: **Fig 12 :103-104** ("Composition is recursive, and the level decides what is irreducible. A settled molecule becomes an atom for whatever composes over it"); **Fig 4 :19-20/:28-32** ("the same machine at two sizes ... only the actors, the currency and the anchor change"; the round-trip gap); **Fig 13 :28-32/:110-111/:127-130/:142** (the alternation is the recursion; the remainder re-enters; the settled composition is an operand; **the lineage is the term**; "the seed was always the seedline"); **Fig 14 :176-177/:210-214** ("the loop applies the readings recursively, each settled reading an operand at the next level ... at every stratum ... the same six"). The Tether **is** the recursive structure the user seeks, and it names the exact step: **the level decides what is irreducible; the settled molecule becomes an atom; the remainder re-enters; the lineage is the term**.

**Must the recursion be NEW?** YES. The known recursions are the **same evidence pool** as the flat route (Fig 2 :40) and stall at the decorrelation (F3); the exact data's demands (F1–F5) are met by **no** literature object. Per **Fig 6 :23** ("the bound moves only on contact with a frame whose closure differs") and **Fig 6 :21** (a re-mint adds no atom), the recursion must be a **new level**, not a re-parameterization. The user's expectation ("it's likely not known") is **corroborated**.

**Cost if wrong:** loops spent re-reading the flat closure as if a recursion inside it were free (a Fig 6 :21 re-mint / Fig 1 :22 rename), or as if the flat exhaustion were a wall on the recursion (Fig 9 :60, a filter read as a verdict). **Undoable:** yes — record-only, no kernel claim, no Lean, no slot. **Reversed by:** (i) an explicit recursion whose per-level object satisfies F1–F5 and makes the round-trip gap shrink **below** the flat route's single-level reading (a genuine new level); or (ii) a proof that **every** per-level object's round-trip gap is bounded below by the flat route's `√` (making the recursion a re-mint and the flat exhaustion the wall); or (iii) a literature recursion that reaches depth-3 THR (which I did not find — the known ones stall at the decorrelation).

---

## SHAPE OF THE UNDERLYING RECURSION (slots / bonds / falsifiers / prices)

Written as an ordinary term (Fig 5 :65-66), with every slot/bond/falsifier traced to an exact fact (F1–F5) or a figure line. This is the object the user seeks.

```
OBJECT (the underlying recursive algorithm).  A recursion that reduces a depth-d
TC0 circuit to a depth-(d-1) estimator by a restriction family, recurses to the
solved base case (depth 2), and carries a PER-LEVEL OBJECT (the middle-law
summary) that satisfies F1-F5 -- i.e. C2 (MissingLemma_MidWireRestrictionHyp)
composed with C8 (MissingLemma_MiddleDecorrelationHyp), recursing to the depth-2
base case.  It must be NEW: no literature object satisfies F1-F5.

  SLOTS (the parts):
   - the depth-d circuit C (gates + wires);
   - the restriction family (a random restriction leaving pn variables free,
     partitioning {0,1}^n into leaves);
   - the middle layer (m = n^c gates, shared inputs -> correlated outputs);
   - the PER-LEVEL OBJECT: a middle-law summary that is NOT a variance (F1:
     a law, not a scalar offset; F4: richer than the weight histogram; F5: a
     structure witness -- orthogonality / negative correlation / high rank);
   - the depth-(d-1) estimator (the settled molecule / reading) consuming it;
   - the base case (depth 2, SOLVED: CTW STOC 2026 / Tamaki FOCS 2013).

  BONDS (the relations that carry the meaning):
   - the DEPTH-REDUCTION bond (C2): restrict + collapse the bottom layer ->
     depth d-1 (a SEQUENCE, ->, Fig 12 :71-74; progress is a SUBTRACTION, -);
   - the DECORRELATION bond (C8): the middle variables may be treated as the
     inputs of the recursion -- the bond that must be forged, and the one the
     wall forbids (F3/F4);
   - the ROUND-TRIP bond (Fig 4 :28-32): the level transform T_A/T_E is lossy;
     R_T = gap(x, (T_E o T_A)(x)) is the error signal (C2/C8's err).  It must be
     NON-NULL (F2), unlike the flat route's measure-preserving round trip;
   - the LINEAGE bond (Fig 13 :127-130): the per-level objects ARE the recursion's
     content -- "That record is not documentation of the term. It is the term.";
   - the MDL ledger (the same ledger at every level, Fig 12 :103-104).

  FALSIFIERS (what would break it):
   - F2: the recursion's round trip is measure-preserving (null) -- it measures
     nothing (dial_49);
   - F4: the per-level object is a weight histogram (inert; product-breaking
     does not help -- dial_57);
   - F5: the per-level object is a VARIANCE -- it is the flat charge and
     relocates to the same pool (dial_58; Fig 2 :40);
   - F3: the switching fails at a bottom THRESHOLD gate (thresholds do not
     switch; the active plank / boundary band denies the low-fan-in collapse);
   - F1: the per-level object is a scalar collapse (dial_48 <= 2.4e-06);
   - the recursion only re-parameterizes inside the flat closure (a Fig 6 :21
     re-mint, not the object).

  PRICES (two currencies, NOT summed -- Fig 12 :125-126, :130):
   - BITS (description): the restriction description + the per-level object's
     specification / seed / precision;
   - ACTIONS (finding out whether it holds): the recursion's counting passes
     (one per level);
   - the exchange: a dimension factor in samples per level rather than a union
     bound in error.

  FRAME: NAMED for the SHAPE -- the Tether's own recursion (Fig 12 :103-104;
  Fig 4 :19-20/:28-32; Fig 13 :28-32/:110-111/:127-130/:142; Fig 14 :176-177/
  :210-214; the article's replicator).  IMPORT UNAVAILABLE for the OBJECT: no
  literature frame holds a recursion whose per-level object satisfies F1-F5 --
  every known depth-reduction recursion is the SAME evidence pool as the flat
  route (Fig 2 :40) and stalls at the decorrelation (F3).  So the recursion must
  be NEW; the frame is the Tether's, and the object (the middle-law summary) is
  named but not exhibited.
```

---

## DISTANCE (iterative question: the recursive-route track)

- **N_before -> N_after.** Before: one named open term ("does the flat exhaustion at 7/2 hide an underlying recursion; is the recursion a new level or a re-mint"). After: **one term closed and one spawned**: the "is a recursion known" question is **closed** (the known recursions are the **same pool** as the flat route and stall at the decorrelation — the recursion must be **NEW**); the **SHAPE** is fixed by the exact data (F1–F5) and named by the Tether (Fig 12 :103-104; Fig 13 one-chain/lineage; Fig 4; Fig 14); the spawned term is "does a per-level middle-law object satisfying F1–F5 make the **round-trip gap** shrink below the flat route's single-level reading" (dial_59's concrete target). Net shift: **positive** (a decision made; a shape fixed; a target minted with a prior).
- **Depth.** Zoom = the **level recursion** (depth-d -> depth-(d-1)), a different arrangement from the flat **wire-exponent** route. The depth-3 TC0 wall (C8) is **the recursion's residual**, now named as the recursion's correctness condition.
- **error_named.** Specific: the **C8 decorrelation step** (F3/F4: the middle layer must be treated as independent inputs; the boundary measure and the weight histogram block it) plus the **F5 variance identity**. Not a vague obstruction.
- **ETA / triangulation.** Term count (one closed, one spawned), closure rate (one loop), and error specificity agree -> the estimate is real. **Cross-pool caution:** the flat band/charge and the known depth-reduction recursions are **one evidence pool** (Fig 2 :40); the triangulation is on the **figures** (12, 4, 13, 14, 6, 9, 5, 2) and on the **exact data** (dial_48–58), not on the world.

---

## STOP — the three closing answers

**(i) The recursive algorithm candidates (known or new). — BRIEF.** **The depth-d -> depth-(d-1) recursion is KNOWN, but only as the same evidence pool as the flat route** (Impagliazzo–Matthews–Paturi SODA 2012; Calabro 2009; Kabanets–Lu ITCS 2019; ToC 2018; APPROX-RANDOM 2018; Tamaki FOCS 2013; plus Williams' self-improvement STOC 2024, the easy-witness recursion, SAT self-reduction, iterative compression). It is exactly **C2**, and its correctness is **C8** (`lean/FrontierTC0Shadow.lean:123,:148`). It works for AC0 and depth-2 THR and **stalls at depth-3 THR at the decorrelation**. **No recursion for depth-3 THR∘THR∘THR CAPP that beats the flat route is known** — per Fig 2 :40 it cannot be borrowed from the same pool. **The recursion must be NEW.**

**(ii) The shape of the recursion, and the frame that holds it, or "import unavailable here".** The **SHAPE is exact** (slots/bonds/falsifiers/prices above), derived from the exact data: a per-level object that is **non-scalar** (F1), leaves a **non-null** round trip (F2), records and moves the **boundary measure** (F3), **breaks the weight-histogram reduction** (F4), and **supplies the correlation/orthogonality/high-rank structure** the flat charge denies (F5). **The FRAME is NAMED for the shape** — the **Tether's own recursion** (Fig 12 :103-104 "the level decides what is irreducible"; Fig 4 :19-20 "the same machine at two sizes" and :28-32 the round-trip gap; Fig 13 :28-32/:110-111/:127-130/:142 the one-chain / lineage "the seed was always the seedline"; Fig 14 :176-177/:210-214 "the loop applies the readings recursively, each settled reading an operand at the next level"; the article's replicator). **"Import unavailable here" applies to the OBJECT**: no literature frame holds a recursion whose per-level object satisfies F1–F5 (every known one is the same pool and stalls at the decorrelation). So the recursion is **NEW**, its **shape is fixed by the exact data and named by the Tether**, and the object (the middle-law summary) is named but not exhibited.

**(iii) The concrete next test for the recursion (dial_59's leg, this room's shape/price leg).** Build the recursion explicitly for depth-3 THR∘THR∘THR and test the per-level object against **F1–F5**, measuring the **round-trip gap `R_T` per level** (Fig 4 :28-32; C8's `err`): (1) apply a random restriction (leaving `pn` free); (2) test the **switching/active-plank** condition on each bottom THR gate (does it become constant or low-fan-in? = the boundary measure, F3); (3) collapse to the depth-2 base case and run the depth-2 algorithm (CTW STOC 2026 / Tamaki FOCS 2013); (4) measure `|estimatePrev(restrict C) − acceptProb C|` per level and test whether a per-level **middle-law object** (a law, not a variance; richer than the weight histogram; a structure witness) makes the gap shrink **level by level**. **Falsifiers:** the gap does not shrink (F2: null round trip -> a re-mint); or it shrinks only with a weight-histogram object (F4) or a variance (F5) -> relocates to the same pool (Fig 2 :40). **Pass condition (would reverse the verdict):** the per-level gap shrinks **below** the flat route's single-level reading with an object that satisfies F1–F5 — a genuine new level. Records-only ground test (python scratch in `Temp\opencode\watson_recursive\`, uncommitted, illustrative, NOT evidence); the **generation** of the object is dial_59's leg.

**No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + websearch/webfetch only, per brief; no slot use; no Lean; `lean/*.lean` untouched — sister session's uncommitted `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` / `SettlementDialA.lean` / `SettlementDialB.lean` / `buildlog.txt` present throughout, untouched).
- **Scratch (python-only, uncommitted, NOT cited as evidence):** `Temp\opencode\watson_recursive\` (created for this room; the F1–F5 round-trip-gap probe is specced in the STOP block; no number here is produced by this room as evidence). The quoted constants are the cited authors' and the exact data's (dial_48–58).
- **Exact data read:** dial_48 (`<=2.4e-06`), dial_49 (NULL coupling, diff 0.00), dial_50 (moment/tail closed), dial_51–54 (literal/big, S5 superseded, D_res=2^{n-k}), dial_55 (E=7/2 (s,h) grid), dial_56 (band, c=3/2, p=Θ(K/√L)), dial_57 (weight-histogram reduction, 14 leaves), dial_58 (variance/Pythagoras identity, 7/7 β≥1/2, S1/S2/S3 absent) — via the cycle records.
- **HEAD:** start/finish `c0f919a7`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 12 :5,:94,:103-104,:125-126,:130; Fig 4 :19-20,:28-32,:33; Fig 13 :28-32,:110-111,:115,:118,:127-130,:142; Fig 14 :147,:154-155 (R14-2),:176-177,:210-214; Fig 6 :21,:23,:32; Fig 9 :19,:22,:60; Fig 5 :42-43,:65-66; Fig 2 :40; Fig 1 :13,:22; Fig 3 :20-21; Fig 7 :35-36; Fig 8 :39,:45-46,:53; Fig 10 :42-43; Fig 11 :39-40,:43,:70; Operators :41-58,:83-86; Symbols `R_T`,`T_A`,`T_E`. Tether repo `github.com/IsaiahN/tether` (branch `general-agent`), README.

World (SECONDARY; brief leg — each read, quoted in the table): 1. Impagliazzo–Matthews–Paturi, SODA 2012 (https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoMatthewsPaturi_2012_soda.pdf); 2. Calabro, IWPEC 2009 (https://people.engr.tamu.edu/j-chen3/iwpec2009/images/52.pdf); 3. Kabanets–Lu, ITCS 2019 (https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.8/LIPIcs.ITCS.2019.8.pdf); 4. ToC 14 (2018) (http://theoryofcomputing.org/articles/v014a009/v014a009.pdf); 5. APPROX-RANDOM 2018 (https://drops.dagstuhl.de/storage/00lipics/lipics-vol116-approx-random2018/LIPIcs.APPROX-RANDOM.2018.46/LIPIcs.APPROX-RANDOM.2018.46.pdf); 6. Tamaki, FOCS 2013 (https://arxiv.org/html/1212.4548v2); 7. Williams, STOC 2024 (https://people.csail.mit.edu/rrw/stoc-self-improvement.pdf); 8. Williams, ICM survey 2014 (https://people.csail.mit.edu/rrw/ICM-survey.pdf); 9. IKW JCSS 2002 / Murray–Williams STOC 2018 (https://portal.acm.org/doi/10.1145/3188745.3188910); 10. SAT self-reduction (https://www.cs.rochester.edu/u/lane/=self-reducibility/slides-nc.pdf); 11. Cygan et al., *Parameterized Algorithms* Ch. 4 (https://www.mimuw.edu.pl/~malcin/book/parameterized-algorithms.pdf); 12. Chen–Tal–Wang, STOC 2026 (https://eccc.weizmann.ac.il/report/2026/039/); 13. Tether repo (https://github.com/IsaiahN/tether); 14. Nwukor, "How Intelligence Actually Works", 16 Sep 2026 (https://adventuresinml.substack.com/p/how-intelligence-actually-works).

In-repo banked rows read: `papers/tier3_loop_cycle12.md`; `papers/watson_tier3_residualcharge.md`; `papers/watson_tier3_boundaryband.md`; `papers/tier3_loop_cycle01.md`–`cycle11.md`; `papers/watson_tier3_parallels.md`; `papers/watson_tier3_import.md`; `papers/watson_tier3_degree_relocated.md`; `papers/watson_tier3_beyond35.md`; `lean/FrontierTC0Shadow.lean` (:102,:123,:148,:170).
