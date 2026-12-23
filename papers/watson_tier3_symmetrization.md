# WATSON-9 — Tier-3 symmetrization frame: is there a per-level COVER for `χ > 0`? (a symmetrization that restores `χ = 0` without changing the function, or a poly-size sufficient statistic for a non-exchangeable read layer)

Date: 2026-12-23. HEAD at start/finish **`c0531817`** (`papers tier3_loop_cycle14: dial_60 … the ORDER PARAMETER = chi … residual = a cover for chi>0; cycle15: dial_61 (symmetrization/poly-size state test) + WATSON-9 (symmetrization frame) … no P=NP/P!=NP claim`). This room commits **only its own record** (`papers/watson_tier3_symmetrization.md`). Working tree uncommitted throughout (sister session's `lean/SettlementDialShadow.lean` edit; untracked `lean/FrontierB3bShadow.olean`, `lean/SettlementDialA.lean`, `lean/SettlementDialB.lean`, `lean/buildlog.txt`) — **untouched by this record**. `lean/*.lean` NOT edited; no Lean build; no slot.

Scope: **CARRIED-BLOCKER side-investigation** into the depth-3 TC0 object. Per user ruling 2026-12-23, **TIER B** (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; **depth-3 TC0 is a MILESTONE toward Tier C, UNABANDONED but carried open, NOT the settlement gate**. NOT frontier-link work; carries **NO kernel evidence**. **Records + websearch/webfetch only**; python scratch in `Temp\opencode\watson_sym\` **uncommitted, illustrative, NOT evidence**. **No Lean build, no Lean edit, no slot.** No P=NP/P!=NP claim, no TC0 claim. Mode: **specified** (the object is the per-level cover; the exact data dial_48–60 is the ground).

```
DECIDES:     if a function-preserving symmetrization for chi>0 EXISTS -> the count cover is
             recoverable at each level and the depth-3 wall is a COVERING problem; if it does
             NOT -> the residual "cover for chi>0" is C8 re-identified and the wall is the
             closure. We find: a function-preserving symmetrization exists IFF the read map is
             itself count-measurable (S_m-invariant) OR the read layer is exchangeable -- i.e.
             exactly on the chi=0 stratum. It does not extend past chi*=0. So the residual is
             C8 (the middle-layer decorrelation), not a new covering object.
HOURS:       1 illustrative exact scratch (2^n, n=11; NOT evidence) + websearch/webfetch leg
             (12 world sources). No kernel build.
PRIOR CASE:  dial_60 (ORDER PARAMETER = chi = read-layer exchangeability defect; cover = count
             state, exact iff chi=0; crossing chi*=0; joint state D_res=2^Theta(n)); dial_57
             (weight-histogram reduction, product-breaking inert); dial_58 (variance floor,
             S1/S2/S3 absent); dial_54 (D_res=2^{n-k} injective); WATSON-8 (F1-F5 shape; the
             recursion must be NEW); tier3_loop_cycle14 (names WATSON-9 = symmetrization frame).
ANALOGUE:    de Finetti (exchangeable = mixture of i.i.d.; the count is the directing measure);
             the Reynolds operator (group averaging is a projection that changes the function
             unless the function already shares the symmetry); the microcanonical-canonical
             ensemble inequivalence (the count state is exact iff ensemble equivalence holds).
LIMIT:       at n->inf the read-layer chi persists for structured families (dial_60: BLOCK
             ->0.87) and D_res stays 2^Theta(n); a poly-size cover never appears. The
             structural change (chi>0, exact state 2^Theta(n)) persists at every n.
```

---

## HONEST FRAMING (stated up front)

dial_60 (`7489bd45`+`6250e00e`) found the **order parameter `χ` = the exchangeability defect of
the layer the recursion READS**: the count/weight-histogram "cover" (the exact residualization /
scalar collapse) is **exact at `d=2`** (the recursion step reads layer 0 = `x`, `χ_0 = 0`) and
**fails at `d ≥ 3`** (the step must read hidden layer 1, `χ_1 = 0.436 > 0`). The transition is a
**crossing through `χ* = 0`**, and the exact recursion needs the **joint** state
(`D_res = 2^{Θ(n)}` per level). `tier3_loop_cycle14.md` sets the residual: *"a per-level cover
for `χ > 0` — either (a) a SYMMETRIZATION that restores `χ = 0` at each level, or (b) a
POLY-SIZE sufficient statistic for non-exchangeable read layers."* It names **WATSON-9 = the
symmetrization / exchangeability / de-symmetrization frame** and **dial_61 = the number test**.

**Result, clean and decisive.** The residual is **not a new object**. A **function-preserving
symmetrization is exactly the count cover, re-expressed**: it exists **iff the read map `φ` is
itself count-measurable (`S_m`-invariant)** — equivalently, iff the read layer is exchangeable —
which is the `χ = 0` stratum. The reason is structural: **symmetrization is the Reynolds
projection `P ↦ P^unif`; it removes the arrangement, and the function reads the arrangement
(Fig 12 :5/:46-47/:94).** So the cover cannot be recovered for `χ > 0` by symmetrization *unless
the function never read the arrangement to begin with* — and in the depth recursion the read map
at `d ≥ 3` is the next layer's **random wiring** (`A`), which is not `S_m`-invariant. The
poly-size alternative (b) is exactly **de Finetti's partial exchangeability** with a finite
statistic `T` (de Finetti 1938; Diaconis–Freedman 1980): a distribution is partially exchangeable
w.r.t. `T` iff `T` is a sufficient statistic, and it is then a mixture of uniforms on the
`T`-level-sets. For the read layer the minimal such `T` is the layer's **configuration**
(`|T| = D_res = 2^{Θ(n)}`), so no poly-size `T` exists in general. **The residual "cover for
`χ > 0`" IS C8 (`MissingLemma_MiddleDecorrelationHyp`) re-identified through the
de Finetti/Reynolds frame; the frame names why it is the wall.**

---

## QUESTION (effect terms)

The wire-charged restriction route is **EXHAUSTED at `E = 7/2`** (dial_55/56/57/58; cycle 12
TERMINATION). dial_60 then located the **depth** residual exactly: the count-state cover is exact
**iff `χ = 0`**, and `d = 3` must read a layer with `χ > 0`. The question this room decides:

- **Q.** Is there a **per-level cover for `χ > 0`** — either **(a)** a **symmetrization** (a
  projection of the read layer's law onto the exchangeable cone) that **restores `χ = 0` without
  changing the function** (the acceptance), or **(b)** a **poly-size sufficient statistic** for a
  non-exchangeable read layer?

Options and where each leads:
- **A COVER EXISTS:** then the count cover is recoverable per level, the depth-3 wall is a
  **covering problem** (find the projection), and the recursion's state can be poly-size.
- **NO COVER:** then the residual is the **middle-layer decorrelation (C8)** re-identified, the
  exact state is the joint (`2^{Θ(n)}`), and the wall is the closure (Fig 6 :21), not a missing
  projection.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** Two readings of one missing object:
  - **SYMMETRIZATION reading.** The read layer's law `P` (a law on `{0,1}^m`), its **weight
    `W`**, and the **exchangeable uniformization** `P^unif` (same count law, uniform on each
    weight-`w` slice; `χ = TV(P, P^unif)` by definition). A symmetrization is a projection
    `P ↦ P^unif`; the question is whether it preserves the read map `φ` (the next layer's gate
    map / wiring `A`).
  - **SUFFICIENCY reading.** A statistic `T` with `T(x)=T(x') ⟹ P(x)=P(x')` (de Finetti 1938;
    Diaconis–Freedman 1980), i.e. `T` is sufficient; the question is the **minimal `|T|`**.
- **arity** = the **read map's fan-in structure** (the next layer's subsets `S_g`); the top gate
  at `d=2` has arity = the count (one symmetric functional); the `d=3` read map has arity = the
  `m` subsets (an asymmetric wiring).
- **symmetry** = the group under which the **read map `φ` is invariant**: `S_m` (φ is a function
  of the count — the `d=2` top gate) vs a trivial/subgroup symmetry (φ is the random wiring —
  the `d=3` read map). **This is the dial the residual turns on.** (dial_60 measured `χ` of the
  read layer; the symmetry of the read map is the *dual* dial and the two coincide for dial_60's
  families.)
- **scale** = the **level** `d`, `n -> ∞` fixed `d`. The cover is a per-level state; the question
  is its size, not the depth.

- **Domains, actors / currency / anchor (dependency order, upstream first):**
  1. **the exact data (the ground):** actors = the layer laws `P`, the read maps `φ`, the count
     law; currency = the exact `χ`, `tv`, `D_res`, the exact acceptance; anchor = the brute-force
     enumeration (dial_48–60).
  2. **the symmetrization / sufficiency (the object):** actors = the read layer `P`, the
     exchangeable uniformization `P^unif`, the read map `φ`, the statistic `T`; currency = the
     symmetrization gap `TV(law φ | P, law φ | P^unif)`; anchor = the read map's symmetry group.
  3. **the recursion / level structure (the object one level up):** actors = the depth-`d`
     circuit and its depth-`(d-1)` restriction; currency = the level / round-trip gap `R_T`;
     anchor = the base case (depth 2).
  4. **the Tether's own recursion (the framework):** actors = the level, the settled molecule /
     reading, the lineage; currency = the residual `R_T`; anchor = the ground.

- **Partition or union.** A **UNION of two pieces**: **(a)** the **symmetrization** step
  (`P ↦ P^unif`, a Reynolds projection) and **(b)** the **sufficiency** step (find `T`). Keep
  them separate: (a) is a projection whose cost is the read map's symmetry; (b) is a
  description-length question (`|T|`). They are the **same condition** on the read map
  (`φ` count-measurable ⟺ the count is a sufficient statistic), which is why the two routes
  do not add a new kind (Fig 13 :116-118).

- **Interchangeable? (the sharp reading).** The **symmetrization cover** and the **count cover**
  are **one object read twice** (Fig 8 :47-48; Fig 2 :40): a symmetrization that preserves the
  read function *is* the count cover. The world's symmetrization apparatus (Rademacher /
  Ledoux–Talagrand; Reynolds averaging; de Finetti) and the count state are the **same evidence
  pool** (a projection onto the symmetric subspace). Their agreement is **one witness**; it does
  not license a second route.

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted line must govern
the **level / arrangement / cost-open / closure-differs / round-trip / one-chain** quantity, not a
different one, or the domain is re-censused.

- **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the information, and it
  is the half nothing was recording."
  **Fig 12 :46-47** "A bond is the typed relation between two operands. There are seven, they are
  not interchangeable, and which one holds is not recoverable from the operands. A recipe that
  names only its ingredients has recorded half of itself."
  **Fig 12 :94** "The arrangement is the substance."
  -> **The charter of this room.** The **count** is the ingredients; the **arrangement** (the
  configuration beyond the count) is the bond. A **symmetrization** (uniformizing on the weight
  slice) is exactly the move that **discards the arrangement** — the flat-formula collapse 6.
  The count cover is exact iff the function reads only the ingredients; symmetrizing a function
  that reads the arrangement **changes the function**. *Governs the arrangement/level quantity
  -> symmetrization is not free.* **TRIANGULATED with :103-104 below.**

- **Fig 12 :103-104** "Composition is recursive, and the level decides what is irreducible. A
  settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about
  a level and never about the world…"
  -> The `√` (the wire route's cap) is irreducible **at the wire-charged level**; a **recursion
  level** is a different level. But the cover's failure at `d=3` is **not** a level-invariance
  fact — it is a **property of the read map at that level**. "The level decides what is
  irreducible": at `d=2` the read map is the top **count** (irreducible content = the count); at
  `d=3` the read map is the **wiring** (irreducible content = the arrangement). *Governs the
  level quantity -> the read map's content changes with the level; the cover follows the read
  map.* **TRIANGULATED with Fig 12 :5/:94.**

- **Fig 4 :20-21** "Only the actors, the currency and the anchor change."
  **Fig 4 :28-32** "So take the round trip and measure the gap. Without it you are navigating by
  dead reckoning… The gap is not an error to eliminate. It is the measurement of what the coarser
  description cannot hold, and it is the only honest report of how much was given up."
  -> The **symmetrization gap** `R_T = TV(law φ | P, law φ | P^unif)` is the **round-trip gap**
  read on the read map: it measures **what the count description cannot hold** = the arrangement.
  It is the recursion's per-level error signal (C8's `err`). *Governs the round-trip quantity ->
  the symmetrization gap IS the cover's error.*

- **Fig 13 :38-39** "Which is Figure 2's condition applied to the set itself: independence is how
  little two frames draw on the same evidence…"
  -> The **symmetrization cover** and the **count cover** draw on **one evidence pool** (a
  projection onto the symmetric subspace). Their agreement is **one witness**. *Governs the
  independence-of-evidence quantity -> the two routes are one.*

- **Fig 13 :110-111** "And each composition becomes an atom for whatever composes over it. A
  settled composition enters the library as a term, and is then an operand like any other."
  **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why import exists."
  **Fig 13 :118** "So a frame can search without end and still not arrive: infinite effort inside
  a finite reach."
  -> A poly-size sufficient statistic `T` would be a **new atom** the recursion composes over;
  the arrangements over the held kinds do **not run out**, but they **add no kind**. A cover for
  `χ > 0` is either an **arrangement** (already in the closure — a re-mint, Fig 6 :21) or an
  **import** (Fig 6 :23). *Governs the closure/reach quantity -> the cover must be an import,
  not an arrangement.*

- **Fig 14 :59-60** "And the discarded readings do not vanish: the detail a crossing discards
  reappears above it as noise (Fig 13 :32). The hard region's amplifying residual is the web's
  adjacency that the linear reading had no slots for, re-entering as un-rankable residue."
  **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost is the open
  question."
  **Fig 14 :154-155 (R14-2)** "…A reading-transform is that class's central case: it changes the
  bond, not the operands."
  -> The **symmetrization is a reading-transform**: it **changes the bond** (the projection),
  **not the operands** (the gates) — and the discarded arrangement **re-enters as the `d=3`
  residual** (`tv_l2 = 1.14e-2`, dial_60). Its **cost is OPEN** (R14-2). *Governs the cost-open /
  reading-transform quantity -> the symmetrization's cost is the open question, and its discarded
  detail is the measured gap.*

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on contact with a frame
  whose closure differs."
  **Fig 6 :32** "An instrument is not built from a description. It is improved from a worse
  instrument already returning something."
  -> A cover that only **re-arranges inside the flat closure** (a projection within the symmetric
  subspace) is a **re-mint** (Fig 6 :21). A cover that **moves the wall** must be an **import**
  from a differing closure (Fig 6 :23) — and it is improved **from the flat route's instrument**,
  which already returns `E = 7/2` (Fig 6 :32). *Governs the closure-differs quantity -> the cover
  must be an import, and the symmetrization is not it.*

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never let a filter hand
  you a verdict."
  -> The decorrelation witness (C8) is **imported**; the cover's object is described in
  **arity · symmetry · scale** before any frame is matched; `χ = 0` (and the `√`) are **filters**,
  never the verdict. *Governs the filter/witness quantity -> corroborates.*

- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the
  agreeing frames share an evidence pool."
  -> The **sharpest line here.** The symmetrization apparatus (Rademacher / Reynolds / de Finetti)
  and the count state are the **same evidence pool** (a projection onto the symmetric subspace).
  Their agreement is **ONE witness**. *Governs the independence-of-evidence quantity -> forces the
  symmetrization to be counted as one pool with the count cover, not a second route.*

**Triangulation.** Fig 12 (:5/:46-47/:94 the arrangement is the bond, symmetrization drops it;
:103-104 the level decides the read content), Fig 4 (:20-21 same machine; :28-32 the round-trip
gap), Fig 13 (:38-39 one evidence pool; :110-111/:115/:118 arrangements unbounded, reach finite),
Fig 14 (:59-60 discarded detail re-enters as noise; :147 cost open; R14-2 reading-transform
changes the bond), Fig 6 (:21 re-mint; :23 closure differs; :32 instrument improved), Fig 9 (:19
witness imported; :22 arity-symmetry-scale; :60 filter not verdict), Fig 2 (:40 one pool) concur
with **LOW mutual overlap** on four independent points: **symmetrization = dropping the
arrangement (12)**; **the function reads the arrangement (12, 4)**; **the discarded arrangement
re-enters as the measured gap (14, 4)**; **a cover must be an import, not an arrangement (6, 13,
9)**. **TRIANGULATED.** The single-pool warning (Fig 2 :40) applies to the WORLD sources.

**Gap named.** No figure fixes the **size** of the minimal sufficient statistic `|T|`; the figures
name the **shape** (arrangement / round-trip / cost-open / closure-differs / filter-not-verdict)
and are **SILENT** on the numbers. The exact data (dial_48–60) supplies `D_res = 2^{Θ(n)}`.

**Strain test.** Fig 12 :5/:46-47 is about **bonds between two operands in a term**, not directly
about a **projection of a law onto the exchangeable cone**. Tension: is the symmetrization the
same object as the bond? Resolution: the **bond carries the arrangement**; the **symmetrization
discards the arrangement** — they are the two sides of the same fact (Fig 12 :94 "the arrangement
is the substance"). A function that reads the bond (the arrangement) is changed by the
symmetrization; a function that reads only the ingredients (the count) is not. So the line
governs the **arrangement** quantity at the projection zoom. Flagged, not strained.

---

## WORLD (secondary — corroboration only)

Per the brief, the world leg covers **symmetrization / exchangeability in probability and
combinatorics**. For each source: **PREDICTS** here, then **corroborates | conflicts**. **Fig 2
:40 governs the tally:** the symmetrization apparatus and the count cover share **one evidence
pool** (a projection onto the symmetric subspace).

| # | Source (read) | What it says (quote) | Predicts here | Verdict |
|---|---|---|---|---|
| 1 | **de Finetti (1931/1937)**; Encyclopedia of Mathematics; Aldous, *Exchangeability and Continuum Limits* (2010); Duke STA205 notes (2009) | "An infinite exchangeable sequence is distributed as a mixture of i.i.d. sequences." The **directing random measure** is the limit of the empirical measure (the **count/type**). | The **count is sufficient iff the sequence is exchangeable** (`χ=0`). The count cover IS de Finetti's directing measure. | **corroborates** (the cover is de Finetti; it needs exchangeability). |
| 2 | **Diaconis–Freedman finite de Finetti** (1980); Duke STA205 notes (2009) | "there exists a prior π such that ‖P_k − P_πk‖ ≤ 4k/n" (TV). | **Finite** exchangeability is only **approximately** a mixture of i.i.d.: even at `χ=0` the cover carries an `O(k/n)` error; finite ≠ infinite. | **corroborates** (the cover is asymptotic even when exact-in-law). |
| 3 | **Panchenko, *Symmetrization approach to concentration inequalities for empirical processes*, Ann. Probab. 31(4), 2003** | "a symmetrization technique that allows us to translate a problem of controlling the deviation of some functionals on a product space from their mean into a problem of controlling the deviation between two independent copies." | Symmetrization is a **bounding device** (adds an independent copy), not a restoration of exchangeability; it bounds the deviation, it does not make the layer exchangeable. | **corroborates** (symmetrization bounds, does not cover). |
| 4 | **Kashlak, *Improved Rademacher symmetrization through a Wasserstein based measure of asymmetry*, arXiv:1610.08405, 2016** | "an improved version of the ubiquitous symmetrization inequality making use of the **Wasserstein distance between a measure and its reflection** in order to quantify the **symmetry** of the given measure"; an **additive correction term**. | The symmetrization's **error is exactly the asymmetry defect** (the `χ`-analogue). A non-symmetric layer cannot be symmetrized exactly; the defect is the correction. | **corroborates** (χ is the symmetrization's correction term). |
| 5 | **Reynolds operator** (MathWorld; Wikipedia; *Enforcing Symmetries on Pre-trained ML Models for Physics*, arXiv:2611.08992, 2026; *Which Physical Symmetries Can Be Imposed by Averaging?*, 2026) | "averaging over a normalized Haar measure … gives the Reynolds operator: a canonical projection onto invariant or equivariant predictors with known **non-increasing risk guarantees under certain assumptions**"; "when the **data distribution shares the symmetry** the averaged model has no larger risk." | Averaging **preserves the function only if the function/data shares the symmetry**; otherwise it changes the risk. The cover exists iff the read map shares the symmetry. | **corroborates** (Reynolds averaging changes the function unless it is already symmetric). |
| 6 | ***Equivariant Frames and the Impossibility of Continuous Canonicalization*, NSF 10621769, 2025** | "the only continuity preserving frame for permutations is the **(n!)-sized Reynolds operator**"; smaller frames "can turn a smooth, non-symmetric function into a discontinuous, symmetric function." | The only **function-preserving symmetrization** is the **full `S_m` average** (`m!` size, exponential); any cheaper frame destroys the function. | **corroborates** (no cheap function-preserving symmetrization). |
| 7 | **Symmetrization of Bernoulli / symmetry resistance** (Kagan–Mallows–Shepp–Vanderbei–Vardi 1999; EJP 2008; Wharton 2008) | "an asymmetric Bernoulli random variable is **symmetry resistant**… any independent random variable, which when added to it produces a symmetric sum, must have a **variance at least as much as itself**"; "the minimum-variance symmetrizer has variance `pq − min(p,q)/2`." | Symmetrizing a non-symmetric layer is **not free**: the cost is at least the layer's own variance (an `O(1)` cost, not `o(1)`). | **corroborates** (symmetrization is not a free cover). |
| 8 | **de Finetti partial exchangeability** (1938); Diaconis–Freedman 1980a; Niepert, *Exchangeable Variable Models*, ICML 2014; *Finite Partially Exchangeable Laws are Signed Mixtures of Product Laws*, arXiv:1603.08442 | "`X_1,…,X_n` is **partially exchangeable w.r.t. the statistic `T`** if `T(x)=T(x') ⟹ P(x)=P(x')`"; "the joint distribution … is a **unique mixture of uniform distributions**" on the `T`-level-sets; "allows to represent a distribution by `|T|` parameters." | **(b) is exactly partial exchangeability.** A poly-size sufficient statistic = partial exchangeability w.r.t. a poly-size `T`. **Finite** case needs **signed** mixtures. | **corroborates** (the poly-size route IS this; and it is the read map's symmetry that decides `|T|`). |
| 9 | **Method of types / conditional limit theorem** (Csiszár–Körner; Oryon/Wikipedia/MA4L3 notes) | "If `X^n ~ P^n`, then every `x^n ∈ T_Q` has probability `exp[−n(H(Q)+D(Q‖P))]`"; "conditional on a rare convex event the type concentrates at the I-projection `P*`"; with uniform `Q`, `P*` is the **maximum-entropy** distribution. | The count (type) is sufficient exactly for the **i.i.d./exchangeable** case; conditioning changes the effective measure; `χ = 0` = the conditional law is uniform on the type class. | **corroborates** (the cover is the method-of-types uniformity; it fails off the exchangeable cone). |
| 10 | **Spin-glass replica symmetry breaking** (Parisi, PRL 50:1946, 1983; Mézard–Parisi–Virasoro, PRL 52:1156, 1984; *An Introduction to the Theory of Spin Glasses*, arXiv:2302.04842, 2023) | "the appropriate order parameter for spin-glasses is the **probability distribution of `P_J(q)`**… the order parameter of spin-glasses, far from being a parameter, was shown to be **a function, interpreted as a probability law**"; the EA overlap `q_EA` is the "correlation." | The **count/mean-field (replica-symmetric) description is exact iff RSB is absent**; the order parameter is a **distributional defect**, **not** the correlation. | **corroborates** (matches dial_60: `χ` is a distributional defect, not `corr`). |
| 11 | **Equivalence of ensembles / ensemble inequivalence** (Touchette, *Large Deviations Study*, ch. 3; *Description length of canonical and microcanonical models*, PRResearch, 2025; *Strong ensemble nonequivalence in systems with local constraints*, NJP, 2022) | "the microcanonical and the canonical ensembles are … **thermodynamically equivalent** … whenever `s` is concave"; "canonical and microcanonical are (non)equivalent if the relative `D_KL` is (non)vanishing as the system size approaches infinity"; "local constraints break the asymptotic equivalence." | The **count state (microcanonical)** is exact iff **ensemble equivalence** holds (concave entropy / `D_KL = o(n)`); **ensemble inequivalence** (long-range / local constraints) = the count state fails = `χ > 0`. | **corroborates** (the cover is ensemble equivalence; its failure is ensemble inequivalence). |
| 12 | **Håstad's switching lemma** (Håstad 1986; Cornell CS6810 notes; Rossman 2429 notes; Arora–Barak ch. 14) | "if we randomly give values … to a large proportion of the variables which are also randomly selected (a **random restriction**), then the resulting formula is, with very high probability, `s`-DNF"; "switching needs small fan-in; **thresholds do not switch**." | The known random-restriction route **changes the function** (approximate; error = the switching failure probability) and is the **same evidence pool** as the flat route. | **corroborates** (Fig 2 :40; the restriction route is approximate and one-pool). |

**World tally.** The world supplies **no object that symmetrizes a threshold read layer without
changing the function** (sources 5, 6, 7: the only function-preserving symmetrization is the full
`S_m` Reynolds average, `m!` size; a non-symmetric layer is symmetry-resistant). It supplies the
**exact name of route (b)**: **partial exchangeability w.r.t. a statistic `T`** (source 8), whose
minimal `|T|` for the read layer is the configuration (`D_res = 2^{Θ(n)}`). And it names the
**quantity `χ`** as a member of a known family (sources 1, 4, 9, 10, 11): the
**distance-to-exchangeability / conditional-uniformity defect**, nearest the microcanonical-
canonical relative entropy and the RSB overlap-distribution order parameter. **Fig 2 :40**: the
symmetrization apparatus and the count cover are **one evidence pool**; no source gives a second
route.

---

## VERDICT (from the figures)

The figures decide; the world corroborates. The **exact data (dial_48–60) is the ground**.

**(a) A symmetrization that restores `χ = 0` without changing the function.** **NO, in general —
and it is not a new route.** A function-preserving symmetrization is a **Reynolds projection**
`P ↦ P^unif` that leaves the read map `φ` invariant. By **Fig 12 :5/:46-47/:94** the
symmetrization **discards the arrangement**, and the function **reads the arrangement** unless the
read map is itself **count-measurable (`S_m`-invariant)**. So:
- the projection **exists iff `φ = f(W)`** (φ is a function of the count) **or the read layer is
  exchangeable (`χ=0`)**;
- in the depth recursion the `d=2` read map is the top **count** (`φ = 1[Σ_j y_j ≥ θ]`, a
  symmetric functional) → the projection exists → **the count cover is exact** (dial_60);
- the `d=3` read map is the layer-2 **wiring `A`** (random subsets), **not `S_m`-invariant** →
  **no function-preserving symmetrization** → the count cover fails (dial_60, `tv_l2=1.14e-2`).

The **symmetrization cover is exactly the count cover**: it exists on the `χ=0` stratum (and for
count-measurable read maps) and **does not extend past `χ*=0`**. World corroborates: the Reynolds
average changes the risk unless the data shares the symmetry (source 5); the only
continuity-preserving frame for permutations is the full `m!` Reynolds operator (source 6); a
non-symmetric layer is symmetry-resistant (source 7).

**(b) A poly-size sufficient statistic for a non-exchangeable read layer.** **NO, in general.**
By **de Finetti (1938) / Diaconis–Freedman (1980a)** (source 8), a sufficient statistic `T` makes
the layer **partially exchangeable w.r.t. `T`** (a mixture of uniforms on the `T`-level-sets). The
**count cover is `T = W`** (full exchangeability). For a non-exchangeable layer the minimal `T` is
**finer than the count**, and for the read layer the minimal `T` is the layer's **configuration**
(`|T| = D_res = 2^{Θ(n)}`, dial_60/dial_54). A **poly-size `T`** exists only if the layer is
partially exchangeable w.r.t. a poly-size statistic — i.e. if the layer's law is a **poly-parameter
mixture** (low-rank / low-degree), which the exact data denies (F1/F4/F5; dial_57/dial_58). This
is **not** a poly-size cover.

**The residual "cover for `χ > 0`" IS C8 (`MissingLemma_MiddleDecorrelationHyp`).** A per-level
cover for `χ > 0` = a state that lets the recursion read a non-exchangeable layer = **treating the
middle layer as independent inputs of the recursion** (C8, verbatim in-repo). By **Fig 6 :21** a
cover that only re-arranges inside the flat closure is a **re-mint**; by **Fig 6 :23** a real cover
must be an **import** from a differing closure; by **Fig 13 :115-118** the arrangements over the
held kinds do not run out but **add no kind**. So the symmetrization frame **re-identifies C8** and
names **why** it is the wall: **a function-preserving symmetrization is exactly the count cover,
and it cannot be extended past `χ*=0`.** The discarded arrangement **re-enters as the measured
gap** (Fig 14 :59-60; `tv_l2 = 1.14e-2`), and the projection's **cost is OPEN** (Fig 14 :147,
R14-2).

**Cost if wrong:** loops spent treating the symmetrization as a second route to the count cover (a
Fig 6 :21 re-mint / Fig 13 :38-39 one-pool error), or as if the `χ>0` failure were a missing
projection rather than the closure (Fig 9 :60, a filter read as a verdict). **Undoable:** yes —
record-only, no kernel claim, no Lean, no slot. **Reversed by:** (i) an explicit
**function-preserving symmetrization** for a `χ>0`, asymmetric-read-map family that makes the
symmetrization gap `TV(law φ | P, law φ | P^unif) = 0` (a genuine cover); or (ii) a **poly-size
statistic `T`** w.r.t. which the read layer is partially exchangeable and the recursion reproduces
exact `d=3`; or (iii) a proof that **every** count-measurable read map is exactly covered even for
`χ>0` (which would make the residual the read map's symmetry, not `χ`).

---

## THE SHAPE OF THE COVER (slots / bonds / falsifiers / prices), and the frame

Written as an ordinary term (Fig 5 :65-66), with every slot/bond/falsifier traced to an exact fact
or a figure line.

```
OBJECT (a per-level cover for chi>0).  A projection of the read layer's law onto the
exchangeable cone (P -> P^unif) that LEAVES THE READ MAP invariant, OR a poly-size
sufficient statistic T (partial exchangeability w.r.t. T).  FINDING: the projection
exists iff the read map is count-measurable (S_m-invariant) or the layer is exchangeable
(= the chi=0 stratum); T=count is the projection's statistic; a poly-size T exists only
for a poly-parameter (partially exchangeable) read layer.  So the cover does NOT extend
past chi*=0 in general.

  SLOTS (the parts):
   - the read layer Y (law P on {0,1}^m) and its weight W = popcount(Y);
   - the READ MAP phi (the next layer's gate map / wiring A: the m subsets S_g);
   - the exchangeable uniformization P^unif (same count law; uniform on each weight slice);
   - the symmetrization group G (= S_m, or the read map's automorphism group Aut(phi));
   - the statistic T (sufficient; T = W for the count cover; |T| = D_res for the general layer).

  BONDS (the relations that carry the meaning):
   - the REYNOLDS bond: P -> (1/|G|) sum_g g.P, a projection onto G-invariant laws
     (a reading-transform: it changes the bond, not the operands -- Fig 14 :154-155, R14-2);
   - the COUNT-MEASURABILITY bond: phi = f(W) -- phi factors through the count; this is
     exactly what makes the symmetrization function-preserving (Fig 12 :5/:46-47/:94);
   - the PARTIAL-EXCHANGEABILITY bond: T(x)=T(x') => P(x)=P(x') (de Finetti 1938;
     Diaconis-Freedman 1980a) -- T is sufficient; the count is T=W;
   - the ROUND-TRIP bond (Fig 4 :28-32): the symmetrization gap
     R_T = TV(law phi | P, law phi | P^unif) -- the discarded arrangement re-entering
     (Fig 14 :59-60).

  FALSIFIERS (what would break it):
   - phi is S_m-invariant (phi = f(W)) yet the cover still fails (falsifies "read-map
     symmetry => exact");
   - a poly-size T is partially exchangeable yet the recursion still fails (falsifies
     "poly-size partial exchangeability suffices");
   - the symmetrization gap is 0 for chi>0 with an asymmetric read map (falsifies
     "no function-preserving symmetrization");
   - chi is a function of the correlation (already excluded by dial_60).

  PRICES (two currencies, NOT summed -- Fig 12 :125-126, :130):
   - BITS (description): the statistic T (|T| = D_res = 2^Theta(n) for the general layer;
     poly only for a poly-parameter/partially-exchangeable layer); the symmetrization
     group's size (|G| = m! for the full Reynolds operator);
   - ACTIONS (finding out whether it holds): computing the read law / the symmetrization
     average per level.

  FRAME: NAMED -- de Finetti / partial exchangeability (de Finetti 1938; Diaconis-Freedman
  1980a); the Reynolds operator / group averaging; the method of types / conditional
  uniformity (Csiszar-Korner); ensemble equivalence (microcanonical-canonical).
  IMPORT UNAVAILABLE for the OBJECT: no function-preserving symmetrization for chi>0 with
  an asymmetric read map (the only one is the full m! Reynolds average, which itself needs
  the read map S_m-invariant to preserve the function); no poly-size sufficient statistic
  for the general read layer (D_res = 2^Theta(n)).  The frame names the object and says why
  it is the wall; the object (the per-level cover) is not exhibited.
```

---

## DISTANCE (iterative question: the depth/cover track)

- **N_before -> N_after.** Before: one named open term ("a cover for `χ>0` — a symmetrization or
  a poly-size sufficient statistic"). After: **one term re-identified, one dial spawned**: the
  term is **C8** (the symmetrization cover IS the count cover; it cannot extend past `χ*=0`); the
  spawned dial is **the read map's symmetry** — does the count cover survive for `χ>0` when the
  read map is count-measurable? (scratch: yes, exactly; a genuine `d`-level dial for dial_61). Net
  shift: **positive** (a decision made; the residual re-identified as C8; a dial minted).
- **Depth.** Zoom = the **level / read map** (the arrangement the recursion reads), a different
  arrangement from the flat **wire-exponent** route. The depth-3 wall (C8) is **the residual**,
  now named as **the cover's impossibility**.
- **error_named.** Specific: **the read map's symmetry** (`φ` count-measurable?) and **`D_res`**
  (the minimal sufficient statistic `|T|`). Not a vague obstruction.
- **ETA / triangulation.** Term count (one re-identified, one dial), closure rate (one loop), and
  error specificity agree. **Cross-pool caution:** the symmetrization apparatus and the count
  cover are **one evidence pool** (Fig 2 :40); the triangulation is on the **figures** (12, 4, 13,
  14, 6, 9, 2) and on the **exact data** (dial_48–60), not on the world.

---

## STOP — the three closing answers

**(i) Is `χ` / the read-layer exchangeability defect a KNOWN quantity?** **YES in structure, NOT
as a single named scalar.** `χ = Σ_w P(W=w)·TV(P(config | W=w), Unif(C(m,w)))` is the **weighted
conditional total-variation distance to the uniform-on-the-type-class (max-entropy) measure** —
the **distance-to-exchangeability / conditional-uniformity defect** of the read layer. It is a
member of a known family, nearest: (1) **de Finetti's** partial-exchangeability defect / the
**finite de Finetti bound** `‖P_k − P_πk‖ ≤ 4k/n` (de Finetti 1931/37; Diaconis–Freedman 1980);
(2) the **microcanonical-canonical relative entropy** (ensemble inequivalence: Touchette;
PRResearch 2025; NJP 2022); (3) the **RSB overlap-distribution order parameter `P(q)`** (Parisi
1983; Mézard–Parisi–Virasoro 1984) — a distributional defect, **not** the correlation (matching
dial_60's "`χ` not `corr`"); (4) the **symmetrization asymmetry correction** (Kashlak 2016); (5)
the property-testing **distance to `k`-part symmetry** (Valiant 2008). So `χ` is the
**conditional-uniformity defect** (the de Finetti / partial-exchangeability defect) of the read
layer: known in structure, not a standard named scalar.

**(ii) Does a symmetrization cover for `χ > 0` exist, and its exact shape, or "import unavailable
here"?** **A function-preserving symmetrization does NOT exist for `χ > 0` with an asymmetric read
map** — and it is **not a new route**: it is exactly the count cover, which exists **iff the read
map is count-measurable (`S_m`-invariant) or the read layer is exchangeable** (the `χ=0` stratum).
The shape is the block above: **slots** (read layer `Y`, read map `φ`, uniformization `P^unif`,
group `G`, statistic `T`); **bonds** (the Reynolds projection; the count-measurability bond
`φ=f(W)`; the partial-exchangeability bond `T(x)=T(x') ⟹ P(x)=P(x')`; the round-trip gap
`R_T = TV(law φ|P, law φ|P^unif)`); **falsifiers** (read-map symmetry yet failure; poly-size
partial exchangeability yet failure; zero gap for `χ>0` asymmetric); **prices** (bits: `|T|`,
`|G|`; actions: the per-level read law / average). **FRAME NAMED**: de Finetti / partial
exchangeability, the Reynolds operator, the method of types, ensemble equivalence. **"Import
unavailable here" applies to the OBJECT**: no function-preserving symmetrization for `χ>0` with an
asymmetric read map (the only one is the full `m!` Reynolds average, and even that needs the read
map `S_m`-invariant); no poly-size sufficient statistic for the general read layer
(`D_res = 2^{Θ(n)}`). The frame names the object and says why it is the wall.

**(iii) A genuine next stratum, or the unbounded open problem?** **Both, and the distinction is
the finding.** For a **count-measurable read map** (the base case) the cover is exact even for
`χ>0` — this is a **genuine next stratum**, a cheap, exact **dial**: *"does the count cover survive
when the read map is count-measurable but the layer has `χ>0`?"* (scratch: yes, exactly;
dial_61). The **read map's symmetry** and the **minimal sufficient statistic `|T|`** (the
partial-exchangeability order) are the new dials. For the **general asymmetric read map** the
cover is the **unbounded open problem**: it **IS C8** (`MissingLemma_MiddleDecorrelationHyp`), the
depth-3 wall, fenced by the natural-proofs barrier — the exact state is the joint
(`D_res = 2^{Θ(n)}`), and no function-preserving symmetrization reaches it. **The symmetrization
frame does not open a new stratum past `χ*=0`; it re-identifies the wall as the closure and names
the dial that sits on the `χ=0` side.**

**No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B governs settlement;
depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + websearch/webfetch only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted `SettlementDialShadow.lean` edit +
  untracked `FrontierB3bShadow.olean` / `SettlementDialA.lean` / `SettlementDialB.lean` /
  `buildlog.txt` present throughout, untouched).
- **Scratch (python-only, uncommitted, NOT cited as evidence):** `Temp\opencode\watson_sym\wsym.py`
  — an exact `2^n` (`n=11`) illustration of the structural claim: IRM read layer (`χ_1 = 0.227`),
  **asymmetric read map** → symmetrization gap `TV(law φ|P, law φ|P^unif) = 0.0247`; **count-
  measurable read map** → gap `0.000000`; **exchangeable layer** with the asymmetric map → gap
  `0.000000`. This is illustrative of the frame, **not evidence**; the numbers are the room's own
  and are not used in the verdict.
- **Exact data read:** dial_48 (`≤2.4e-06`), dial_49 (NULL coupling), dial_54 (`D_res=2^{n−k}`),
  dial_55/56 (band, `c=3/2`), dial_57 (weight-histogram reduction), dial_58 (variance floor,
  S1/S2/S3 absent), dial_60 (`χ` order parameter, crossing `χ*=0`, `D_res=2^{Θ(n)}`), WATSON-8
  (F1–F5), cycle 13/14.
- **HEAD:** start/finish `c0531817`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C.
  No kernel evidence.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 12 :5,:46-47,:94,:103-104,:125-126,:130;
Fig 4 :20-21,:28-32,:33; Fig 13 :38-39,:110-111,:115,:116-118; Fig 14 :59-60,:147,:154-155
(R14-2),:176-177,:210-214; Fig 6 :21,:23,:32; Fig 9 :19,:22,:60; Fig 2 :40,:41; Fig 8 :39,
:45-46,:47-48,:53; Fig 5 :42-43,:65-66; Fig 1 :22; Fig 3 :20-21; Fig 7 :35-36; Fig 11 :39-40,
:43,:70; Fig 10 :42-43; Operators :53-58,:83-86; Symbols `R_T`,`T_A`,`T_E`.

In-repo rows read: `papers/loop_settlement_dial_60.md` (the `χ` result);
`papers/loop_settlement_dial_54.md` (`D_res=2^{n−k}`); `papers/loop_settlement_dial_57.md`
(weight-histogram reduction); `papers/loop_settlement_dial_58.md` (variance floor);
`papers/watson_tier3_recursive.md` (WATSON-8, F1–F5); `papers/tier3_loop_cycle14.md` (names this
room); `papers/tier3_loop_cycle13.md`; `papers/tier3_loop_cycle12.md` (TERMINATION at `7/2`);
`lean/FrontierTC0Shadow.lean` (C8 `MissingLemma_MiddleDecorrelationHyp` :148; C2
`MissingLemma_MidWireRestrictionHyp` :123).

World (SECONDARY; each read, quoted in the table):
1. de Finetti (1931/1937), via *Encyclopedia of Mathematics*, https://encyclopediaofmath.org/wiki/De_Finetti_theorem ; Aldous, *Exchangeability and Continuum Limits of Discrete Random Structures* (2010), https://www.stat.berkeley.edu/~aldous/Papers/me128.pdf ; Duke STA205 notes (2009), https://www2.stat.duke.edu/courses/Fall09/sta205/lec/exchange.pdf
2. Diaconis–Freedman finite de Finetti (1980), via Duke STA205 notes (2009), ibid.
3. Panchenko, *Symmetrization approach to concentration inequalities for empirical processes*, Annals of Probability 31(4), 2003, https://projecteuclid.org/journals/annals-of-probability/volume-31/issue-4/Symmetrization-approach-to-concentration-inequalities-for-empirical-processes/10.1214/aop/1068646378.pdf
4. Kashlak, *Improved Rademacher symmetrization through a Wasserstein based measure of asymmetry*, arXiv:1610.08405 (2016), https://arxiv.org/html/1610.08405v1
5. Reynolds operator: MathWorld, https://mathworld.wolfram.com/ReynoldsOperator.html ; Wikipedia, https://en.wikipedia.org/wiki/Reynolds_operator ; *Enforcing Symmetries on Pre-trained ML Models for Physics*, arXiv:2611.08992 (2026), https://arxiv.org/html/2611.08992 ; *Which Physical Symmetries Can Be Imposed by Averaging?* (2026), https://representations-physical-sciences.github.io/workshop-2026/assets/papers/paper-120.pdf
6. *Equivariant Frames and the Impossibility of Continuous Canonicalization*, NSF 10621769 (2025), https://par.nsf.gov/servlets/purl/10621769
7. *Symmetrization of Bernoulli* (EJP 2008), http://www.emis.mi.sanu.ac.rs/emis/journals/EJP-ECP/article/download/1364/1364-4558-1-PB.pdf ; *Symmetrization of Binary Random Variables* (Wharton 2008), https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Symmetrization-of-binary-rv.pdf ; Kagan–Mallows–Shepp–Vanderbei–Vardi (1999), cited therein.
8. de Finetti partial exchangeability (1938); Diaconis–Freedman (1980a), via Niepert, *Exchangeable Variable Models*, ICML 2014, http://proceedings.mlr.press/v32/niepert14.pdf ; *Finite Partially Exchangeable Laws are Signed Mixtures of Product Laws*, arXiv:1603.08442, https://arxiv.org/html/1603.08442v3
9. Method of types / conditional limit theorem: Csiszár–Körner, via Wikipedia, http://en.wikipedia.org/wiki/Method_of_types ; MA4L3 large-deviation notes (2023), https://warwick.ac.uk/fac/sci/maths/people/staff/stefan_adams/large-deviation-theory-ma4l3-notes.pdf
10. Parisi, *Order Parameter for Spin-Glasses*, PRL 50:1946 (1983); Mézard–Parisi–Virasoro, *Nature of the Spin-Glass Phase*, PRL 52:1156 (1984); *An Introduction to the Theory of Spin Glasses*, arXiv:2302.04842 (2023), https://arxiv.org/html/2302.04842v1
11. Touchette, *Equivalence and Nonequivalence of the Microcanonical and Canonical Ensembles: A Large Deviations Study*, https://appliedmaths.sun.ac.za/~htouchette/archive/docs/phdthnewmain1a4.pdf ; *Description length of canonical and microcanonical models*, PRResearch (2025), https://journals.aps.org/prresearch/pdf/10.1103/1sd2-rxmy ; *Strong ensemble nonequivalence in systems with local constraints*, NJP (2022), https://iopscience.iop.org/article/10.1088/1367-2630/ac5e89
12. Håstad's switching lemma (1986): Cornell CS6810 notes (2023), https://courses.cs.cornell.edu/cs6810/2023fa/lec13-15.pdf ; Rossman 2429 notes (2019), https://www.math.toronto.edu/rossman/2429-L6.pdf ; Arora–Barak, *Computational Complexity: A Modern Approach*, ch. 14, https://theory.cs.princeton.edu/complexity/circuitlbchap.pdf
