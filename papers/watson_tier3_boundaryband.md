# WATSON-6 - Tier-3 boundary-band residual: is the "threshold boundary band" a KNOWN obstruction, does a non-product leaf escape it, and is the threshold-transverse leaf the right next stratum?

Date: 2026-12-23. HEAD at start **`193d32aa`** (`papers tier3_loop_cycle10: dial_56 (49648fff) - NO nonlinear non-coset count-move leaf reaches alpha>1/2 ...`); **`7454e17f` (dial_56 exactness fix: family count 12 -> 13, no verdict change) landed mid-room**. Finish HEAD **`7454e17f`** (this room commits only its own record). Working tree uncommitted (sister session's `lean/SettlementDialShadow.lean` edit; untracked `lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` present throughout, **untouched by this record**).

Scope: **CARRIED-BLOCKER side-investigation** into the depth-3 TC0 object. Per user ruling 2026-12-23, TIER B (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0 is UNABANDONED but carried open, NOT the settlement gate. NOT frontier-link work; carries **NO kernel evidence**. **Records + websearch/webfetch only**; python scratch in `Temp\opencode\watson_band\` **uncommitted, illustrative, NOT evidence**. **No Lean build, no Lean edit, no slot.** `lean/*.lean` NOT touched. No P=NP/P!=NP claim, no TC0 claim. Mode: **specified** (the object is the beyond-7/2 leaf partition; the field's standard objects - the star-cell partition, the mixed difference, the counting threshold, the counting compiler - are the ground for the readings).

Reader note: this is the **WATSON-6** room named by cycle 10 `papers/tier3_loop_cycle10.md` §"Build-out / disposition (cycle 11)". Predecessors read first, in order: `papers/loop_settlement_dial_56.md`, `papers/loop_settlement_dial_55.md`, `papers/watson_tier3_beyond35.md`, `papers/tier3_loop_cycle10.md`.

---

## QUESTION (effect terms)

dial_56 measured that **no** concrete nonlinear non-coset count-move leaf partition reaches mixed-decay exponent `alpha > 1/2`; the capping term is the **threshold boundary band** (`Delta != 0` forces `ones(z)` within `+-2K` of `theta`; `ones(z) ~ Binomial(2L,1/2)`; `p = Theta(K/sqrt L)` for `O(1) K`). dial_56 **CLAIMS this is a NEW obstruction** (not Nag App I's affine barrier), the star's theorem-A.4 influence/right-hit `1/2` generalised, binding EVERY count-move cell. The escape requires a **threshold-transverse non-product leaf** whose live variety makes every adversarial threshold cut it in measure `< c L^{-1/2}`.

Three questions decide the next move:

- **Q1.** Is the threshold-boundary-band obstruction **KNOWN** in the literature, is it Nag App I, a distinct named result, or new?
- **Q2.** Does ANY known object (non-product leaf: affine subspace, error-correcting code, low-degree variety, manifold, expander-derived leaf) achieve boundary-measure `< c L^{-1/2}` for all thresholds, i.e. escape the band?
- **Q3.** Is the threshold-transverse non-product leaf the **RIGHT next stratum**, or the **unbounded open problem**?

Options and where each leads:
- **KNOWN MECHANISM + NO ESCAPE:** the band is anti-concentration (Littlewood-Offord / influence), the `1/2` is a proved optimum for a class; the leaf axis is terminal; the escape is on the **residual-charge axis**, not the partition axis.
- **NEW + ESCAPE AVAILABLE:** the band is a project-internal artefact of the count-move family; a non-product leaf beats it; the leaf axis is a genuine reachable stratum.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** A **cell / leaf partition** of the input cube `{0,1}^{2L}`, split two-half (`u` left, `v` right), whose genuinely mixed dependence of a bottom counting threshold `T = 1[ones >= theta]` decays as a power of the length. The per-gate mixed difference `Delta = T(z+u+v) - T(z+u) - T(z+v) + T(z) in {-1,0,1}`; `p = Pr[Delta != 0]`; mixed-decay exponent `c = 1 + alpha` (`p ~ L^{-c}`); wire exponent `E = 2 + c = 3 + alpha` (Nag 22774131 ledger; dial_55). **Arity** = the leaf's count-change dial `K`. **Symmetry** = two-half `u`/`v` additive absorption (one-sided costs nothing). **Scale** = `L -> infinity`, `q = 2L`.

- **Domains, actors / currency / anchor (dependency order, upstream first):**
  1. **anti-concentration (probability):** sums of independent variables / their atoms; currency = the **concentration function / max atom**; anchor = the Littlewood-Offord bound. **Ground for the band.**
  2. **isoperimetry / influences (Boolean analysis):** monotone functions / boundary layers; currency = the **total influence / boundary measure**; anchor = the exact influence. **Ground for the band.**
  3. **the band (the gate boundary):** thresholds / their boundary layer; currency = the **boundary measure** (band width `K`, exponent `1/2`); anchor = the exact `p`.
  4. **the leaf (partition geometry):** cells / leaves / varieties; currency = the **mixed-decay exponent `c`**; anchor = the exact `p(L)` over the leaf.
  5. **the ledger / compiler:** wires `W`, residual population `B`, load; currency = the **wire exponent `E`**; anchor = the compiler's load bound / `acceptProb`.
  6. **threshold-circuit wire lower bounds (world home):** restrictions / active planks / surviving gates; currency = the **survival rate / decay base**; anchor = the lower-bound theorem.

- **Partition or union.** The escape object is a **UNION of two pieces**: (A) a genuinely **non-product leaf arrangement** (the product `A_L x A_R`-of-count-moves broken) and (B) the same ledger `E = 2 + (1+alpha)`. Keep them separate: dial_56 closes (A)-with-count-moves; the object lives in a genuinely non-product (A).

- **Interchangeable? (the sharp reading).** Domains 1, 2, 3, and 6's "central-limit square-root gate survival" are **the SAME quantity read at different scales** (Fig 2 :40, one evidence pool). The `1/2` in the band, the `1/2` in Nag's theorem A.4, the `sqrt` in IPS gate survival, and the `1/2` in Littlewood-Offord are **one mechanism**, not four. This governs the whole verdict.

---

## TETHER (primary - the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted line must govern the **level / arrangement / cost-open / closure-differs / absence-vs-depth / filter-vs-verdict** quantity, not a different one, or the domain is re-censused.

- **Fig 12 :103** "Composition is recursive, and the level decides what is irreducible."
  **Fig 12 :104** "A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world, and there is no bottom for the same reason Figure 4 says there is no top: the transform between levels is lossy, and the level a composition lands on remakes it."
  **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  -> What is "irreducible" (here, the band) is a **fact about a level**. The count-move leaf is one level; a non-product leaf is a **new level** over the same operands. The band is fixed at the count-move level; whether it is irreducible at a non-product level is exactly what a new level can change. *Governs the level/arrangement quantity. STRAIN flagged below.*

- **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost is the open question."
  **Fig 14 :154-155 (R14-2)** "the class inherits the cost-open status of the only banked structure-acting operator: negation joins nothing, and what a unary operator costs is open. (Fig 12 :136-137.) A reading-transform is that class's central case: it changes the bond, not the operands."
  -> The non-product leaf is a **reading-transform**: it changes the bond (the leaf arrangement) and not the operands (the gates). Its cost is **OPEN** and its composition **legal and unbounded**. So the exponent is a reading cost, not a fixed constant. *Governs the cost-open quantity -> corroborates Q3 genuine.*

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
  **Fig 6 :27** "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
  **Fig 6 :32** "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  -> dial_56's "no count-move leaf escapes" is the reading from **inside the count-move closure** (Fig 6 :27). The escape is a **new frame** (non-product leaf) = an **import** (Fig 6 :23). From inside, "no leaf escapes" is indistinguishable from genuine absence. AND: if dial_56's "NEW obstruction" is a re-mint of Nag A.4/anti-concentration **inside** the closure, it is Fig 6 :21, a rename (WATSON failure mode 1). *Governs the closure-differs / absence-vs-depth quantity -> corroborates Q3 genuine; flags the rename risk.*

- **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
  **Fig 8 :53** "Residual first, frame second."
  -> dial_56's 12-family negative is **not** an absence proof (Fig 8 :39); the residual (threshold-transverse leaf) is described **first**, the frame second. *Governs the absence-vs-budget quantity -> corroborates Q2 no-absence + Q3.*

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity . symmetry . scale"
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  -> The band lemma is a **filter** (an upper/lower bound), not the **verdict** (the exact `p`). Do not let the band (a filter) hand you a "hard cap" verdict. An escaping leaf, if held, is **imported**. *Governs the filter/witness quantity -> corroborates Q2 no-verdict + Q3.*

- **Fig 5 :43** "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."
  -> The leaf is admitted iff it pays the MDL bargain: stating the non-product arrangement plus the leftover charge costs less than the confusion it removes. *Governs the mint/pricing quantity -> corroborates.*

- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
  -> **The sharpest line here.** dial_56's band lemma, Nag's theorem A.4, and the whole anti-concentration literature **share one evidence pool** (the anti-concentration of the binomial). Their agreement is **ONE witness, not three**. *Governs the independence-of-evidence quantity -> forces the WORLD tally to count one pool.*

- **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why import exists."
  -> The partitions are the **arrangements** (unbounded); the charge machinery is the closed set. Infinite search over count-move retention never raises `alpha`; only a new arrangement (a new leaf level) does. *Governs the closure/reach quantity -> corroborates Q3.*

**Triangulation.** Fig 12 (:103-104 level decides irreducible; :5/:94 arrangement is the substance), Fig 14 (:147 cost open; R14-2 reading-transform changes the bond), Fig 6 (:21 closure; :23 closure differs; :27 depth vs absence; :32 instrument improved), Fig 8 (:39 no absence; :53 residual first), Fig 9 (:19 witness imported; :22 arity-symmetry-scale; :60 filter not verdict), Fig 5 (:43 MDL), Fig 13 (:115 arrangements unbounded) concur with **LOW mutual overlap** on three independent points: the band is a **level property** (12); the leaf is a **reading-transform whose cost is OPEN** (14); the count-move negative is a **closure-internal reading, not an absence proof** (6, 8). **TRIANGULATED.** The single-pool warning (Fig 2 :40) applies to the WORLD sources, not to these figures.

**Gap named.** No figure fixes the numeric exponent `1/2` or the decay `alpha`; the figures name the reading-transform's **cost OPEN** (Fig 14 :147) and are **SILENT** on the number. That silence is information: the world supplies the number (anti-concentration), the figures fix the SHAPE (level / cost-open / closure-differs / no-absence / filter-not-verdict). No figure is strained.

**Strain test (one flag).** Fig 12 :94 "The arrangement is the substance" sits in tension with dial_56's claim that "the cell geometry does not fix the exponent, the gate's boundary measure does." Read at the count-move level, the band is a property of the **operand** (the threshold), and dial_56 is right that count-move rearrangements do not move it. But Fig 12 :94 says the **arrangement** is the substance, and Fig 12 :103-104 says the **level** decides what is irreducible. Resolution: the band governs the operand's boundary **at the count-move level**; a genuinely different arrangement is a **new level** where a different quantity is irreducible (Fig 12 :103-104). So the strain resolves in favour of Q3-genuine: the arrangement can matter, but only at a new level. Flagged, not strained.

---

## WORLD (secondary - each source read; corroboration only)

For each: what it PREDICTS here, then corroborates | conflicts. **Fig 2 :40 governs the tally**: sources 1-6 below share one evidence pool (anti-concentration / the boundary layer). They are recorded separately for provenance, but they are **one witness**, not six.

**1. Littlewood & Offord, "On the number of real roots of a random algebraic equation (III)", Mat. Sbornik 12(54) (1943) 277-286; and Erdos (1945), the sharp equal-weight bound.** Read via Wikipedia (Littlewood-Offord problem, rev. 17 Nov 2026) and the extremal-combinatorics notes. Verbatim: *"not more than cr2n(log n)n^{-1/2} of the 2^n possible subsums of S fall into the disc"* (LO 1943); and Erdos 1945 *"improved the upper bound ... to (n choose floor(n/2)) ~ 2^n / sqrt(pi n / 2) ... This bound is sharp; equality is attained when all vectors in S are equal."*
*Predicts:* the max atom of a sum of `n` equal-weight signs is `Theta(1/sqrt n)`, **tight**, and the **equal-weight case is the extremal concentrating case**. The counting threshold `T = 1[ones >= theta]` is exactly this extremal case, so its boundary band `Theta(K/sqrt L)` is a tight floor; any unequal-weight (general-position) threshold is **thinner**, but the adversary chooses the equal-weight counting threshold. **Corroborates:** the band is anti-concentration, a KNOWN tight quantity, NOT a new obstruction. Predicts **no escape via weight choice**.

**2. Fox, Kwan & Sauermann, "Combinatorial anti-concentration inequalities, with applications", Math. Proc. Cambridge Philos. Soc. 171(2) (2021); arXiv:1905.12142 (2019).** Verbatim (abstract/body): *"We prove several different anti-concentration inequalities ..."*; and the displayed form `Pr(|f(xi) - x| < s) <= max_t (n choose t) p^t (1-p)^{n-t} + o(1/sqrt n) = O(1/sqrt n)`, and for subgraph counts `Pr(X_H(G) = x) = O(1/sqrt r)`.
*Predicts:* anti-concentration `O(1/sqrt n)` is a **general combinatorial phenomenon** (many statistics), i.e. the band is a known broad effect. Note the direction: this is an **upper** bound (the escape direction), tight only for the extremal statistics. **Corroborates:** the mechanism is known and general; **conflicts** with any claim that the band is a project-internal artefact.

**3. Kahn, Kalai & Linial, "The influence of variables on Boolean functions", FOCS 1988; Benjamini, Kalai & Schramm, "Noise sensitivity of Boolean functions and applications to percolation", Publ. Math. IHES 90 (1999).** Read via theoryofcomputing.org (Special Issue on Analysis of Boolean Functions, foreword) and the KKL-theorem notes. Verbatim (KKL glossary): *"Every balanced Boolean function on n variables has at least one coordinate with influence Omega((log n)/n)"*; and total influence of a balanced threshold is `Theta(sqrt n)` (each of `n` coordinates has influence `Theta(1/sqrt n)`).
*Predicts:* the boundary layer of a balanced threshold is `Theta(1/sqrt n)`, and the total influence is `Theta(sqrt n)`. This is **Nag's Lemma A.3** (`sum_i Inf_i(T) <= sqrt f`, i.e. `I_L <= sqrt f`). **Corroborates:** the "1/2" in Nag's `3/2 = 1 + 1/2` is the influence exponent, i.e. anti-concentration; the band and A.4 are the same pool.

**4. Bollobas & Leader, "Edge-isoperimetric inequalities in the grid", Combinatorica 11(4) (1991) 299-314; "Isoperimetric inequalities and fractional set systems", JCTA (1991).** Read via ScienceDirect and digitalcommons.memphis.edu. Verbatim: *"This result generalises Harper's theorem on the isoperimetric inequality in the cube"*; the boundary measure of a monotone family is an isoperimetric profile.
*Predicts:* the boundary layer of a monotone (threshold) family is an isoperimetric quantity with a known profile; the majority/threshold boundary is `Theta(1/sqrt n)`. **Corroborates:** the band is the isoperimetric boundary of the threshold, a KNOWN quantity.

**5. Impagliazzo, Paturi & Saks, "Size-depth tradeoffs for threshold circuits", SIAM J. Comput. 26(3) (1997) 693-707 (STOC 1993).** Read via cseweb.ucsd.edu (Paturi's paper page) and the ScaleShift bibliography. Verbatim (ScaleShift Sec. 3.1): *"Sparse blocks with orthogonal sign patterns defeat any single monotone orientation and trap gate survival at the central-limit square root of the survival rate."*; Table 1: single-step survival `Theta(sqrt q)`, wire decay base `1 + sqrt 2 ~ 2.414` (for IPS 1997 and Chen-Santhanam-Srinivasan 2018).
*Predicts:* the **"central-limit square-root" gate survival `Theta(sqrt q)`** is the **known** obstruction that has stalled the parity wire decay base at `1 + sqrt 2` for three decades. This is exactly the boundary band in the restriction/active-plank language. **Corroborates:** the band is a KNOWN, 30-year-standing obstruction in threshold-circuit wire lower bounds, NOT a new one.

**6. Zhou & Li, "ScaleShift: Base-Two Wire Lower Bounds for Threshold Circuits", arXiv:2612.00239v3 (14 Dec 2026).** Read via the arXiv HTML. Verbatim (abstract): *"our single-step square-root degree rate is optimal for constant-margin interior product rounding, and any sharper rate would improve hypercube edge slicing."*; and (Sec. 3.1) *"it lands inside a narrow active plank with probability proportional to the square root of the survival rate"*; and the "active plank" definition (eq. 1): *"A bottom gate can remain non-constant across surviving inputs only when its fixed sum falls close enough to theta for the live weights to flip the sign ... the fixed assignment must land inside the active plank."*
*Predicts:* (a) the `sqrt` / `1/2` rate is **PROVED optimal** for constant-margin interior product-rounding schemes (a named, method-scoped optimality = a **named partial barrier** at the `1/2` exponent); (b) a cleverer multiscale (dyadic, infinity-norm) restriction lowers the base `2.414 -> 2` but does **not** beat the `sqrt` within that class. **Corroborates:** the band's `1/2` is a known and even proved-tight rate; no known object beats it in the named class. This is the closest thing in the literature to dial_56's "band," and it is **already named** (the active plank / the central-limit square root).

**7. Nag, *Wire-Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold Circuits*, Zenodo 10.5281/zenodo.22774131 (15 Sept 2026).** Read from `Temp\opencode\watson_batch\nag72.txt` (full text, extracted by the WATSON-4 room). Verbatim, **Lemma A.3**: *"A threshold's total influence. If a threshold depends on f input coordinates, then sum_i Inf_i(T) <= sqrt f under the uniform cube distribution."* **Theorem A.4**: *"Pr[Delta T != 0] <= 2 I_L(T)/(b+1) min{1, f_R/(b+1)} <= 2 f/(b+1)^{3/2} <= C0 r^{3/2} f / n^{3/2}"*, proof idea: *"The left sensitivity, averaged over a uniform center, is a total influence, at most sqrt f after monotonization; the right hit costs f/(b+1). The two flips are independent, so the costs multiply, and balancing the two support regimes gives the 3/2 power."* **Appendix I, Theorem I.2**: *"One finite-description layer obstructs every affine leaf. ... simultaneously for every affine Boolean k-flat V ... #{i : T_i is nonconstant on V} >= c m min{k/sqrt n, 1}"*, interpretation: *"changing from coordinate restrictions to arbitrary affine restrictions cannot make the square-root cost ... sublinear in n ... It does not constrain a different representation of the restricted output, and it does not apply to the nonlinear product stars."*
*Predicts:* the `1/2` in `3/2 = 1 + 1/2` is the **influence/anti-concentration** exponent (`I_L <= sqrt f`, Lemma A.3), i.e. the SAME band; App I is a **survivor-population** obstruction on **affine flats**, a different quantity and class. **Corroborates:** dial_56 is right that the band is **not** App I, but the band **is** A.4's own mechanism (dial_56 says so verbatim: "the star's own theorem-A.4 influence/right-hit 1/2 ... generalised"). So the band is **not new in mechanism**; only its **scope** (all `O(1)`-move non-coset cells) is new.

**8. Restricted isometry / subspace embeddings (Johnson & Lindenstrauss 1984; Candes & Tao 2005 RIP; Woodruff & Zhang 2013 oblivious subspace embeddings).** Read via the JL/RIP survey hits (GT lecture notes; ergodicity.net). Verbatim (JL statement): *"any set of p points ... can be embedded into O(delta^{-2} log p) dimensions"*; RIP: a matrix preserves the norm of every vector in a subspace.
*Predicts:* a `d`-dimensional subspace's restriction of a threshold is a threshold on `d` coordinates (after the linear map), so its boundary band is `Theta(1/sqrt d) >= Theta(1/sqrt n)` for `d <= n`. Subspaces are **worse or equal**, never better. **Corroborates:** affine subspaces do NOT escape the band (consistent with dial_56's subcube `c -> 1`). **Conflicts** with any hope that a subspace-embedding trick beats the band.

**World tally.** 8 threads read (6 opened primaries + 2 read via secondary pages). Grading: **the anti-concentration pool (sources 1-3, plus Nag source 7) is decisive** and **corroborates the figures** - the band is the Littlewood-Offord/influence `1/2`, a KNOWN tight quantity; **source 5 (IPS)** shows it is a 30-year-standing KNOWN obstruction in exactly this wire-lower-bound setting; **source 6 (Zhou-Li)** shows the `1/2` is a **named, proved optimum** for a class; **source 8 (RIP/JL)** shows subspaces do not escape. **No source conflicts** with the figures. **Fig 2 :40 caveat:** sources 1-3, 5, 6, 7 are **one evidence pool**; their agreement is **one witness**, not five. The world does **not** supply an escaping object.

---

## VERDICT (from the figures)

The figures decide; the world corroborates.

**The threshold-boundary-band obstruction is KNOWN in mechanism (anti-concentration / Littlewood-Offord / influence; in the threshold-circuit literature it is the "central-limit square-root" gate survival / the active plank), is the SAME as Nag's theorem A.4 influence/right-hit `1/2` (NOT Nag App I), and is not a distinct named result. dial_56's "NEW" is a SCOPE extension only. No known object escapes; the `1/2` is a proved optimum for a named class. The threshold-transverse non-product leaf is the RIGHT next thing to TEST, but the pool predicts it will NOT escape; the escape, if any, is on the residual-charge axis, not the partition axis.**

1. **The band is a level property, and its mechanism is anti-concentration** (Fig 12 :103-104; Littlewood-Offord tight bound; KKL influences; Nag Lemma A.3). `p = Theta(K/sqrt L)` is the anti-concentration value of the counting threshold, tight by the equal-weight extremal case. **This is the SAME quantity as A.4's `1/2`** (Nag Lemma A.3 is `I_L <= sqrt f`; dial_56 says so). So dial_56's **"NEW obstruction" is a rename at the mechanism level** (Fig 6 :21; WATSON failure mode 1). What is genuinely new is the **scope**: the band binds all `O(1)`-move non-coset cells, not only the star. **Honest status: KNOWN mechanism, scope-extended; "new" is overstated.**
2. **It is not Nag App I.** App I (Theorem I.2) is a **survivor-population** obstruction on **affine flats** for a square-root-charge compiler (a different quantity, a different class). The band is a **boundary-measure** obstruction on any count-move cell. They agree in value (`c = 3/2`) and differ in class. dial_56's distinction is correct.
3. **No known object escapes** (Q2). Affine subspaces give band `Theta(1/sqrt d) >= Theta(1/sqrt n)` (worse or equal; RIP/JL source 8; dial_56's subcube `c -> 1`). Codes behave like subspaces (weight distribution binomial-like). The "spread variety" escape (band `~ K/n`) is defeated by the adversary's **support knob**: a weight-spread variety admits a sparse support (one coordinate each half) that concentrates the restricted sum (illustrative scratch only, not evidence), and a weight-balanced variety gives the binomial band `Theta(1/sqrt n)` at full support. The `1/2` rate is **proved optimal** for constant-margin interior product-rounding (Zhou-Li source 6). So the answer to Q2 is **no known escaping object**: "import unavailable here" for the object, **but the frame is named** (anti-concentration / isoperimetric boundary / central-limit square-root survival).
4. **The count-move negative is a closure-internal reading, not an absence proof** (Fig 6 :27; Fig 8 :39). The escape is a **new frame** (non-product leaf) = an import (Fig 6 :23), a **reading-transform whose cost is OPEN** (Fig 14 :147, R14-2), a **new level** (Fig 12 :103-104). So the threshold-transverse non-product leaf is the **RIGHT next stratum to test** (Q3, genuine).
5. **But the pool predicts it does not escape** (Fig 2 :40: one pool; Littlewood-Offord tightness; IPS stall; Zhou-Li optimality). The `sqrt` is a **floor for any measure the adversary can concentrate**, and the adversary has the support knob. So the most likely outcome of dial_57 is that the non-product leaf also caps at `alpha = 1/2`; the escape then moves to the **residual-charge axis** (Nag §7 item 1: "a contraction of genuinely mixed residuals cheaper than the square root"), not the partition axis. That makes the **leaf axis terminal** and the **charge axis** the live frontier.

**Cost if wrong:** loops spent re-reading the star/count-move frame as if the band were a wall, or as if a non-product leaf were free (a Fig 1 :22 rename of a closed closure, or a Fig 6 :21 re-mint). **Undoable:** yes - record-only, no kernel claim, no Lean, no slot. **Reversed by:** (i) an explicit non-product leaf (subspace/code/variety/manifold/expander-leaf) with boundary measure `< c L^{-1/2}` for **all** thresholds, which would make the leaf axis a reachable stratum and confirm dial_56's "new" as a genuine gap; or (ii) a proof that the band is a floor for **every** measure (making 7/2 a hard cap of the partition axis and moving the residual wholly to the charge axis); or (iii) a named theorem in the literature that the band is a distinct obstruction from A.4 (which I did not find).

---

## DISTANCE (iterative question: the beyond-3.5 / cycle-11 track)

- **N_before -> N_after.** Before: one named open term ("is the boundary-band obstruction known; does a non-product leaf escape; is the leaf the right stratum"). After: **one term closed and one spawned**: the "known or new" question is **closed** (KNOWN mechanism / scope-extended; not App I; not a distinct named result); the spawned term is "does ANY concrete non-product leaf (subspace / code / variety) achieve `p = o(L^{-1/2})` for all thresholds" (dial_57's concrete target), with the honest prior that the pool predicts NO. Net shift: **zero-to-positive** (a decision made, a target minted with a prior).
- **Depth.** Zoom = the **depth-two wire-exponent leaf-partition route** (not the depth-3 TC0 wall). The depth-3 TC0 wall (C8) is **unmoved**.
- **error_named.** Specific: the anti-concentration / Littlewood-Offord / influence `1/2` (the band), and the adversary's support knob. Not a vague obstruction.
- **ETA / triangulation.** Term count (one closed, one spawned), closure rate (one loop), and error specificity agree -> the estimate is real. **Cross-pool caution:** the band (dial_56), A.4 (Nag), and the literature are **one evidence pool** (Fig 2 :40); the triangulation is on the **figures** (12, 14, 6/8, 9, 13), not on the world.

---

## SHAPE OF THE SOUGHT OBJECT (slots / bonds / falsifiers / prices)

Written as an ordinary term (Fig 5 :65-66), the sought shape. This is the **dial_57 target**; the prior is that it does not exist.

```
OBJECT (the escaping non-product leaf).  A leaf / variety V of the input cube,
NOT a translate of a product A_L x A_R (the product broken), whose live set is cut
by EVERY adversarial counting threshold hyperplane {sum_{j in S} x_j = theta}
(S spanning both halves) in relative measure < c L^{-1/2}, so the mixed-difference
probability p = o(L^{-1/2}) and the mixed-decay exponent c > 3/2 (alpha > 1/2)
through the identical ledger E = 2 + c.

  SLOTS (the parts):
   - the non-product leaf V (affine subspace / ECC / low-degree variety / manifold
     / expander-derived leaf), not a product of count-moves;
   - the two live halves (u, v) and the additive one-sided absorption
     (Delta in {-1,0,1});
   - the adversarial support S (both halves) and threshold theta;
   - the ledger E = 2 + (1+alpha) and the counting compiler's load allowance.

  BONDS (the relations that carry the meaning):
   - the ABSORPTION: one-sided behaviour costs nothing; only left-right
     coincidences are charged -> the mixed-decay exponent alpha;
   - the THRESHOLD-TRANSVERSALITY: V meets every counting hyperplane in o(L^{-1/2})
     (this is the bond that must be broken, and it is the one the band forbids);
   - the MDL ledger (the same ledger at every level, Fig 12 :103-104).

  FALSIFIERS (what would break it):
   - a threshold whose boundary band meets V in Omega(L^{-1/2}) (the band lower
     bound; the pool predicts this ALWAYS happens via the support knob);
   - a V whose weight distribution is weight-balanced (binomial band at full
     support) or weight-spread (concentrated by a sparse support);
   - any V where the parallelogram / mixed-difference structure is absent
     (then the leaf is not a count-move cell and does not enter the ledger).

  PRICES (two currencies, NOT summed - Fig 12 :125-126):
   - BITS (description): the leaf's description / the partition specification;
   - ACTIONS (finding out whether it holds): the counting pass;
   - the exchange: a dimension factor in samples rather than a union bound in error.

  FRAME: NAMED - anti-concentration / Littlewood-Offord / isoperimetric boundary /
  central-limit square-root gate survival (the active plank).  The frame's OWN
  results (LO tightness; IPS stall at 1+sqrt2; Zhou-Li interior-rounding optimality)
  PREDICT that no such object exists.  So this is a NEGATIVE import: the frame is
  named, the object is not exhibited.
```

---

## STOP - the three closing answers

**(i) Is the boundary-band obstruction NEW or KNOWN?**
**KNOWN in mechanism, NEW only in scope.** The band `p = Theta(K/sqrt L)` is the **anti-concentration** of the counting threshold: the equal-weight **Littlewood-Offord / Erdos** extremal case (LO 1943, Erdos 1945; Fox-Kwan-Sauermann 2021), equivalently the **influence / boundary layer** of a balanced threshold (KKL 1988; Benjamini-Kalai-Schramm 1999; Bollobas-Leader 1991), equivalently Nag's **Lemma A.3** (`I_L <= sqrt f`) and the **`1/2` of theorem A.4**. In the threshold-circuit wire-lower-bound literature it is the **"central-limit square-root" gate survival / the active plank** (IPS 1997, base `1 + sqrt 2`, stalled 30 years; Zhou-Li 2026, base 2, with the `1/2` **proved optimal** for constant-margin interior product-rounding). **It is NOT Nag App I** (App I is a survivor-population obstruction on affine flats; dial_56 is right). **It is not a distinct named result**; it is the standard anti-concentration read in the Nag ledger. So dial_56's "NEW OBSTRUCTION" is **overstated at the mechanism level**: the honest status is "known mechanism (anti-concentration / Littlewood-Offord / influence), scope-extended to all `O(1)`-move non-coset cells." Per Fig 6 :21 and WATSON failure mode 1, this is close to a **rename**; the genuine content is the **scope**.

**(ii) Does a non-product leaf escape, and its exact shape + frame, or "import unavailable here"?**
**No known object escapes: "import unavailable here" for the OBJECT; the FRAME is NAMED (not unavailable).** Affine subspaces give band `Theta(1/sqrt d) >= Theta(1/sqrt n)` (RIP/JL; dial_56's subcube `c -> 1`); codes behave like subspaces; the "spread variety" escape is defeated by the adversary's support knob (a sparse support spanning both halves concentrates the restricted sum), and a weight-balanced variety gives the binomial band at full support; the `1/2` is a proved optimum for a named class (Zhou-Li). The sought shape (slots/bonds/falsifiers/prices) is written above; the frame is **anti-concentration / Littlewood-Offord / isoperimetric boundary / the active plank**, and the frame's own results **predict non-existence**. Per Fig 8 :39 and Fig 9 :60, this is **not an absence proof** and the band is a **filter, not the verdict**: the leaf remains the right thing to **test** (dial_57), with the honest prior that it does not escape.

**(iii) A genuine NEXT STRATUM, or the UNBOUNDED open problem?**
**A genuine next stratum to TEST, but the pool predicts it is terminal for the partition axis.** By the figures, the threshold-transverse non-product leaf is a **new level** (Fig 12 :103-104), a **reading-transform whose cost is OPEN** (Fig 14 :147, R14-2), an **import from a differing closure** (Fig 6 :23), and the count-move negative is a **closure-internal reading, not an absence proof** (Fig 6 :27; Fig 8 :39). So it is the **right next stratum** (dial_57). BUT the world's one evidence pool (Fig 2 :40: anti-concentration) **predicts the band is a floor for any measure the adversary can concentrate**, so the leaf most likely caps at `alpha = 1/2`. If so, the partition axis is **terminal**, and the **unbounded open problem** is reached on the **residual-charge axis** (Nag §7 item 1: "a contraction of genuinely mixed residuals cheaper than the square root"), not the partition axis. **So: genuine next stratum (testable, dial_57), with the honest expectation that it closes the partition axis and relocates the residual to the charge axis.**

**No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + websearch/webfetch only, per brief; no slot use; no Lean; `lean/*.lean` untouched - sister session's uncommitted `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` / `buildlog.txt` present throughout, untouched).
- **Scratch (python-only, uncommitted, NOT cited as evidence):** `Temp\opencode\watson_band\band_probe.py` and `band_probe2.py` (illustrative only: band measure of the counting threshold on cube / subcube / middle layer / one-per-weight / random subset / random code, over supports spanning both halves). No number here is produced by this room as evidence. The quoted constants are Nag's and the cited authors'.
- **Nag text:** `Temp\opencode\watson_batch\nag72.txt` (Nag 22774131 full text, extracted by the WATSON-4 room; read this room, not regenerated): Lemma A.3 (line ~930), Theorem A.4 (line ~970), Appendix I Theorem I.2 (line ~3199).
- **HEAD:** start/finish `193d32aa`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` - Fig 12 :5,:94,:103-104; Fig 14 :147,:154-155 (R14-2); Fig 6 :21,:23,:27,:32; Fig 8 :39,:53; Fig 9 :19,:22,:60; Fig 5 :43; Fig 2 :40; Fig 13 :115.

World (SECONDARY; each read, quoted above):
1. J. E. Littlewood & A. C. Offord, "On the number of real roots of a random algebraic equation (III)", Rec. Math. (Mat. Sbornik) 12(54) (1943) 277-286; P. Erdos (1945), sharp equal-weight bound. Read via https://en.wikipedia.org/wiki/Littlewood%E2%80%93Offord_problem (rev. 17 Nov 2026).
2. J. Fox, M. Kwan & L. Sauermann, "Combinatorial anti-concentration inequalities, with applications", Math. Proc. Cambridge Philos. Soc. 171(2) (2021); arXiv:1905.12142 (2019) - https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/combinatorial-anticoncentration-inequalities-with-applications/D3A6E6214B22829644D97E00D108A1AE
3. J. Kahn, G. Kalai & N. Linial, "The influence of variables on Boolean functions", FOCS 1988; I. Benjamini, G. Kalai & O. Schramm, "Noise sensitivity of Boolean functions and applications to percolation", Publ. Math. IHES 90 (1999). Read via https://theoryofcomputing.org/articles/v009a016/ and https://victorlecomte.com/notes/kahn-kalai-linial-theorem.html
4. B. Bollobas & I. Leader, "Edge-isoperimetric inequalities in the grid", Combinatorica 11(4) (1991) 299-314; "Isoperimetric inequalities and fractional set systems", JCTA (1991). Read via https://www.sciencedirect.com/science/article/pii/0097316591900229 and https://digitalcommons.memphis.edu/facpubs/4558/
5. R. Impagliazzo, R. Paturi & M. E. Saks, "Size-depth tradeoffs for threshold circuits", SIAM J. Comput. 26(3) (1997) 693-707 (STOC 1993) - https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiSaks_1993_stoc.pdf
6. H. Zhou & J. Li, "ScaleShift: Base-Two Wire Lower Bounds for Threshold Circuits", arXiv:2612.00239v3 (14 Dec 2026) - https://arxiv.org/html/2612.00239v3
7. D. Nag, "Wire-Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold Circuits", Zenodo 10.5281/zenodo.22774131 (15 Sept 2026) - read via `Temp\opencode\watson_batch\nag72.txt` (Lemma A.3, Theorem A.4, Appendix I Theorem I.2).
8. W. B. Johnson & J. Lindenstrauss (1984); E. Candes & T. Tao, "Decoding by linear programming" (RIP, 2005); D. Woodruff & Q. Zhang, "Subspace embeddings" (2013). Read via https://faculty.cc.gatech.edu/~ssingla7/courses/Fall20cos521/lec12.pdf and https://ergodicity.net/2012/11/18/johnson-lindenstrauss-restricted-isometry-rip-for-each-vs-for-all-and-all-that/

In-repo banked rows read: `papers/loop_settlement_dial_56.md`; `papers/loop_settlement_dial_55.md`; `papers/watson_tier3_beyond35.md`; `papers/tier3_loop_cycle10.md`.
