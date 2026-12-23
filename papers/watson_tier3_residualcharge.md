# WATSON-7 — Tier-3 residual-charge axis: is "a contraction of genuinely mixed residuals cheaper than the square root" a KNOWN named problem or new, does any sub-sqrt contraction exist, and is the charge axis a genuine next stratum or the unbounded open problem?

Date: 2026-12-23. HEAD at start **`629fa68e`** (`papers tier3_loop_cycle11 addendum: dial_57 (55b3d1e1) CONFIRMS WATSON-6 ... PARTITION AXIS TERMINAL ... relocate to the residual-charge axis (Nag sec7 item1)`). **dial_57 `55b3d1e1` + its cycle-11 addendum `629fa68e` landed mid-brief** (the partition-axis test came back negative; the residual is now formally on the charge axis). Finish HEAD **`629fa68e`** (this room commits only its own record). Working tree uncommitted (sister session's `lean/SettlementDialShadow.lean` edit; untracked `lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` present throughout, **untouched by this record**).

Scope: **CARRIED-BLOCKER side-investigation** into the depth-3 TC0 object. Per user ruling 2026-12-23, TIER B (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0 is UNABANDONED but carried open, NOT the settlement gate. NOT frontier-link work; carries **NO kernel evidence**. **Records + websearch/webfetch only**; python scratch (had it been needed) in `Temp\opencode\watson_charge\` **uncommitted, illustrative, NOT evidence** — no python number is produced by this room. **No Lean build, no Lean edit, no slot.** `lean/*.lean` NOT touched. No P=NP/P!=NP claim, no TC0 claim. Mode: **specified** (the object is the beyond-7/2 residual charge; the field's standard objects — the mixed-residual population `B`, the counting compiler's load allowance, the matrix variance statistic, the trace-moment sampler, the chaining/entropy integral — are the ground for the readings).

Reader note: this is the **WATSON-7** room named by cycle 11 `papers/tier3_loop_cycle11.md` §"Build-out / disposition (cycle 12)": *"WATSON-7: is the residual-charge axis known; what contraction exists."* Predecessors read first, in order: `papers/watson_tier3_boundaryband.md` (WATSON-6), `papers/loop_settlement_dial_56.md`, `papers/watson_tier3_beyond35.md` (WATSON-5), `papers/tier3_loop_cycle11.md`; plus the mid-room `papers/loop_settlement_dial_57.md` and `papers/tier3_loop_cycle10.md`.

---

## QUESTION (effect terms)

WATSON-6 (`5e1f280f`) closed the **partition axis**: the threshold boundary band `p = Θ(K/√L)` is the **known** anti-concentration / influence `1/2` (Littlewood–Offord, KKL, Nag Lemma A.3 / theorem A.4, the active plank), and dial_57 (`55b3d1e1`) then **confirmed** it for non-product leaves: `B(V) = max_θ Pr[Δ≠0]` depends only on the leaf's joint weight histogram, so **breaking the product `A_L × A_R` is inert** under the symmetric counting gate; fourteen concrete non-product leaves all have `B(V)·√L → const > 0`. **No leaf of the tested class escapes; the partition axis is terminal.** The residual **relocates** to the **residual-charge axis** (Nag §7 item 1, verbatim below): *"a contraction of genuinely mixed residuals cheaper than the square root."*

Three questions decide the next move:

- **Q1.** Is the residual-charge axis a **KNOWN named problem**, or new?
- **Q2.** Does **any** known contraction of mixed residuals (beyond the square root) exist — in the wire-lower-bound literature or elsewhere (matrix/operator inequalities, chaining, entropy method, concentration)?
- **Q3.** Is the charge axis a **genuine next stratum to TEST**, or the **unbounded open problem** (does `α → ∞` live here, or is it fenced by natural proofs at depth 3)?

Options and where each leads:
- **KNOWN MECHANISM + NO SUB-SQRT CONTRACTION:** the charge `√B` is the **variance/CLT square root** of a sum of independent terms (matrix Bernstein / non-commutative Khintchine / generic chaining), **sharp in both directions**; the figures call its cost **OPEN** but the world supplies a floor; the charge axis is terminal too, and the residual is the **unbounded** `α → ∞` arrangement problem, fenced by natural proofs at depth 3.
- **NEW + A SUB-SQRT CONTRACTION EXISTS:** a structurally cheaper contraction (exploiting the one-sided absorption / a low-rank or sparse support) beats `√B`; the charge axis is a **genuine reachable stratum**.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** The **residual charge**: the cost the counting compiler pays to **contract** (estimate the conditional potential from) the genuinely mixed residual population `B`. In Nag's ledger the compiler pays `√B`, and the load `√B ≲ q` gives the cap `W ≲ q^{7/2}` (Nag §1 schematic, verbatim: *"The counting compiler pays roughly √B, and that cost must fit inside the compiler's linear-in-q load allowance. The largest affordable cap is therefore [√(W/q^{3/2}) ≲ q] ⇔ W ≲ q^{7/2}"*). **General charge** `B^β` (`β = 1/2` is the square root): `B^β ≲ q` with `B = W/q^{1+α}` gives

  ```
     W  ≲  q^{(1+α) + 1/β},     i.e.   E = (1+α) + 1/β.
  ```

  At `α = 1/2`, `β = 1/2`: `E = 3/2 + 2 = 7/2` (checks). A **cheaper-than-square-root contraction** is `β < 1/2`, giving `E > 7/2`. Nag's eq (6) decomposes the load exponent `11/4 = 2 + 3/4`, where the `3/4` is *"from the square root of the mixed-residual population"* (i.e. `(1/2)·(3/2)`); the threshold case pays one further `√L`. **Arity** = the residual sum's term count / the matrix dimension (the population `B`). **Symmetry** = the two-half `a⊗b` absorption (one-sided behaviour is free; only the left–right coincidences, the residual matrix, are charged). **Scale** = `q → ∞`; the charge exponent `β`.

- **Domains, actors / currency / anchor (dependency order, upstream first):**
  1. **matrix concentration (probability):** sums of independent random matrices / their operator norms; currency = the **matrix variance statistic** `v(Z) = max{‖Σ E S_k S_k*‖, ‖Σ E S_k* S_k‖}`; anchor = the **exact** `E‖Z‖`. **Ground for the charge.**
  2. **non-commutative Khintchine / operator space:** Rademacher sums / Schatten norms; currency = the **Rademacher norm** `R((Z_i)) = max(‖(Σ Z_i* Z_i)^{1/2}‖, ‖(Σ Z_i Z_i*)^{1/2}‖)`; anchor = the **exact** Khintchine constants.
  3. **chaining / entropy (generic chaining):** processes / covering numbers; currency = the **γ₂ functional** / the entropy integral `∫ √(log N(T,d,ε)) dε`; anchor = the **exact** `E sup X_t`.
  4. **the ledger / compiler:** residual population `B`, load, wire exponent `E`; currency = the **wire exponent** `E = (1+α) + 1/β`; anchor = the compiler's **load bound / `acceptProb`**.
  5. **threshold-circuit wire lower bounds (world home):** restrictions / active planks / surviving gates; currency = the **survival rate / decay base**; anchor = the **lower-bound theorem**.
  6. **the number-theoretic square-root barrier (a DIFFERENT field, analogue only):** short character sums / intervals; currency = the **interval-length exponent** vs `p^{1/2}`; anchor = the **Burgess / Weil estimate**. Used **only** as a low-overlap analogue for "can a `√` barrier be broken at all."

- **Partition or union.** The charge object is a **UNION of two pieces**: (A) a **contraction cheaper than the square root** (`β < 1/2`, the object) and (B) the **same ledger** `E = (1+α) + 1/β`. Keep them separate: dial_57 closes (A)-with-partitions; the charge axis is (A)-with-contractions.

- **Interchangeable? (the sharp reading).** Domains **1, 2, 3** are **the SAME quantity read at different scales**: the **second-moment / variance square root** of a sum of independent terms — the matrix variance statistic `√v(Z)`, the Rademacher norm `R`, and the chaining `√(log N)` are one CLT/variance mechanism (Fig 2 :40, one evidence pool). AND domain **5**'s "central-limit square-root gate survival" is **the same pool** as WATSON-6's boundary band. So the **charge `√` and the band `√` are ONE evidence pool**: the relocation from the partition axis to the charge axis does **not** leave the pool. Domain **6** is the one **low-overlap** analogue (a genuinely independent field). This governs the whole verdict.

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted line must govern the **level / arrangement / cost-open / closure-differs / absence-vs-depth / two-currency / filter-vs-verdict** quantity, not a different one, or the domain is re-censused.

- **Fig 12 :125** "A composition costs in two currencies, and they do not add."
  **Fig 12 :126** "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall. It proposes arrangements it cannot afford to test, and the budget is what decides how much of the space is reached at all."
  **Fig 12 :130** "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."
  -> The residual charge is an **ACTION** cost: the compiler's cost of *finding out whether* the residual holds (the contraction pass). The partition description is the **BITS** cost. The two are **not summed**; the charge is one of the two readings, held apart. *Governs the two-currency quantity. STRAIN flagged below.*

- **Fig 12 :103** "Composition is recursive, and the level decides what is irreducible."
  **Fig 12 :104** "A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world, and there is no bottom for the same reason Figure 4 says there is no top: the transform between levels is lossy, and the level a composition lands on remakes it."
  **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  -> The charge `√B` is a **level property**. The partition axis is one level; a **contraction** is a **new level** over the same operands (the gates). Whether `√B` is irreducible at a contraction level is exactly what a new level can change. *Governs the level/arrangement quantity. STRAIN flagged below.*

- **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost is the open question."
  **Fig 14 :154-155 (R14-2)** "the class inherits the cost-open status of the only banked structure-acting operator: negation joins nothing, and what a unary operator costs is open. (Fig 12 :136-137.) A reading-transform is that class's central case: it changes the bond, not the operands."
  -> The contraction is a **reading-transform**: it changes the **bond** (the charge / the contraction map) and not the **operands** (the gates). Its cost is **OPEN** and its composition **legal and unbounded**. So the charge exponent is a reading cost, not a fixed constant. *Governs the cost-open quantity -> corroborates Q3 genuine.*

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
  **Fig 6 :27** "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
  **Fig 6 :32** "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  -> A cheaper contraction found **inside** the star/affine closure (a retention-parameter change) is a **re-mint** (Fig 6 :21; rename risk). The cheaper contraction must be an **import from a frame whose closure differs** (matrix concentration / chaining) (Fig 6 :23). AND: "no sub-sqrt contraction exists" read from **inside** the star frame is indistinguishable from genuine absence (Fig 6 :27). The contraction instrument (trace moment / matrix Bernstein) is **improved from a worse instrument** (Fig 6 :32). *Governs the closure-differs / absence-vs-depth / instrument-improvement quantity -> corroborates Q2 no-absence + Q3 genuine; flags the rename risk.*

- **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
  **Fig 8 :53** "Residual first, frame second."
  **Fig 8 :45** "Two frames together reach what neither reaches alone."
  **Fig 8 :46** "Composition crosses the boundary between them, and that surplus is where imports live."
  -> No source gives an **absence proof** of a sub-sqrt contraction (Fig 8 :39); the charge residual is described **first**, the frame **second** (Fig 8 :53); the surplus lives where the star closure and the concentration closure differ (Fig 8 :45-46). *Governs the absence-vs-budget / residual-first / union-surplus quantity -> corroborates Q2 no-absence + Q3.*

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  -> The charge residual is described in **arity · symmetry · scale** before any frame is matched; the matrix-Bernstein / chaining `√` is a **filter** (a bound), never the **verdict** (the exact contraction cost). Do not let the `√` (a filter) hand you a "hard floor" verdict. A sub-sqrt witness, if held, is **imported**. *Governs the filter/witness quantity -> corroborates Q2 no-verdict + Q3.*

- **Fig 5 :42** "The acceptance test is a bargain, not a threshold."
  **Fig 5 :43** "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."
  **Fig 5 :33** "The three guards are a product, not a checklist."
  -> The cheaper contraction is admitted iff it pays the MDL bargain: stating the contraction + the leftover charge costs less than the confusion it removes. *Governs the mint/pricing quantity -> corroborates.*

- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
  -> **The sharpest line here.** The charge `√` (matrix concentration / non-commutative Khintchine / chaining) and the band `√` (anti-concentration / Littlewood–Offord / influence) **share one evidence pool** (the variance/CLT square root of an independent sum). Their agreement is **ONE witness, not many**. *Governs the independence-of-evidence quantity -> forces the WORLD tally to count one pool; rules that the charge-axis relocation does NOT leave the pool.*

- **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why import exists."
  **Fig 13 :118** "So a frame can search without end and still not arrive: infinite effort inside a finite reach."
  -> The **contractions are the arrangements** (unbounded); the **charge machinery is the closed set**. Infinite search over the star's retention parameters never lowers `β`; only a new arrangement (a new contraction level) does. The unbounded `α → ∞` target is the *unbounded* arrangement problem, not a single next point. *Governs the closure/reach quantity -> corroborates Q3.*

**Triangulation.** Fig 12 (:103-104 level decides irreducible; :5/:94 arrangement is the substance; :125-126/:130 the two currencies held apart), Fig 14 (:147 cost open; R14-2 reading-transform changes the bond), Fig 6 (:21 closure; :23 closure differs; :27 depth vs absence; :32 instrument improved), Fig 8 (:39 no absence; :53 residual first; :45-46 union surplus), Fig 9 (:19 witness imported; :22 arity-symmetry-scale; :60 filter not verdict), Fig 5 (:42-43 MDL bargain; :33 guards), Fig 2 (:40 one evidence pool), Fig 13 (:115/:118 arrangements unbounded) concur with **LOW mutual overlap** on four independent points: the charge is a **level/reading-transform whose cost is OPEN** (12, 14); the bound **moves only on a differing closure** (6); the negative is **not an absence proof** and the `√` is a **filter, not the verdict** (8, 9); the world sources are **one pool** (2). **TRIANGULATED.** The single-pool warning (Fig 2 :40) applies to the WORLD sources and to the charge-vs-band comparison, not to these figures.

**Gap named.** No figure fixes the numeric charge exponent `β` or the `√`; the figures name the reading-transform's **cost OPEN** (Fig 14 :147) and are **SILENT** on the number. That silence is information: the world supplies the number (matrix concentration / chaining), the figures fix the SHAPE (level / cost-open / closure-differs / no-absence / filter-not-verdict / two-currency / one-pool). No figure is strained.

**Strain test (one flag).** Fig 12 :94 "The arrangement is the substance" sits in tension with the claim that the charge is a property of the **gate's variance**, not of the arrangement. Resolution: at the count-move/partition level the charge is fixed by the operand (the residual matrix's variance), and dial_57 is right that no leaf arrangement moves it; but Fig 12 :103-104 says the **level** decides what is irreducible, so a genuinely different **contraction** is a **new level** where a different quantity is irreducible. The strain resolves in favour of Q3-genuine: the arrangement can matter, but only at a new level. Second flag: Fig 12 :125-126 (two currencies, not summed) forbids pricing the contraction by adding its bits cost to its actions cost; recorded so the SHAPE block keeps the two prices apart. Flagged, not strained.

---

## WORLD (secondary — each source read; corroboration only)

For each: what it PREDICTS here (does a sub-sqrt contraction exist?), then corroborates | conflicts. **Fig 2 :40 governs the tally**: sources 1–5 and 8–10 and 16 below share **one evidence pool** (the variance/CLT square root of an independent sum); sources 6–7 (chaining) are the same root read as a process; sources 11–14 are the wire-lower-bound lineage; source 15 (number theory) is the one **low-overlap** analogue. Recorded separately for provenance.

**1. J. A. Tropp, "User-Friendly Tail Bounds for Sums of Random Matrices", Found. Comput. Math. 12(4) (2012) 389–434 (arXiv:1004.4389, 2011).** Read via Springer and the author PDF. Verbatim (Theorem 1.4 / 6.1): *"Consider a finite sequence {X_k} of independent, random, self-adjoint matrices ... P{λmax(Σ X_k) ≥ t} ≤ d · exp(−t²/2 / (σ² + Rt/3)) where σ² := ‖Σ E(X_k²)‖"*; and the expectation bound *"E λmax(Σ ε_k A_k) ≤ σ·√(2 log d)"* with *"σ² = ‖Σ A_k²‖"*. And: *"the normal concentration depends on a matrix generalization of the variance."*
*Predicts:* the operator-norm fluctuation of an independent matrix sum is on the scale of the **root** `√v(Z)` of the matrix variance statistic; the `√` is the variance term. **Corroborates:** the charge `√B` is the **variance/CLT square root**, a known quantity, not a project artefact. Predicts **no sub-sqrt contraction** in general.

**2. J. A. Tropp, "The Expected Norm of a Sum of Independent Random Matrices: An Elementary Approach", arXiv:1506.04711 (2016), adapted from Chen–Gittens–Tropp (CGT12).** Read via arXiv HTML. Verbatim (Theorem I): *"√(c·v(Z)) + c·L ≤ (E‖Z‖²)^{1/2} ≤ √(C(d)·v(Z)) + C(d)·L"*, with *"c := 1/4"*; and, decisively: *"Observe that the lower and upper estimates in (1.5) differ only by the factor C(d). ... Under the assumptions of the theorem, **it is not possible to make substantial improvements to either the lower bound or the upper bound.** Section 7 provides examples that support this claim."*
*Predicts:* the `√v(Z)` is a **MATCHED lower AND upper bound** — the `√` is the **exact scale** of the operator norm, not an artefact of the method. **Corroborates** strongly: a sub-sqrt contraction would contradict a matched lower bound. **DECISIVE against any general sub-sqrt contraction.**

**3. R. van Handel, "Structured Random Matrices", arXiv:1610.05200 (2016) (Rudelson–Vershynin lineage).** Read via arXiv. Verbatim (Lemma 6): *"‖Σ A_k²‖^{1/2} ≲ E‖X‖ ≲ √(log n) ‖Σ A_k²‖^{1/2}. That is, the noncommutative Khintchine bound is sharp up to a logarithmic factor."* And the two extremes: *"Example 1 (Diagonal matrix) ... E‖X‖ = E‖g‖_∞ ≍ √(log n) ... the upper bound in Lemma 6 is sharp. This shows that the logarithmic factor in the noncommutative Khintchine inequality cannot be removed."* / *"Example 2 (Wigner matrix) ... σ = √n ... **it is the lower bound in Lemma 6 that is sharp**"* (`E‖X‖ ≍ √n`).
*Predicts:* the `√σ²` **floor is real** (Wigner: `√n`), while the **log factor** is the removable slack (via independence). **Corroborates:** the `√` is the sharp scale; only the polylog is improvable. Predicts the **log-removal** route (Nag's other §7 lever), **not** a sub-sqrt contraction.

**4. M. Rudelson & R. Vershynin, "Sharp nonasymptotic bounds on the norm of random matrices with independent entries", Ann. Probab. 44(4) (2016); arXiv:1408.6185 (2014).** Read via arXiv. Verbatim: *"the noncommutative Khintchine inequality ... yields E‖X‖ ≲ σ√(log n) ... Unfortunately, this inequality already fails to be sharp in the simplest case of Wigner matrices: here σ = √n, so that the resulting bound E‖X‖ ≲ √(n log n) falls short of the correct scaling E‖X‖ ∼ √n. On the other hand, the logarithmic factor in this bound is necessary."*
*Predicts:* the **`√n` scaling is CORRECT**; the log is the artefact. **Corroborates:** the charge `√` is the right exponent; only constants/logs are on the table.

**5. F. Lust-Piquard & G. Pisier, non-commutative Khintchine inequality (C. R. Acad. Sci. 1986; Pisier, *The Volume of Convex Bodies…*, 2003 §9.8).** Read via the frame-expansions paper (arXiv:math/0405566) and Vershynin's notes. Verbatim (Theorem 3.2): *"R((Z_i)) ≤ (E‖Σ ε_i Z_i‖_{C_p^d}^p)^{1/p} ≤ C√p · R((Z_i)), where R((Z_i)) = max(‖(Σ Z_i* Z_i)^{1/2}‖_{C_p^d}, ‖(Σ Z_i Z_i*)^{1/2}‖_{C_p^d})."*
*Predicts:* the Rademacher sum's Schatten norm is pinned between `R` and `√p·R`; the `√p` is the dimension/Schatten factor, and `R` is the **square root of the variance**. **Corroborates:** the `√` is intrinsic (two-sided); the only slack is the `√p` dimension factor, not the square root.

**6. M. Talagrand, "Majorizing measures: the generic chaining", Ann. Probab. 24(3) (1996) 1049–1103.** Read via the Annals/DOI. Verbatim (Proposition 2.1, Dudley's entropy bound): *"E sup_{t∈T} X_t ≤ K ∫₀^∞ √(log N(T,d,ε)) dε"*; and (Theorem 2.5, the majorizing measure bound) *"E sup_{t∈T} X_t ≤ K γ₂(T,d)"* with *"γ₂(T,d) = inf_μ sup_{t∈T} ∫₀^∞ √(log(1/μ(B(t,ε)))) dε."*
*Predicts:* the fluctuation of a process is controlled by the **`√(log covering number)`** — the chaining `√`. **Corroborates:** the `√` appears as the intrinsic chaining fluctuation; chaining is the tool that **produces** the `√`, not one that beats it.

**7. Sudakov minoration / Dudley (1967).** Read via the Abel-Prize survey (arXiv:2410.07945, 2024). Verbatim (Theorem A, Sudakov minoration): *"E sup_{t∈T} X_t ≥ c ε √(log₂ N(T,d,ε)) for some absolute constant c ∈ (0,∞)"*; and (Theorem B, Dudley): *"E sup_{t∈T} X_t ≤ C ∫₀^∞ √(log₂ N(T,d,ε)) dε."*
*Predicts:* the `√(log N)` is a **LOWER bound** (Sudakov) as well as an upper bound (Dudley). **Corroborates:** chaining **cannot go below `√`**; there is no sub-sqrt chaining.

**8. M. Ledoux, *The Concentration of Measure Phenomenon*, AMS Math. Surveys and Monographs 89 (2001).** Read via the AMS front-matter and the Raginsky–Sason monograph. Verbatim (topic): *"ENTROPY AND CONCENTRATION ... 5.1 Logarithmic Sobolev inequalities"*; the entropy method (Ledoux–Massart) yields Gaussian-type concentration on the scale of the **modified log-Sobolev / the `√`** of the variance proxy.
*Predicts:* the entropy method's fluctuation is a **`√`-type** (Gaussian) concentration; the entropy method **produces** the `√`, it does not beat it. **Corroborates.**

**9. S. Boucheron, G. Lugosi & P. Massart, "Concentration inequalities using the entropy method", Ann. Probab. 31(3) (2003) 1583–1614.** Read via the paper/abstract. Verbatim (abstract): *"We investigate a new methodology, worked out by Ledoux and Massart, to prove concentration-of-measure inequalities."* The method bounds the fluctuation of a function of independent variables by an entropy integral; the resulting scale is `√`-type.
*Predicts:* the entropy-method scale is `√`; the tool is a **filter** (an upper bound), not a verdict. **Corroborates** (and, per Fig 9 :60, is not a floor verdict).

**10. M. Ledoux & M. Talagrand, *Probability in Banach Spaces* (Springer, 1991), Theorem 4.12 — the contraction principle.** Read via the Yudong Chen CS839 notes (Theorem 7) and Giessing's empirical-process notes (Theorem 10). Verbatim (Chen notes): *"Theorem 7 (Ledoux–Talagrand Contraction Principle). Let T ⊂ R^n and φ_i : R → R be 1-Lipschitz and centered (φ_i(0) = 0) for i = 1,…,n. Then E sup_{θ∈T} |Σ_i ε_i φ_i(θ_i)| ≤ 2 E sup_{θ∈T} |Σ_i ε_i θ_i|."* (Giessing, convex form: *"E[Φ(½ sup_{t∈T}|Σ φ_i(t_i) ε_i|)] ≤ E[Φ(sup_{t∈T}|Σ t_i ε_i|)]"*, Ledoux–Talagrand 1996, Theorem 4.12.)
*Predicts:* the "contraction" in the Ledoux–Talagrand sense is a **coordinate-wise Lipschitz contraction of the index set**, and it bounds the contracted process by the **Rademacher sum** — i.e. it **reduces to** the `√`-fluctuation, it does **not** go below it. **Corroborates:** the named "contraction principle" is not a sub-sqrt device; it is the very tool that fixes `√` as the Rademacher fluctuation.

**11. R. Impagliazzo, R. Paturi & M. E. Saks, "Size–depth tradeoffs for threshold circuits", SICOMP 26(3) (1997) 693–707 (STOC 1993).** Read via the SICOMP abstract and the author PDF. Verbatim (abstract): *"any threshold circuit of depth d that computes the parity function on n variables must have at least n^{1+cθ^{−d}} edges, where c > 0 and θ ≤ 3 are constants ... The value of θ obtained in this paper is 1 + √2 = 2.414…, as compared to the value (1 + √5)/2 = 1.618… in the upper bound."*; and *"any threshold circuit of depth d that computes the parity of n variables has at least (n/2)^{1/2(d−1)} gates."*
*Predicts:* the parity wire **decay base `1 + √2`** has stood for three decades; the `√` is the **standing obstruction** in the wire-lower-bound lineage. **Corroborates:** the `√` is a known, long-standing barrier in exactly this setting; the charge axis inherits it.

**12. L. Chen, A. Tal & Y. Wang, "Superquadratic Lower Bounds for Depth-2 Linear Threshold Circuits", STOC 2026 (ACM DOI 10.1145/3798129.3800802; ECCC TR26-039).** Read via the ACM abstract and ECCC. Verbatim (abstract): *"there is a function f ∈ E^NP that requires n^{2.5−ε}-size THR∘THR circuits for any ε > 0 ... by designing a new 2^{n−n^{Ω(ε)}}-time algorithm for estimating the acceptance probability of an XOR of two n^{2.5−ε}-size THR∘THR circuits."*
*Predicts:* the next published exponent is on the **SIZE / gate axis (2.5)**, a **different axis** from the wire exponent (3.5). **Corroborates** the "chosen point on a curve" reading and **warns against conflating axes**; silent on the charge `√`.

**13. D. Nag, "Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold Circuits", Zenodo 10.5281/zenodo.22774131 (15 Sept 2026); v2 (Nov 2026) Zenodo records/23925761.** Read from `Temp\opencode\watson_batch\nag72.txt` (full text). Verbatim, **§7 Open target 1 (the residual-charge target)**: *"The log-free wire endpoint. Remove the denominators in row A entirely: a fixed-coefficient n^{7/2} wire cap at constant advantage. In equation (6) the factor r^{11/4} collects two powers of r from the printer precision k² with k = Θ(rL), and three quarters of a power from the square root of the mixed-residual population ... **A printer recovering conditional potentials at amortized precision o(k + L), or a contraction of genuinely mixed residuals cheaper than the square root, would each remove part of the denominator.**"* Verbatim, **§6**: *"The present method still pays a square-root cost for its genuinely mixed residuals."* Verbatim, **§1 schematic**: *"The counting compiler pays roughly √B, and that cost must fit inside the compiler's linear-in-q load allowance. The largest affordable cap is therefore [√(W/q^{3/2}) ≲ q] ⇔ W ≲ q^{7/2}."*
*Predicts:* the charge `√B` is **named as an explicit OPEN TARGET** by the author — a cheaper contraction is **not a known result**; it is the **specific quantitative barrier** inside the present proof, checkable against eq (6). **Corroborates:** the charge axis is a **KNOWN named open target**, not a new named problem; and **no** sub-sqrt contraction is exhibited. (Note: the v2 revision exists; the brief pins v1 22774131.)

**14. L. Chen, X. Lyu & R. R. Williams, "Almost-Everywhere Circuit Lower Bounds from Non-Trivial Derandomization", FOCS 2020 / ECCC TR20-150 (Oct 2020).** Read via the ECCC abstract. Verbatim: *"we show how many infinitely-often circuit lower bounds proved by the algorithmic method can be adapted to establish almost-everywhere lower bounds ... a new 'constructive' proof of an NTIME hierarchy theorem ... a 'refuter algorithm' ... to construct 'bad' inputs for the hard language."*
*Predicts:* the almost-everywhere framework (the brief's "Chen–Williams" lineage) is the **transfer machinery** the wire bounds ride on; it supplies the framework, not a cheaper contraction. **Corroborates** the lineage; silent on the charge.

**15. The number-theoretic square-root barrier (LOW-OVERLAP analogue).** G. Shakan, "Breaking the Square root Barrier via the Burgess Bound" (blog, 9 May 2018); T. Tao, "The least quadratic nonresidue, and the square root barrier" (blog, 18 Aug 2009); D. A. Burgess (1962/1963). Read via the two blog posts. Verbatim (Shakan): *"The key obstacle is the famous square root barrier. In N coin flips, one can change √N of the outcomes without affecting the global statistics, for instance in the central limit theorem. Thus when applying global statistics to problems in short intervals, one naturally arise at a square root barrier for the size of the interval. ... On the other hand, the Burgess bound breaks the square root barrier, so one needs additional ideas."* Verbatim (Tao): *"In many cases one encounters a 'square root barrier', in which global information at scale x ... cannot be used to say anything non-trivial about a fixed (and possibly worst-case) short interval at scales x^{1/2} or below."*
*Predicts:* the square-root barrier is a **NAMED phenomenon** (the same CLT `√N`), and it **CAN be broken** — but only by **exploiting extra structure** (multiplicativity + amplification + Weil), i.e. an **additional input the adversary cannot deny in that setting**. **Corroborates** the reading that a sub-sqrt contraction requires exploitable structure; **does not conflict** (different field). This is the one **independent (low-overlap) witness**: a `√` barrier is breakable, but never for free.

**16. Universal matrix sparsification / entrywise sampling (tight `1/ε²`).** "Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra", ITCS 2024 (LIPIcs); and M. Braverman, A. Krishnan, C. Musco, "Near-Optimal Entrywise Sampling of Numerically Sparse Matrices", COLT 2021 (PMLR v134). Read via the LIPIcs abstract and PMLR page. Verbatim (ITCS 2024): *"any randomized algorithm must read at least Ω(n/ε²) entries to spectrally approximate general A to error εn, thus proving that these existing randomized algorithms are optimal up to logarithmic factors."* Verbatim (Braverman et al.): *"the known schemes sample and rescale a small fraction of entries from A. We propose a scheme that sparsifies ... We also prove that this upper bound ... is tight up to logarithmic factors."*
*Predicts:* the sample complexity of **spectrally approximating a matrix** is `Θ(n/ε²)` — the `1/ε²` is the **variance scaling**, and it is **information-theoretically TIGHT**. **Corroborates** strongly: the `√`-variance charge is a **sharp floor** for matrix approximation, not a method artefact.

**World tally.** 16 threads read (13 opened primaries; 3 read via secondary pages). Grading: **the matrix-concentration pool (sources 1–5, 16) is decisive** and **corroborates the figures** — the charge `√B` is the **variance/CLT square root** of an independent sum, with a **matched lower bound** (Tropp Theorem I: *"it is not possible to make substantial improvements"*; Van Handel Lemma 6; Wigner `√n`; `Ω(n/ε²)` sparsification). **Source 6–7 (chaining)** shows the `√(log N)` is a **lower bound too** (Sudakov), so chaining cannot go below `√`. **Source 10 (Ledoux–Talagrand contraction)** is the named "contraction principle," and it **reduces to** the `√`-Rademacher fluctuation, not below it. **Source 11 (IPS)** shows the `√` is a 30-year-standing KNOWN obstruction in exactly this wire setting; **source 13 (Nag §7 item 1)** shows the cheaper contraction is a **named OPEN TARGET**, not a known result. **Source 15 (number theory)** is the one **independent (low-overlap) witness**: a `√` barrier is breakable, but only with extra exploitable structure. **No source exhibits a sub-sqrt contraction of genuinely mixed residuals.** **Fig 2 :40 caveat:** sources 1–5, 8–10, 16 are **one evidence pool** (variance/CLT); 6–7 are the same root as a process; their agreement is **one witness**, not many. The world does **not** supply a sub-sqrt contraction.

---

## VERDICT (from the figures)

The figures decide; the world corroborates.

**The residual-charge axis is KNOWN in mechanism (the variance/CLT square root of a sum of independent terms — matrix Bernstein / non-commutative Khintchine / generic chaining), and the specific "contraction cheaper than the square root" is a NAMED OPEN TARGET (Nag §7 item 1), not a new named problem. NO known general sub-sqrt contraction of genuinely mixed residuals exists: the `√` is sharp in both directions (Tropp's matched bounds; Sudakov minoration; the tight `Ω(n/ε²)` sparsification bound; the Ledoux–Talagrand contraction principle reduces TO the `√`). Structural exceptions exist (Burgess-type amplification; sparse/low-rank support), but they require exploitable structure the adversary can deny. The charge axis is the RIGHT next thing to TEST (dial_58), with the honest prior that it does NOT escape — because the charge `√` and the band `√` are ONE evidence pool (Fig 2 :40). If the `√` is unavoidable on BOTH axes, `E = 7/2` is a hard cap of the depth-2 wire paradigm, and the residual is the UNBOUNDED `α → ∞` arrangement problem, fenced by natural proofs at depth 3.**

1. **The charge is an ACTION cost, held apart from the bits cost** (Fig 12 :125-126, :130). The compiler's contraction is the cost of *finding out whether* the residual holds; the partition description is the bits cost. The two currencies are **not summed**. So the charge axis is a **second, independent reading** of the ledger — genuinely a different lever from the partition axis (which dial_57 closed), and not a rename of it.
2. **The charge is a level property, and a contraction is a new level** (Fig 12 :103-104; :5/:94). The `√B` is fixed at the star/count-move level; whether a **contraction** can lower it is exactly what a new level can change. The figures say the arrangement can matter — but only at a new level.
3. **The contraction is a reading-transform whose cost is OPEN and whose composition is unbounded** (Fig 14 :147; R14-2). It changes the **bond** (the contraction map), not the **operands** (the gates). The figures name the cost **OPEN**; the world supplies the ledger. So Q3-genuine is supported by the figures.
4. **The bound moves only on contact with a differing closure** (Fig 6 :23). A cheaper contraction found **inside** the star closure (a retention-parameter change) is a **re-mint** (Fig 6 :21; rename risk) — Nag §6 says the same (*"does not follow merely by changing a retention parameter"*). From inside, "no sub-sqrt contraction" looks like genuine absence (Fig 6 :27). The contraction must be an **import** from the concentration/chaining closure (Fig 6 :32, an improved instrument).
5. **The negative is not an absence proof, and the `√` is a filter, not the verdict** (Fig 8 :39; Fig 9 :60). No source proves a sub-sqrt contraction impossible for **every** class; the matrix-Bernstein / chaining `√` is an upper bound (a filter). So the charge axis stays the right thing to **test** (dial_58).
6. **But the pool predicts it does not escape** (Fig 2 :40). The charge `√` (matrix concentration) and the band `√` (anti-concentration) are **ONE evidence pool** — the variance/CLT square root of an independent sum. The relocation from the partition axis to the charge axis does **not** leave the pool. So the most likely outcome of dial_58 is that the charge also caps at `√` (`β = 1/2`), making the charge axis **terminal** as well, and leaving the **unbounded** `α → ∞` arrangement problem as the residual.

**Cost if wrong:** loops spent re-reading the star frame as if a cheaper contraction were free (a Fig 6 :21 re-mint / Fig 1 :22 rename), or as if the `√` were a wall (Fig 9 :60, a filter read as a verdict). **Undoable:** yes — record-only, no kernel claim, no Lean, no slot. **Reversed by:** (i) an explicit **contraction of genuinely mixed residuals** with cost `B^β`, `β < 1/2`, for a named class, which would make the charge axis a reachable stratum and raise `E` above `7/2`; or (ii) a proof that the compiler's `√`-cost is **unavoidable for every contraction class** (making `7/2` a hard cap of the depth-2 wire paradigm and moving the residual wholly to the unbounded `α → ∞`); or (iii) a named theorem in the literature giving a sub-sqrt contraction (which I did not find).

---

## DISTANCE (iterative question: the beyond-3.5 / cycle-12 track)

- **N_before -> N_after.** Before: one named open term ("is the residual-charge axis known; does a sub-sqrt contraction exist; is the charge axis the right stratum"). After: **one term closed and one spawned**: the "known or new" question is **closed** (KNOWN mechanism / NAMED open target; the `√` is a sharp variance square root; no known sub-sqrt contraction); the spawned term is "does ANY concrete contraction of genuinely mixed residuals achieve `B^β`, `β < 1/2`, for a named class" (dial_58's concrete target), with the honest prior that the pool predicts NO. Net shift: **zero-to-positive** (a decision made, a target minted with a prior).
- **Depth.** Zoom = the **depth-two wire-exponent residual-charge route** (not the depth-3 TC0 wall). The depth-3 TC0 wall (C8) is **unmoved**.
- **error_named.** Specific: the **variance/CLT square root** (matrix Bernstein `√v(Z)`; non-commutative Khintchine `R`; chaining `√(log N)`), with the matched lower bounds (Tropp Theorem I; Sudakov minoration; `Ω(n/ε²)` sparsification). Not a vague obstruction.
- **ETA / triangulation.** Term count (one closed, one spawned), closure rate (one loop), and error specificity agree -> the estimate is real. **Cross-pool caution:** the charge `√` (this room), the band `√` (dial_57/WATSON-6), and the concentration literature are **one evidence pool** (Fig 2 :40); the triangulation is on the **figures** (12, 14, 6, 8, 9, 5, 2, 13), not on the world.

---

## SHAPE OF THE SOUGHT OBJECT (slots / bonds / falsifiers / prices)

Written as an ordinary term (Fig 5 :65-66), the sought shape. This is the **dial_58 target**; the prior is that it does not exist.

```
OBJECT (the cheaper-than-square-root contraction).  A contraction of the genuinely
mixed residual population B (the residual matrix M = sum_i w_i R_i, R_i rank-one,
one-sided parts absorbed) whose cost to the counting compiler is B^beta with
beta < 1/2 (cheaper than the square root beta = 1/2), so the load B^beta ≲ q
raises the wire exponent to E = (1+alpha) + 1/beta > 7/2 through the identical
ledger.

  SLOTS (the parts):
   - the residual matrix M = sum_i w_i R_i over the genuinely mixed terms (the
     one-sided behaviour is absorbed exactly; only left-right coincidences charged);
   - the two live halves (u, v) and the additive one-sided absorption (Delta in {-1,0,1});
   - the contraction map (the estimator of the conditional potential: the trace-moment
     sampler / the sorted half-score printer);
   - the ledger E = (1+alpha) + 1/beta and the counting compiler's load allowance.

  BONDS (the relations that carry the meaning):
   - the CONTRACTION: the map from the residual matrix to the scalar conditional
     potential (a reading-transform; it changes the bond, not the operands);
   - the VARIANCE: the operator-norm scale sqrt(v(Z)) = sqrt(||sum E R_i^2||)
     (this is the bond that must be broken, and it is the one the sqrt forbids);
   - the MDL ledger (the same ledger at every level, Fig 12 :103-104).

  FALSIFIERS (what would break it):
   - a matched lower bound ||Z|| >= c sqrt(v(Z)) for the residual class (Tropp
     Theorem I; the Wigner / diagonal extremes) -- the pool predicts this ALWAYS holds;
   - a residual whose terms are coherent (the norm rises to B, not sqrt(B)) or
     independent (the norm is exactly sqrt(B)) -- neither gives beta < 1/2;
   - any contraction whose cost is bounded below by the Sudakov/entropy sqrt(log N);
   - a contraction that changes only a retention parameter (inside the star closure:
     a re-mint, Fig 6 :21, not the object).

  PRICES (two currencies, NOT summed -- Fig 12 :125-126, :130):
   - BITS (description): the contraction's specification / the sampler seed / precision;
   - ACTIONS (finding out whether it holds): the counting pass (the contraction itself);
   - the exchange: a dimension factor in samples rather than a union bound in error.

  FRAME: NAMED -- matrix concentration / non-commutative Khintchine / generic chaining /
  entropy method / the Ledoux-Talagrand contraction principle / the (number-theoretic)
  square-root barrier.  The frame's OWN results (Tropp's matched bounds; Sudakov
  minoration; the tight Omega(n/eps^2) sparsification bound; the Burgess break requiring
  extra structure) PREDICT that no such contraction exists for a genuinely mixed
  residual.  So this is a NEGATIVE import: the frame is named, the object is not exhibited.
  (The ONE route the world leaves open: an exploitable structure the adversary cannot
  deny -- the analogue of multiplicativity/amplification in the Burgess break.)
```

---

## STOP - the three closing answers

**(i) Is the residual-charge axis a KNOWN named problem or new?**
**KNOWN in mechanism; the specific target is NAMED, not a new named problem.** The charge `√B` is the **variance/CLT square root** of a sum of independent terms: the matrix variance statistic `√v(Z)` (Tropp's matrix Bernstein; the non-commutative Khintchine norm `R` of Lust-Piquard–Pisier; the chaining/entropy `√(log N)` of Dudley–Talagrand–Ledoux). In the threshold-circuit wire-lower-bound literature it is the **"central-limit square-root" gate survival** (IPS 1997, base `1+√2`, stalled 30 years). The exact target — *"a contraction of genuinely mixed residuals cheaper than the square root"* — is **NAMED by the author** as Nag §7 **Open target 1** (*"the specific quantitative barrier inside the present proof"*). In the broader literature "the square root barrier" is a **named theme** (number theory; sub-sqrt sample complexity). So: **KNOWN mechanism, NAMED open target, NAMED broader theme — not a new named problem.** Per Fig 6 :21, presenting it as new would be a **rename**; the honest status is "known variance `√`, read on the residual-charge axis."

**(ii) Does a sub-sqrt contraction exist, and its exact shape + frame, or "import unavailable here"?**
**No known general sub-sqrt contraction of genuinely mixed residuals: "import unavailable here" for the OBJECT; the FRAME is NAMED (not unavailable).** The `√` is **sharp in both directions**: Tropp's matched bound (*"it is not possible to make substantial improvements to either the lower bound or the upper bound"*; lower constant `c = 1/4`), Van Handel's Lemma 6 (Wigner `√n` is the sharp lower bound), Sudakov minoration (the `√(log N)` is a lower bound), and the tight `Ω(n/ε²)` spectral-approximation bound. The **named "contraction principle"** (Ledoux–Talagrand) **reduces TO** the `√`-Rademacher fluctuation — it does not go below it. **Structural exceptions exist** — a residual that is low-rank, sparse-support, or that carries an exploitable multiplicative/amplification structure (the Burgess analogue) — but these require structure the adversary's support knob can deny. The sought shape (slots/bonds/falsifiers/prices) is written above; the frame is **matrix concentration / non-commutative Khintchine / generic chaining / entropy method / the Ledoux-Talagrand contraction principle / the square-root barrier**, and the frame's own results **predict non-existence**. Per Fig 8 :39 and Fig 9 :60, this is **not an absence proof** and the `√` is a **filter, not the verdict**: the charge stays the right thing to **test** (dial_58), with the honest prior that it does not escape.

**(iii) A genuine NEXT STRATUM to TEST, or the UNBOUNDED open problem (does `α → ∞` live here, or is it fenced by natural proofs at depth 3)?**
**A genuine next stratum to TEST (dial_58), with the pool predicting it is terminal for the charge axis; the UNBOUNDED `α → ∞` problem lives BEYOND it, and is fenced by natural proofs at depth 3.** By the figures, the cheaper contraction is a **new level** (Fig 12 :103-104), a **reading-transform whose cost is OPEN** (Fig 14 :147, R14-2), an **import from a differing closure** (Fig 6 :23), and the count-move negative is a **closure-internal reading, not an absence proof** (Fig 6 :27; Fig 8 :39). So it is the **right next stratum** (dial_58). BUT the world's one evidence pool (Fig 2 :40: the variance/CLT `√`) **predicts the `√` is a floor for any contraction the adversary can force to be incoherent**, so the charge most likely caps at `β = 1/2`. If so, **BOTH** axes (partition and charge) are terminal, `E = 7/2` is a **hard cap of the depth-2 wire paradigm**, and the **unbounded open problem** is the `α → ∞` (equivalently `β → 0`) arrangement problem — which **is** the depth-3 TC0 CAPP at arbitrary poly size, fenced by the **natural-proofs barrier at threshold depth 3** (Werby 2026; Naor–Reingold in TC⁰) — a **different target**. **So: genuine next stratum (testable, dial_58), with the honest expectation that it closes the charge axis and leaves the unbounded `α → ∞` as the residual; the `α → ∞` limit does NOT live on the charge axis as a reachable stratum — it lives past it, behind the depth-3 natural-proofs fence.**

**No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + websearch/webfetch only, per brief; no slot use; no Lean; `lean/*.lean` untouched — sister session's uncommitted `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` / `buildlog.txt` present throughout, untouched).
- **Scratch (python-only, uncommitted, NOT cited as evidence):** NONE produced by this room — the question is a frame/literature question, answered from the figures and read sources. The `Temp\opencode\watson_charge\` directory named in the brief was not needed (no number is produced by this room as evidence). The quoted constants are Nag's and the cited authors'.
- **Nag text:** `Temp\opencode\watson_batch\nag72.txt` (Nag 22774131 full text, extracted by the WATSON-4 room; read this room, not regenerated): §1 schematic (`√B`, `W ≲ q^{7/2}`, lines ~114-128); §6 (`square-root cost for its genuinely mixed residuals`, lines ~803-806); §7 item 1 (`a contraction of genuinely mixed residuals cheaper than the square root`, lines ~830-836); eq (6) (`11/4 = 2 + 3/4`, lines ~726-729).
- **HEAD:** start/finish `629fa68e` (dial_57 `55b3d1e1` + cycle-11 addendum `629fa68e` landed mid-brief). This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 12 :5,:94,:103-104,:125-126,:130; Fig 14 :147,:154-155 (R14-2); Fig 6 :21,:23,:27,:32; Fig 8 :39,:45-46,:53; Fig 9 :19,:22,:60; Fig 5 :33,:42-43; Fig 2 :40; Fig 13 :115,:118.

World (SECONDARY; each read, quoted above):
1. J. A. Tropp, "User-Friendly Tail Bounds for Sums of Random Matrices", Found. Comput. Math. 12(4) (2012) 389-434; arXiv:1004.4389 (2011) — https://link.springer.com/article/10.1007/s10208-011-9099-z (matrix Bernstein, Thm 1.4/6.1).
2. J. A. Tropp, "The Expected Norm of a Sum of Independent Random Matrices: An Elementary Approach", arXiv:1506.04711 (2016) — https://arxiv.org/abs/1506.04711 (Theorem I, the matched bound; c = 1/4).
3. R. van Handel, "Structured Random Matrices", arXiv:1610.05200 (2016) — https://arxiv.org/pdf/1610.05200 (Lemma 6, sharpness; the diagonal / Wigner extremes).
4. M. Rudelson & R. Vershynin, "Sharp nonasymptotic bounds on the norm of random matrices with independent entries", Ann. Probab. 44(4) (2016); arXiv:1408.6185 (2014) — https://www.arxiv.org/pdf/1408.6185v2.
5. F. Lust-Piquard & G. Pisier, non-commutative Khintchine inequality (1986; Pisier 2003, §9.8) — read via https://arxiv.org/pdf/math/0405566 (Theorem 3.2) and https://www.arxiv.org/pdf/1011.3027v5 (Theorem 26).
6. M. Talagrand, "Majorizing measures: the generic chaining", Ann. Probab. 24(3) (1996) 1049-1103 — https://doi.org/10.1214/aop/1065725175 (Prop 2.1 Dudley; Thm 2.5 majorizing measure / γ₂).
7. Sudakov minoration / Dudley (1967) — read via the Abel-Prize survey, arXiv:2410.07945 (2024) — https://arxiv.org/html/2410.07945 (Theorem A lower bound; Theorem B Dudley upper).
8. M. Ledoux, *The Concentration of Measure Phenomenon*, AMS Math. Surveys and Monographs 89 (2001) — https://www.gbv.de/dms/goettingen/341826014.pdf (entropy method).
9. S. Boucheron, G. Lugosi & P. Massart, "Concentration inequalities using the entropy method", Ann. Probab. 31(3) (2003) 1583-1614 — https://scispace.com/pdf/concentration-inequalities-using-the-entropy-method-2ym0gl58ve.pdf.
10. M. Ledoux & M. Talagrand, *Probability in Banach Spaces* (Springer, 1991), Theorem 4.12 — read via https://pages.cs.wisc.edu/~yudongchen/cs839_sp22/14_chaining.pdf (Theorem 7) and https://agiessing.github.io/assets/pdf/empirical-proc-all-lectures.pdf (Theorem 10).
11. R. Impagliazzo, R. Paturi & M. E. Saks, "Size-depth tradeoffs for threshold circuits", SICOMP 26(3) (1997) 693-707 — https://epubs.siam.org/doi/10.1137/S0097539792282965 (θ = 1+√2).
12. L. Chen, A. Tal & Y. Wang, "Superquadratic Lower Bounds for Depth-2 Linear Threshold Circuits", STOC 2026 (ACM DOI 10.1145/3798129.3800802); ECCC TR26-039 — https://eccc.weizmann.ac.il/report/2026/039/.
13. D. Nag, "Wire-Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold Circuits", Zenodo 10.5281/zenodo.22774131 (15 Sept 2026); v2 (Nov 2026) Zenodo records/23925761 — read via `Temp\opencode\watson_batch\nag72.txt` (§7 item 1, §6, §1, eq (6)).
14. L. Chen, X. Lyu & R. R. Williams, "Almost-Everywhere Circuit Lower Bounds from Non-Trivial Derandomization", FOCS 2020 / ECCC TR20-150 — https://eccc.weizmann.ac.il/report/2020/150/.
15. G. Shakan, "Breaking the Square root Barrier via the Burgess Bound" (blog, 9 May 2018) — https://blog.georgeshakan.com/breaking-the-square-root-barrier-via-the-burgess-bound; T. Tao, "The least quadratic nonresidue, and the square root barrier" (blog, 18 Aug 2009) — https://terrytao.wordpress.com/2009/08/18/the-least-quadratic-nonresidue-and-the-square-root-barrier; D. A. Burgess (1962/1963).
16. "Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra", ITCS 2024 (LIPIcs) — https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.13; M. Braverman, A. Krishnan & C. Musco, "Near-Optimal Entrywise Sampling of Numerically Sparse Matrices", COLT 2021 (PMLR v134) — https://proceedings.mlr.press/v134/braverman21b.html (the Ω(n/ε²) tight bound).

In-repo banked rows read: `papers/watson_tier3_boundaryband.md` (WATSON-6); `papers/loop_settlement_dial_57.md`; `papers/loop_settlement_dial_56.md`; `papers/loop_settlement_dial_55.md`; `papers/watson_tier3_beyond35.md` (WATSON-5); `papers/tier3_loop_cycle11.md`; `papers/tier3_loop_cycle10.md`.
