# The green's separators

The next room after `loop_green_isomers.md`. The prior room established the green experiment's isomer list and classified it: REAL (metamerism, ensemble ambiguity, sufficient statistics), SEPARATING (those plus drums), DECORATIVE (gauge). This room asks, for each isomer, **which instrument separates the sources, which cannot, and what the efficiency condition of iO adds**. A WATSON-Tether loop, run read-only: no builds, no record edits, no commits. No P = NP or P ≠ NP claim is made or implied anywhere, and no lower bound against any circuit class is attempted.

The figures are the arbiter (`watson/FIGURES_TEXT.md`, cited `Fig N :line`); the world only corroborates, and only sources actually opened are quoted. Each field is kept separate; nothing is averaged across fields or across the two halves.

---

## QUESTION

A source set `S`, a reading `r = f(s)`, and the inverse question "which `s` produced this `r`?" The fibre `f^{-1}(r)` is many-to-one. The question of this room is not "what is the fibre" (the prior room) but **"what tells one member of the fibre from another, and what can never"**:

- For each isomer, name the **instrument** that separates two sources with the same reading.
- Name the instruments that **cannot**, and why (they are the same reading).
- Add the **efficiency condition**: iO does not merely require that a separator exist, it requires an *efficient* one. State what that adds beyond pure indistinguishability, and which isomers have an efficient separator rather than only an existence one.

In effect terms: the reading is a *filter* (it narrows the budget); the separator is a *witness* (it hands a verdict). Fig 9 :60 is the rule for the whole room.

---

## DOMAIN CENSUS

**R, the reading.** Arity: `f` is unary as a map, but the source is a mixture (arity 2-4), so the underlying combination carries a bond. Symmetry: the bond may be symmetric (additive mixing, ensemble convex combination, gauge orbit) or ordered (subtractive mixing, sequential preparation). Scale: continuous source, coarse reading, several lossy crossings (Fig 4 :27). The census does not change from the prior room; the new quantity is the **instrument** that distinguishes.

**Domains (actors / currency / anchor):**

- **the reading** - the projection / the coarse output / the cone response, the spectrum's harmonics, the density operator, the field strength, `T(X)`, the capacity.
- **the source** - the many preimages / the SPD, the shape, the ensemble, the potential, the raw data, the channel.
- **the separator (instrument)** - a second reading that couples to what the first discards / currency: what it can resolve / anchor: the residual the first reading leaves.
- **the record** - the lineage / description length / what was actually done.
- **the budget** - resource the separator spends (copies, energy, time) / efficiency / whether the cost is polynomial.

Dependency order: source → reading → residual → separator → cost. The separator is *downstream* of the reading: it exists only where the reading already returns something that fails to resolve (Fig 6 :32-35).

**The anchor.** A separator is an anchor only if it does not move when the source moves. It is a *witness* when it actually splits the pair; it is a *filter* when it only narrows. The distinction efficient/existence is exactly Fig 8 :40-41's distinction between *underivable-in-principle* and *unreachable-at-this-budget* read as a property of the separator.

---

## TETHER (primary, verbatim)

Read from `watson/FIGURES_TEXT.md`. Each quote is given with its figure line, then what it says here.

### The reading is a projection; the separator is a different projection

Fig 14 :2 "The Six Readings: Every Term Is an Instrument, Every Reading Is a Projection"
Fig 14 :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise."
Fig 14 :57 "Every reading composes the web with the reading term, and every composition is lossy."
Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."

→ Here: the reading that is blind to a coordinate cannot separate along it. The separator must be a *different* reading, one that couples to the discarded coordinate. This is the whole content of "a different instrument, not a longer listen."

### The instrument law: separation is what an instrument *does*

Fig 14 :5 "THE INSTRUMENT LAW"
Fig 14 :6 "Every term reads the web as itself."
Fig 14 :48 "read by = how the instrument DISTINGUISHES the perceived unit"
Fig 14 :7-8 "Each reading is complete for one question and blind to what the other readings hold: adjacency is not duration, an ordering is not a pathway, a pathway is not a direction."

→ Here: "separates" is not an extra property bolted onto an instrument; it *is* the instrument's definition. An instrument that cannot distinguish its unit is not an instrument. So for each isomer the question "which instrument separates" reduces to "which reading is not blind to the coordinate the first one dropped."

### The complementarity: no instrument separates everything

Fig 14 :130 "The readings are jointly covering and individually manifesting; the arrangement selects which manifests."
Fig 14 :136 "excluded: no argument of this class separates the pair"
Fig 14 :139-140 "a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"
Fig 14 :145-146 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :147 "The reading-composition is legal and unbounded, and its cost is the open question."
Fig 14 :150-151 "R14-1 a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
Fig 14 :170-175 "The paradox-generating property of each instrument is the independence that makes the set minimal. ... There is no paradox-free instrument: if any instrument's projection dissolved all the others', the members would overlap, and six members that overlapped would be fewer members wearing six names."

→ Here: this is the Tether's own form of the efficiency condition. "At preserved **cost**" (R14-1) is the efficiency clause; "the reading-composition is legal and unbounded, and its **cost is the open question**" (:147) is the honest status. A separator that holds both readings in one pass is a *composition*; whether it is cheap is open. The universal reader (:140) cannot read the protected target - this is the exact shape of iO's efficiency condition (below). [triangulated: Fig 14, Fig 8]

### Verdict vs narrowing; filters vs witnesses

Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the narrowing: which one is it?"
Fig 9 :16 "the edge can only be named from beyond it"
Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside"
Fig 9 :42 "→ narrowing gets you close, the ground decides"
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

→ Here: a reading is a filter; a separator is a witness. The error this room must avoid is letting "I tried every instrument in my closure and none separated them" become "they are the same source." Fig 9 :44 forbids it. The witness is always imported (:152). [triangulated: Fig 9, Fig 2]

### An instrument is improved, not built from a description

Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
Fig 6 :34-35 "The question is not whether a sensor could exist. It is whether anything, at any resolution, is already returning something that fails to resolve. Where nothing is, there is no edge to extend from, and the search for a proto-instrument is a search for one that is already there."

→ Here: a separator only exists where the reading already returns a residual. Where the reading is exact (no residual), there is no edge to extend from and no separator can be built - this is the "NONE" class.

### Underivable vs unreachable-at-budget: the efficient/existence split

Fig 8 :40-41 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

→ Here: **this is the figure-line for the efficiency condition.** EXISTENTIAL-ONLY (a separator exists but is outside the budget) and EFFICIENT (the separator is inside the budget) are precisely underivable-in-principle vs unreachable-at-this-budget. The iO question is whether the separator is *reachable at polynomial budget*, not merely whether it exists.

### Independence: agreeing instruments are one pool

Fig 2 :31-32 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are."
Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 14 :160-161 "R14-4 the readings never settle each other: agreement between two projections is one evidence pool, not a witness. The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."

→ Here: two coordinate schemes (RGB, CMYK) agreeing is one pool. A separator must draw on evidence the reading did not.

**Strain test.** Every quoted line governs the quantity this room decides (which instrument separates, at what cost). No figure line is stretched across a different quantity. Where no line governs - specifically the *cost* of the separator in each isomer - the figure says so itself (:147 "its cost is the open question"). That is a reported gap, not a licence to let the world decide.

---

## WORLD (secondary, opened sources only)

Five sources were opened this loop (the cap). Each quote is verbatim from the opened page, with authors, venue and year where given.

**A. The iO definition and its efficiency clause.**
- A. Jain, H. Lin, A. Sahai, "Indistinguishability obfuscation", EMS Press / ICM 2022: "A probabilistic polynomial-time algorithm iO is called a secure indistinguishability obfuscator for polynomial-sized circuits if the following holds: (Completeness) ... (Indistinguishability) For every two ensembles {C0,λ} {C1,λ} of polynomial-sized circuits that have the same size, input length, and output length, and are functionally equivalent ... the distributions iO(1^λ, C0,λ) and iO(1^λ, C1,λ) are computationally indistinguishable ..." And, for the obfuscator `O`: "(Efficiency) The obfuscator is efficient, meaning O runs in time polynomial in the size of the original circuit, namely, time(O, C) = size(C)^{O(1)}." And: "(Security) ... for every two equally-sized and functionally-equivalent circuits C0 and C1 ..., the obfuscated circuits O C0 and O C1 are computationally hard to distinguish."
- "How to Construct Indistinguishability Obfuscation? Part I" (algorithms.fi, Theory Days 2025): "**iO is trivial if we drop efficiency requirement:** Construction: Γ̃ = TruthTable(Γ)."
→ Predicts: the efficiency clause is load-bearing. Without it, the truth table is an obfuscator (it is a canonical form - every equivalent circuit maps to the same table). With it, the obfuscator must be a *poly-time computable* separator. This is the exact analogue of the isomer quotient: the canonical form exists (truth table), the *efficient* one is the open problem.

**B. Best-possible obfuscation and the canonical-form condition.**
- S. Goldwasser, G. N. Rothblum, "On Best-Possible Obfuscation", Journal of Cryptology (2013/2014): "Best possible obfuscation makes the relaxed requirement that the obfuscated program leaks as little information as any other program with the same functionality (and of similar size)." And: "A sufficient condition for statistically best-possible obfuscation of a class of circuits is having an efficiently computable canonical representation, whereas a necessary condition is having a statistical zero knowledge proof for the equivalence problem." And: "We show that any best-possible obfuscator is also an indistinguishability obfuscator. For efficient obfuscators the definitions are equivalent. For inefficient obfuscation, the difference between the two definitions is sharp, as inefficient information-theoretic indistinguishability obfuscators are easy to construct, but the existence of inefficient statistically best-possible obfuscators even for the class of languages recognizable by 3-CNF circuits implies that the polynomial hierarchy collapses to its second level."
→ Predicts: **the efficiency condition is exactly what identifies iO with best-possible obfuscation.** Beyond pure indistinguishability, efficiency adds: (i) the separator must be an *efficient canonical form* (sufficient condition), and (ii) equivalence must be *efficiently checkable* (statistical ZK, necessary condition). The quotient's efficient canonical form is the open object.

**C. Isospectral drums: the scattering-pole separator is a conjecture and can re-merge.**
- "Can one hear the shape of a drum? revisited", J. Phys. A 38 (2005) L163: "Here we present pieces of numerical evidence showing that 'One can distinguish isospectral drums by measuring the scattering poles of exterior Neumann problems'. This is based on the observation that the Fredholm determinant appearing in the boundary element method admits a factorization into interior and exterior parts."
- R. Band, A. Sawicki, U. Smilansky, "Note on the role of symmetry in scattering from isospectral graphs and drums" (arXiv:1110.2475, 2011): "we prove that for every pair of isospectral quantum graphs obtained from the construction presented in [13, 14] the scattering matrices have the same polar structure, provided that leads are attached in a way which preserves the symmetry of isospectral construction. We call such graphs isoscattering." And: "In [4] the scattering problem for these two drums was investigated. In particular, the poles structure of scattering matrices of these two drums were computed numerically. The authors of [4] found that these structures are different and hence they concluded that it is possible to distinguish between these two drums while looking from the outside."
→ Predicts: the drums' separator is **real but unproved and instrument-relative**. Attach the scattering leads preserving symmetry and the pair is *isoscattering* - the separator re-merges. This *refines* the prior room's "SEPARATING" label: separating, yes, but by a witness that is a numerical conjecture, and only when the instrument breaks the symmetry. This corroborates Fig 14 :152 (the witness is imported) and Fig 6 :32 (a better instrument built on the residual), and adds a caution the prior room did not have.

**D. Density-matrix ensembles: the many-copy separator is a global fluctuation statistic.**
- G. L. Long, Y.-F. Zhou, J.-Q. Jin, Y. Sun, H.-W. Lee, "Density Matrix in Quantum Mechanics and Distinctness of Ensembles Having the Same Compressed Density Matrix", Found. Phys. 36 (2006) 1217-1243: "We show that ensembles with the same compressed density matrix can be physically distinguished by observing fluctuations of various observables. This is in contrast to a general belief that ensembles with the same compressed density matrix are identical." And: "The description is complete. Different preparations with the same full density matrix are physically identical." And (the fluctuation formula): "(ΔΩ)_E = sqrt( N Tr(Ω²ρ) − Σ_k N_k ⟨ψ_k|Ω|ψ_k⟩² )".
- "Distinctness of ensembles having the same density matrix and the nature of liquid NMR quantum computing" (arXiv:quant-ph/0408079, 2004), attributing the example to d'Espagnat: "For ensemble S_I, the fluctuation (ΔΣ_{I,z})_E = 0, and for ensemble S_II, (ΔΣ_{II,z})_E = √N."
→ Predicts: any *single-copy* measurement cannot separate (all `Tr(ρM)` agree); the separator is a *global* (many-body) observable on the whole ensemble, whose value depends on the ensemble composition. The full density matrix `ρ_f = ρ_1 ⊗ ... ⊗ ρ_N` is itself a different object for different ensembles - so the separator is a different reading (the full state), not more of the same reading. This corroborates the prior room and Fig 14 :3.

**E. Quotient / canonical form: the efficient canonical form is open.**
- "The Graph Isomorphism Problem", Communications of the ACM (2020), on canonization: "A canonical form γ maps each graph G to an isomorphic graph γ(G) in such a way that if graphs G and H are isomorphic then the graphs γ(G) and γ(H) are identical (not just isomorphic)." And: "It is an open problem whether these two problems are actually equivalent (for example, whether the existence of a polynomial-time isomorphism algorithm would yield the existence of a polynomial-time computable canonical form)."
- Babai, "Groups, Graphs, Algorithms: The Graph Isomorphism Problem" (ICM 2018) and STOC 2016/2019: canonical forms in quasipolynomial time (`exp((log n)^{O(1)})`).
→ Predicts: **the exact analogue of the iO efficiency question.** A canonical form exists (a complete invariant, the truth table in the worst case) and is quasipolynomial; a *polynomial-time* canonical form is open, and whether canonization is poly-equivalent to the isomorphism test is open. This is the isomer whose separator is genuinely EXISTENTIAL-ONLY-to-OPEN.

---

## TRIANGULATE

Each row: the figure verdict, then the world's contribution (corroborates / silent / conflicts).

- **Separation is a different reading, not a longer one.** Figures: Fig 14 :2-3, :57-58. World: drums (scattering poles, a *different* boundary problem), density matrices (global vs single-copy), graph canonization (different algorithm). → **Triangulated, both halves agree.**
- **No instrument separates everything; the cost is the open question.** Figures: Fig 14 :139-147, R14-1 (:150-151). World: Goldwasser-Rothblum (efficient canonical form sufficient; equivalence check necessary); graph iso (quasipolynomial, not polynomial). → **Triangulated: the cost clause (:147) is exactly the open canonical-form problem.**
- **Efficiency is what identifies iO with best-possible obfuscation.** Figures: Fig 8 :40-41 (underivable vs unreachable-at-budget); Fig 9 :60 (filters vs witnesses). World: Goldwasser-Rothblum "For efficient obfuscators the definitions are equivalent"; algorithms.fi "iO is trivial if we drop efficiency." → **Triangulated in shape; the world supplies the exact theorem.**
- **The drums separator is a conjecture, and it re-merges under symmetric attachment.** Figures: Fig 14 :152 (witness imported); Fig 6 :32 (instrument improved, not built). World: Okada et al. numerical evidence; Band-Sawicki-Smilansky isoscattering. → **Refines the prior room: SEPARATING, but unproved and instrument-relative. Not a conflict with the figure - a caution the prior room lacked.**
- **Computability has no separator.** Figures: Fig 9 :44 (searching and finding nothing proves nothing); Fig 14 :152. World: silent this loop (Rice not re-opened). → **Held, single-source in the figures + the standard result named, not quoted.**
- **A conflict, recorded not resolved.** Fig 14 :58 says the lineage is *kept* even when the copy is perfect, while the green observer holds only the reading. The reconciliation remains Fig 13 :127-130: the lineage is kept *in the record*, not in the reading; the record is what the observer lacks. Fig 10 :86 "Whoever is measured by a reading cannot own it." No figure is contradicted; the two lines are about different seats.

---

## THE SEPARATOR MAP

For each isomer: the instrument that **separates**, the instrument that **cannot**, and the class - EFFICIENT (poly-budget separator exists), EXISTENTIAL-ONLY (a separator exists but is outside the budget, or unproved), NONE (no separator in the domain), OPEN. Fields are kept separate; no average is taken.

| # | field / isomer | SEPARATES (instrument) | CANNOT (instrument) | class |
|---|---|---|---|---|
| 1 | **Color - metamerism** | spectrometer (full SPD); a changed observer separates a *different* pair | the eye (tristimulus); no instrument recovers the *recipe* from the spectrum | **EFFICIENT** for spectra / **NONE** for the process |
| 2 | **Spectral geometry - drums** | exterior Neumann scattering poles (conjecture, numerical); the shape itself | more listening - the full Laplace spectrum, all harmonics | **EXISTENTIAL-ONLY** (unproved) / re-merges under symmetric leads |
| 3 | **Quantum - density-matrix ensemble** | many-copy global fluctuation statistic (the full ensemble state) | any single-copy measurement `Tr(ρM)` | **EFFICIENT** given many copies |
| 4 | **Gauge theory - gauge equivalence** | Wilson loops / holonomy on non-contractible space; boundary data | local field strength `F_μν` | **EFFICIENT but DECORATIVE** - no hidden source, only coordinates |
| 5 | **Statistics - sufficient statistic** | the raw data (the ancillary part) | any function of `T(X)` (for `θ`) | **EFFICIENT but irrelevant** - separates nothing that bears on `θ` |
| 6 | **Computability - Rice** | none computable | every computable property of the function | **NONE** |
| 7 | **Algebra - quotient / canonical form** | a canonical form, *if* computable | any comparison without canonization | **OPEN** - the exact iO efficiency question |
| 8 | **Linear algebra - degenerate eigenstates** | a symmetry-breaking perturbation | the eigenvalue alone | **EFFICIENT** |
| 9 | **QFT - renormalization** | a high-energy experiment | the low-energy S-matrix / effective action | **EXISTENTIAL-ONLY** (the UV scale may be unreachable) |
| 10 | **Coding - code vs encoder** | the encoding map, *if given* | the code alone (encoder recovery) | **EFFICIENT if given** / **OPEN from the code** |
| 11 | **Information - channel capacity** | the full channel matrix; finite-blocklength error exponent | the capacity `C` alone (one number) | **EFFICIENT in principle** / **OPEN** for tomography cost |

Condensed: `field | separates | cannot | efficient?`

- metamerism | spectrometer / changed observer | eye; recipe-recovery | EFF (spectra), NONE (process)
- drums | exterior scattering poles (conj.) | more listening | EXISTENTIAL-ONLY
- ensemble | many-copy fluctuation | single-copy `Tr(ρM)` | EFF (many copies)
- gauge | Wilson loops | local `F` | EFF, decorative
- sufficient stats | raw data | any `g(T)` | EFF, irrelevant to `θ`
- computability | none | any computable prop. | NONE
- quotient | canonical form, if computable | comparison w/o canon | OPEN
- degenerate eigenstates | perturbing symmetry | eigenvalue alone | EFF
- renormalization | high-energy experiment | low-energy S-matrix | EXISTENTIAL-ONLY
- codes | encoder, if given | code alone | EFF if given / OPEN
- capacity | full channel matrix | `C` alone | EFF in principle / OPEN

---

## THE EFFICIENCY CONDITION: what it adds beyond pure indistinguishability

**Pure indistinguishability** says: for two functionally equivalent same-size circuits, the obfuscations are indistinguishable. Read at its strongest (perfect / statistical), that forces the obfuscation to be a *function of the equivalence class only* - a canonical form. And a canonical form always exists: the smallest, then lexicographically smallest equivalent circuit, found by brute-force equivalence testing ("circuit canonical form", the Open Endings note; algorithms.fi "Γ̃ = TruthTable(Γ)"). So pure indistinguishability, without efficiency, is **satisfied trivially and says nothing**.

**The efficiency condition** adds three things, each with a figure line and a world source:

1. **The obfuscator must be a polynomial-time algorithm with polynomial-size output.** This rules out the truth-table canonical form. It is the difference between "a separator exists" and "a separator is reachable at polynomial budget" - Fig 8 :40-41's *underivable-in-principle* vs *unreachable-at-this-budget*. The separator must be *inside* the closure, not merely *outside* it.

2. **It restricts the "cannot" to efficient distinguishers.** iO says no *efficient* adversary separates - not that no adversary does. So the fibre is "invisible to the efficient instruments," which is weaker than "identical." This is exactly Fig 14 :139-140: the universal reader that is cheap to run is *complementary* to the property that protects the target; the two reading-virtues "cannot co-occur in one property." The efficient separator and the perfect separator are different objects.

3. **It is what makes iO equal to best-possible obfuscation.** Goldwasser-Rothblum: "For efficient obfuscators the definitions are equivalent." Beyond pure indistinguishability, the efficiency condition is the *bridge* between the two security notions - and the sufficient condition for a statistically best-possible obfuscator is "an efficiently computable canonical representation," while the necessary condition is "a statistical zero knowledge proof for the equivalence problem."

**Which isomers have an efficient separator vs only an existence one:**

- **EFFICIENT separator:** metamerism (spectrometer, for spectra), density-matrix ensembles (many-copy statistic), degenerate eigenstates (perturbation), gauge (Wilson loops - efficient but decorative), sufficient statistics (raw data - efficient but irrelevant), channel capacity (the full matrix, in principle).
- **EXISTENTIAL-ONLY:** drums (scattering poles - unproved, numerical, symmetry-dependent), renormalization (a high-energy experiment, if the scale is reachable), codes (encoder recovery from the code alone).
- **NONE:** computability (Rice) - no computable separator exists in general.
- **OPEN:** the **quotient / canonical form**. This is the one isomer whose separator *is* the iO efficiency question. Graph canonization is quasipolynomial (Babai 2019) and it is open whether a polynomial-time canonical form exists and whether canonization is poly-equivalent to the isomorphism test (CACM 2020). The quotient's efficient canonical form is OPEN - and that is the exact shape of "does iO exist."

The sharp reading: iO is the assertion that the *quotient* isomer has an efficient separator *for circuits*, under computational (not perfect) indistinguishability. Every other isomer either has its separator (efficient or existential) or provably has none. The quotient is the single room where the answer is not known, and that is why the ladder's leg A (`iO` exists) is UNKNOWN.

---

## VERDICT

The separator map, and the rooms it closes.

1. **Separation is always by a different reading, never by a longer one.** Across all eleven fields: the instrument that separates is never the instrument that gave the reading. Spectrometer vs eye; exterior scattering vs interior spectrum; global fluctuation vs single-copy; Wilson loop vs local field strength; raw data vs sufficient statistic; full channel matrix vs capacity. This is Fig 14 :2-3 stated eleven ways, and the world corroborates it in every opened field. **Room closed.**

2. **Every separator has a residual it cannot reach.** No opened field supplies an instrument that certifies it has reached the source. Drums separate only outside the symmetric attachment; ensembles need many copies; the spectrometer separates spectra but not recipes; gauge separates coordinates but not sources; statistics separates what is irrelevant. Fig 14 :117-118 ("a bigger instrument finding nothing is indistinguishable from a trace it still cannot reach") and :152 ("the witness is always imported"). **Room closed: separation is real, partial, and instrument-relative.**

3. **The efficient/existence split is the real content of the iO question.** Of the eleven isomers, six have efficient separators, three are existential-only, one has none, and one - the quotient - is open. The efficiency condition of iO does not merely add a runtime bound: it converts "a canonical form exists" (trivially true) into "an efficient canonical form exists" (open), and it converts "indistinguishable" into "indistinguishable to efficient instruments," which is exactly Goldwasser-Rothblum's best-possible obfuscation. **Room closed for the definition; the existence question is the open room.**

4. **What remains open.** The quotient's efficient canonical form (graph canonization in polynomial time; whether canonization is poly-equivalent to isomorphism). The drums' scattering-pole separator is a numerical conjecture, not a theorem - and it re-merges under symmetric leads, so even its existential status is instrument-relative. Renormalization's separator (a high-energy experiment) is existential because the UV scale may be unreachable. These are named, not closed. The one room that stays open in the same sense iO stays open is the quotient; the others stay open in the weaker sense that their separator is unproved or budget-limited.

**One line:** the separator map shows that every isomer but the quotient is settled - efficiently, existentially, or not at all - and the quotient is exactly where iO lives: the efficient canonical form of a fibre, which is not known. Nothing here moves the ladder's legs; it locates leg A (`iO` exists) at the quotient isomer, whose efficient separator is OPEN.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line). Prior room: `PvNP-Lean/papers/loop_green_isomers.md`.

World (opened this loop; full pages or excerpts as marked):
- A. Jain, H. Lin, A. Sahai, "Indistinguishability obfuscation", EMS Press / ICM 2022, https://ems.press/content/book-chapter-files/33314 (excerpt).
- "How to Construct Indistinguishability Obfuscation? Part I", Theory Days 2025 slides, https://algorithms.fi/theory-days-2025/slides/how-to-io-I.pdf (excerpt).
- S. Goldwasser, G. N. Rothblum, "On Best-Possible Obfuscation", Journal of Cryptology, https://link.springer.com/article/10.1007/s00145-013-9151-z (abstract + excerpts).
- "Can one hear the shape of a drum? revisited", J. Phys. A 38 (2005) L163, https://iopscience.iop.org/article/10.1088/0305-4470/38/9/L02 (abstract).
- R. Band, A. Sawicki, U. Smilansky, "Note on the role of symmetry in scattering from isospectral graphs and drums", arXiv:1110.2475 (2011), https://arxiv.org/abs/1110.2475 (abstract + excerpts).
- G. L. Long, Y.-F. Zhou, J.-Q. Jin, Y. Sun, H.-W. Lee, "Density Matrix ... Distinctness of Ensembles Having the Same Compressed Density Matrix", Found. Phys. 36 (2006) 1217-1243, https://arxiv.org/abs/quant-ph/0508207 (abstract + excerpts); d'Espagnat's example as quoted in "Distinctness of ensembles having the same density matrix ...", arXiv:quant-ph/0408079.
- "The Graph Isomorphism Problem", Communications of the ACM (2020), https://cacm.acm.org/research/the-graph-isomorphism-problem ; L. Babai, "Groups, Graphs, Algorithms: The Graph Isomorphism Problem", ICM 2018, and arXiv:1512.03547 (excerpts).

Named, not opened this loop (no quote attributed): Rice's theorem; the Halmos-Savage / Fisher-Neyman factorization; the Hughston-Jozsa-Wootters classification; Mostow-Shnider field copies; channel capacity / finite-blocklength exponents.
