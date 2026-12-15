# The green experiment and its isomers

The question: **the green thought experiment** - "you are given a projection of color, green: how was it made? blue + yellow, RGB, CMYK, or a scheme we do not know?" - run through a WATSON-Tether loop (recursive narrowing), unbundled, and matched against structures in mathematics and science that share its shape. Read-only run: no builds, no record edits, no commits. No P = NP or P ≠ NP claim is made or implied anywhere. The figures are the arbiter; the world only corroborates.

This loop finds and classifies **analogues**. It transfers a *shape* - a many-to-one reading, a source the observer does not hold, an open source set, an instrument that separates some and never all - and it reports where that transfer is REAL (it predicts something checkable in the green experiment) and where it is DECORATIVE (resemblance only). It does not prove iO, OWF, or anything about P vs NP.

The Tether half is run against `watson/FIGURES_TEXT.md`, citing `Fig N :line` (the line numbers are the ones inside each figure's block). The World half is run against opened sources only, marked where what was read is an abstract or an excerpt rather than a full text. Nothing is averaged across the halves, and nothing is averaged across fields: each field's reading is kept separate.

---

## QUESTION

A patch of green is placed in front of you. You may look, but you are not told what produced it. You are offered four candidate answers: it was made by mixing **blue + yellow**; it was made in **RGB**; it was made in **CMYK**; or it was made by **a scheme we do not know**. Which is it?

Stated as a map: there is a source set `S` (physical preparations, spectra, pigment mixtures, device settings, unknown processes), a reading `r` (the green you see), and a map

```
f : S -> R,      r = f(s).
```

You are given `r`. The question asks for `s` - and not just any `s`, but *the process that produced it* ("how was it made"). The four options are not four values of `s`; they are a mixture of a recipe, two coordinate schemes, and an open-world unknown. That mismatch is the first thing the unbundling has to repair.

In effect terms: it is an inverse problem whose forward map is many-to-one, whose source set is not known to be closed, and whose answer is a *description of a fibre* `f^{-1}(r)` rather than a point of it.

---

## UNBUNDLING

Each minimal claim of the experiment gets a slot. Status is PROVED (established), DEFINITIONAL (true by how the terms are set up), ASSUMED (taken without proof), or OPEN.

| slot | the claim | status | what it commits to |
|---|---|---|---|
| **C1** | The reading is a function of the source: `r = f(s)`. | DEFINITIONAL | There is a physical process and a response; the response is determined by the process. |
| **C2** | The observer holds only the reading, not the source. | DEFINITIONAL (empirical for a human) | What reaches you is the cone response, not the spectrum, not the recipe. |
| **C3** | Several sources map to one reading: `|f^{-1}(r)| >= 2`. | PROVED for color | Metamerism is a fact, not a hypothesis: the map from spectra to tristimulus is linear into 3 dimensions (see WORLD, row 1). |
| **C4** | The source set is not known to be closed or determined. | OPEN (assumed-open) | "A scheme we do not know" is an open-world clause: it asserts that the known schemes may not exhaust the possible ones. It cannot be settled from inside the known schemes. |
| **C5** | A better instrument may separate some pairs, never all. | STRUCTURAL / proved-in-part | Any instrument is itself a reading (Fig 14 :58, :152); refinement separates along what the instrument couples to, and cannot certify that the source has been reached. |
| **C6** | The question asks for the process, not the reading. | DEFINITIONAL | "How was it made" is a question about `s`, not about `r`. A correct description of `r` ("it is green") is not an answer. |
| **C7** | The four named options are not of one type. | DEFINITIONAL, once noticed | "blue + yellow" is a *recipe* (ingredients + a mixing operation); "RGB" and "CMYK" are *coordinate schemes* (bases in which a source is described); "a scheme we do not know" is a hypothesis about the *space of descriptions*. They answer three different questions. |
| **C8** | "Same green" is an equivalence relation on sources. | DEFINITIONAL | The answer is a description of the equivalence class (the fibre), or a decision procedure for membership, not a single element. |
| **C9** | The mixing operation (the bond) is not determined by the ingredients. | PROVED in the chemistry analogue; ASSUMED here | "blue + yellow" is underdetermined until the operation is named: additive or subtractive. The same words give different substances under different bonds (Fig 12 :46, :94-96). |

Three questions are bundled in the one sentence and must be split (Fig 9 :54: "when the split lands on a union rather than a partition, unbundle before you search again"):

- **Qa - the source.** What physical preparation produced this spectrum? (A process question.)
- **Qb - the scheme.** In what coordinate system is a source being described? (A notation question - RGB and CMYK are answers to *this*, not to Qa.)
- **Qc - the bond.** Under what mixing operation are ingredients combined? (An algebra question - additive vs subtractive.)

The green experiment feels hard because Qa, Qb and Qc are unioned into one question. They have different fibres, different instruments and different answers. The single most important unbundling: **RGB and CMYK are not ways of making green; they are ways of writing down what made it.** A given green has RGB coordinates and CMYK coordinates; these are two descriptions of one source, related by a lossy, gamut-limited transform. "Blue + yellow", by contrast, is a claim about the source and the bond.

---

## DOMAIN CENSUS

**R, the reading.** Arity: the map `f` is unary (one source to one reading), but the *source* is a mixture - arity 2 for "blue + yellow", 3 for RGB, 4 for CMYK - so the underlying combination has arity 2, 3 or 4 depending on the scheme, and the bond is the mixing operation. Symmetry: additive mixing is commutative (Grassmann additivity), a *symmetric* bond (Fig 12 :23, "this bond is symmetric, so the four are one term"); subtractive mixing is not symmetric in the same way - order, medium and thickness matter - so the symmetry of the bond is itself part of what is unknown. Scale: the spectrum is a continuous function of wavelength (infinite-dimensional); the tristimulus is 3 numbers; the named color is a coarse region. Three scales, lossy at each crossing (Fig 4 :27: "The transform between scales loses information, and that is the point.").

**Domains** (actors / currency / anchor):

- **the light** - the source / spectral power (photons per wavelength) / the spectrum a spectrometer reads.
- **the medium or surface** - what reflects or transmits / reflectance or transmittance / the pigment arrangement.
- **the bond (mixing operation)** - additive (light) or subtractive (ink) / primary weights / the algebra it obeys.
- **the observer** - three cone types / L, M, S cone excitations / the cone fundamentals, fixed for one observer.
- **the scheme** - RGB, CMYK, RYB / coordinates / its gamut: the closure of what it can express.
- **the instrument** - a spectrometer / a reading in many bands / the measured SPD.
- **the record** - the recipe and its lineage / description length / what was actually done.

Dependency order: source -> spectrum -> tristimulus -> perception; and scheme -> coordinates -> gamut.

**The anchor.** The measured spectrum (or, for a fixed observer, the cone response functions) is the anchor: it does not change its answer because a scheme thinks otherwise (Fig 2 :29-30). The perceived green is *not* an anchor - it moves when the observer moves (observer metamerism). This matters for the verdict: any scheme that grades green against another scheme's green is agreeing with itself, not checking (Fig 2 :40).

---

## TETHER (primary, verbatim)

### The reading is a projection, and the projection is not the source

Fig 14 :2 "The Six Readings: Every Term Is an Instrument, Every Reading Is a Projection"
Fig 14 :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise."
Fig 14 :57 "Every reading composes the web with the reading term, and every composition is lossy."
Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."

**RULING:** Green is a projection of the spectral source, and the projection is lossy. Indiscernibility is not identity: two metamers *are* two sources, however identical the reading. But the observer holds only the projection (C2), so the lineage - how it was made - is exactly what the reading drops. C6 is the whole difficulty: the question asks for the discarded coordinate, and it is discarded by construction. [single-source, Fig 14]

### Every term is an instrument - the schemes are instruments, not sources

Fig 14 :5 "THE INSTRUMENT LAW"
Fig 14 :6 "Every term reads the web as itself."
Fig 14 :48 "read by = how the instrument DISTINGUISHES the perceived unit"
Fig 14 :7-8 "Each reading is complete for one question and blind to what the other readings hold: adjacency is not duration, an ordering is not a pathway, a pathway is not a direction."

**RULING:** RGB, CMYK and RYB are three instruments pointed at one source, each complete for its own question and blind to the others. They are not three sources. "A scheme we do not know" is a fourth instrument - and by Fig 6 :22 a new instrument is a new **atom**, an import, not a composition of the three. The experiment's option list mixes instruments (RGB, CMYK) with a source-recipe (blue + yellow): that is C7. [triangulated: Fig 14, Fig 6]

### The arrangement is the substance - the bond is the missing half

Fig 12 :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
Fig 12 :14-16 "the ingredients are recorded and the arrangement is not / nothing downstream can tell them apart, and nothing signals that anything was lost"
Fig 12 :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A recipe that names only its ingredients has recorded half of itself."
Fig 12 :94 "The arrangement is the substance."
Fig 12 :95-96 "Two entries with an identical ingredient set are not variants of one thing. They are different things whose notation cannot tell them apart, and the difference is carried entirely by the bond."
Fig 12 :97-98 "This is not an analogy. Chemistry hit it first: silver fulminate and silver cyanate have the same composition and different properties, which is what forced structure into the notation. Liebig and Wöhler, 1824 to 1826; named isomerism by Berzelius, 1830."
Fig 12 :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

**RULING:** "blue + yellow" names two operands and leaves the operator blank. Under the additive bond (light), blue and yellow are near-complementary and mix toward white or grey; under the subtractive bond (ink or paint), blue and yellow leave the shared reflected band and mix toward green. Same ingredient set, different bond, different substance - the exact isomerism Fig 12 names, with chemistry as the precedent. C9 is therefore not a technicality: the answer "blue + yellow" *is* underdetermined until the bond is named. [triangulated: Fig 12, Fig 13]

### The verdict is not the filter; the ground decides

Fig 9 :4-5 "First: is there a fact here? Disagreements that do not shrink with effort, where each rule keeps working well on a different subset, are not one hard question but several well-formed ones. Split it rather than search."
Fig 9 :54 "And when the split lands on a union rather than a partition, unbundle before you search again."
Fig 9 :16 "the edge can only be named from beyond it"
Fig 9 :20 "-> \"it is not in here\" cannot be proved from inside"
Fig 9 :42 "-> narrowing gets you close, the ground decides"
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

**RULING:** The green reading is a **filter** (it narrows the budget), not a **witness** (it does not hand the verdict). You cannot establish "it was not RGB/CMYK/RYB" by trying schemes: "it is not in here" cannot be proved from inside (Fig 9 :20), and searching the known schemes and finding nothing proves nothing (Fig 9 :44). The only verdict comes from the ground - the spectrum, or a separate observer-independent measurement. The split into Qa/Qb/Qc is Fig 9 :4-5 done before searching. [triangulated: Fig 9, Fig 2]

### The anchor and independence

Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor."
Fig 2 :31-32 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are."
Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

**RULING:** The perceived green is not an anchor - it moves with the observer. The spectrum is. Two schemes agreeing on a color are not two witnesses if they are calibrated against the same primaries: they share an evidence pool. This is why "RGB says green and CMYK says green" is one reading, not confirmation. [triangulated: Fig 2, Fig 14 :160-161]

Fig 14 :160-161 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. The ground is the only closer, and it is corrected against separately."

### Closure and the open set

Fig 6 :21 "MINT composes inside the closure and can never add an atom."
Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
Fig 8 :39 "So a search that finds nothing is never a proof of absence."

**RULING:** The set {RYB, RGB, CMYK} is a closure: rearranging it yields no fourth scheme. "A scheme we do not know" is precisely an **import** - a new atom that the known schemes cannot compose. C4 is therefore not decidable inside the frame: you can hold it open (Fig 8 :39), but you cannot close it by search. What expands the closure is contact with a scheme whose closure differs (Fig 6 :23) - a different device, a different observer, a different medium. [triangulated: Fig 6, Fig 8]

### The instrument is improved from an instrument already returning something

Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
Fig 14 :117-118 "Contact does NOT resolve: (i) the below-union-horizon questions - a bigger instrument finding nothing is indistinguishable from a trace it still cannot reach; one case closes, the other only stays open (the hard problem is about source)"
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

**RULING:** The eye is already an instrument returning a reading; the spectrometer is a better one built on the residual the eye leaves (it separates what the eye merges). But even a perfect spectrometer returns a *spectrum*, not a *process* - and a bigger instrument finding nothing cannot be told apart from a source it still cannot reach (Fig 14 :117). C5 is this limit: refinement is real and open-ended, and it never certifies that the source is reached. [triangulated: Fig 6, Fig 14]

---

## WORLD (secondary, opened sources only)

The isomers are catalogued one per row. Columns: the field; what plays the **reading**; what plays the **source**; what is **indistinguishable**; whether that is **proved** or assumed; and what **instrument**, if any, separates the sources. Five rows were opened this loop (marked ✓); the rest are named plainly and not opened, with their standard status given and no quote attributed to them.

| field | reading | source | indistinguishable | proved? | separator |
|---|---|---|---|---|---|
| Color science - metamerism ✓ | tristimulus (3 cone responses) | spectral power distribution `s(λ)` | distinct spectra with `C(s1)=C(s2)`; `s1-s2 ∈ ker C` | PROVED (linear algebra; rank-nullity) | spectrophotometer (full SPD); a different observer re-merges them |
| Spectral geometry - isospectral drums ✓ | Laplace spectrum `{λ_k}` | planar domain / Riemannian metric | non-isometric domains with equal spectra | PROVED by construction (GWW 1992) | the shape itself; scattering poles (exterior Neumann) |
| Quantum mechanics - ensemble ambiguity ✓ | density operator `ρ` | ensemble `{p_i, ψ_i}` / preparation | all measurement statistics `Tr(ρM)` | PROVED (HJW theorem) | none for one copy; fluctuation statistics of a many-copy ensemble |
| Gauge theory - gauge equivalence ✓ | field strength `F_μν` / observables | gauge potential `A_μ` (connection) | `A` and `A+dΛ`; non-abelian "field copies" | DEFINITIONAL for gauge; PROVED counterexamples for field copies | Wilson loops / holonomy on non-contractible space; boundary data |
| Statistics - sufficient statistics ✓ | sufficient statistic `T(X)` | data `x` | `x, x'` with `T(x)=T(x')` | PROVED (Fisher-Neyman; Halmos-Savage 1949) | the raw data (ancillary part) separates, but is irrelevant to `θ` |
| Computability - intensional vs extensional (not opened) | the computed function | program text | two programs computing the same function | PROVED undecidable in general (Rice) | none computable in general |
| Algebra / topology - quotient, canonical form (not opened) | isomorphism class | labelled object / presentation | two presentations of one class | the quotient exists; efficient canonical form OPEN (graph iso) | a canonical form, if computable |
| Linear algebra - degenerate eigenstates (not opened) | eigenvalue | eigenvector | any vector in the eigenspace | PROVED (linear algebra) | a perturbation splitting the degeneracy |
| QFT - renormalization / EFT (not opened) | low-energy S-matrix / effective action | UV completion / cutoff scheme | different UV completions, same low-energy physics | APPROXIMATE and scheme-dependent, not exact | a high-energy experiment |
| Coding theory - code vs encoder (not opened) | the code (set of codewords) | generator matrix / encoder | different generator matrices for one code | PROVED (row operations) | the encoding map, if it is given |
| Information theory - channel capacity (not opened) | capacity `C` (one number) | channel `W` | many channels with the same `C` | PROVED (capacity is a coarse functional) | the full channel matrix; finite-blocklength error exponent |

### The five opened isomers, in detail

**1. Metamerism (color science).** *Reading:* tristimulus. *Source:* spectral power distribution. The reading is a linear map `C` from spectra to `R^3`.
- MathWorld, "Metamerism" (citing Ohno 2000): "Two distinct nonnegative spectra s_1 and s_2 are metamers when C(s_1)=C(s_2). Equivalently, their signed difference s_1-s_2 lies in the linear transformation kernel of C." And: "The rank-nullity theorem guarantees a nonzero null space." And: "Changing the observer can change the linear transformation kernel, so a match for one observer need not persist for another."
- Smith and Pokorny, "Color Matching and Color Discrimination", 2003: "A human observer looking at a colored object has no way of knowing from its appearance the spectral composition of the physical stimulus." And: "Metameric lights are lights that though of dissimilar spectral radiation are seen as the same by the observer." And on trichromacy (Grassmann 1853): "It is possible to find a metamer for any light (spectral power distribution) by variation of the energies of three fixed lights, which are called primaries."
- *Indistinguishable:* every pair of spectra in the same kernel. *Proved:* yes, by linear algebra - the fibre is an affine subspace intersected with the positive cone. *Separator:* a spectrometer reads the full SPD and splits the pair; but a change of observer re-merges a different pair. **Transfer: REAL.** This is literally the green experiment - the same reading, the same kind of source, the same 3-dimensional compression of a continuous spectrum. It predicts the fibre is a continuum, not a list, and that the separator is itself observer-relative. It also shows the limit: the spectrometer separates *spectra*, not *recipes* - the process that made the spectrum is one level further down and is still not recovered.

**2. Isospectral drums (spectral geometry).** *Reading:* the Laplace spectrum. *Source:* the shape (domain or metric).
- Gordon, Webb and Wolpert, "One cannot hear the shape of a drum", Bull. Amer. Math. Soc. 27 (1992) 134-138: "We use an extension of Sunada's theorem to construct a nonisometric pair of isospectral simply connected domains in the Euclidean plane, thus answering negatively Kac's question, 'can one hear the shape of a drum?'" (Kac, Amer. Math. Monthly 73, 1966.)
- Driscoll, SIAM Rev. 39 (1997): "Recently it was proved that there exist nonisometric planar regions that have identical Laplace spectra. That is, one cannot 'hear the shape of a drum.'"
- IOP, J. Phys. A 38 (2005): "One can distinguish isospectral drums by measuring the scattering poles of exterior Neumann problems."
- *Indistinguishable:* the entire spectrum, all of it, for two genuinely different shapes. *Proved:* yes, by explicit construction. *Separator:* the shape itself is not available; a *different* instrument (exterior scattering poles) separates them - more of the same reading never will. **Transfer: REAL (structure) / SEPARATING.** It predicts: a reading can be complete for one question (all the harmonics) and still fail the source question, and the separator is a different instrument, not a longer listen. It is the cleanest proof that "all of the reading" does not imply "the source."

**3. Density-matrix ensemble ambiguity (quantum mechanics).** *Reading:* the density operator `ρ`. *Source:* the ensemble / preparation `{p_i, |ψ_i⟩}`.
- Preskill, Ph219 lecture notes: "A mixed state of a system A can be prepared as an ensemble of pure states in many different ways, all of which are experimentally indistinguishable if we observe system A alone."
- Wikipedia, "Density matrix": "A given density operator does not uniquely determine which ensemble of pure states gives rise to it; in general there are infinitely many different ensembles generating the same density matrix. Those cannot be distinguished by any measurement." (Hughston, Jozsa, Wootters 1993 for the classification.)
- *Indistinguishable:* every measurement statistic `Tr(ρM)`. *Proved:* yes - a theorem, with the ensembles classified as a unitary orbit (HJW). *Separator:* none for a single copy; a many-copy fluctuation statistic can distinguish ensembles with the same `ρ` (arXiv:quant-ph/0508207). **Transfer: REAL and SEPARATING.** This is the strongest isomer: it proves the fibre is a *continuum with a group action*, not a finite list, exactly as metamerism gives a continuum with affine structure. It predicts that "how was it made" has no canonical answer unless you fix a convention (the eigen-ensemble is the unique orthogonal one), and that the convention is a choice, not a discovery. It also predicts the separator's cost: separating the ensembles needs more copies / a new statistic, i.e. a richer instrument.

**4. Gauge equivalence / field copies (field theory).** *Reading:* field strength `F_μν` (or the observables). *Source:* gauge potential `A_μ` (a connection).
- Encyclopedia of Mathematics, "Gauge transformation": "A transformation ... which alters non-observable properties of fields (e.g. potentials) without changing the physically-meaningful measurable magnitudes (e.g. intensities)."
- MIT 8.321 notes: "The four-vector potential A_μ is redundant: the gauge transformation A_μ → A_μ + ∂_μΛ leaves the field strength F_μν invariant ... all of the redundant values of A_μ that yield the same field strength tensor describe the same physics."
- Stanford Encyclopedia of Philosophy, "Gauge Theories": two potentials "represent the same theoretical state when they are equipollent - that is, when they correspond to the same value of the field strength."
- Non-abelian subtlety (Mostow and Shnider, 1983, "Counterexamples to Some Results on the Existence of Field Copies"): "A is not always uniquely determined by F, not even up to gauge transformations, not even locally."
- *Indistinguishable:* `A` and `A+dΛ` (abelian), and in the non-abelian case inequivalent `A` with the same `F`. *Proved:* gauge invariance is definitional; field copies are proved by counterexample. *Separator:* Wilson loops / holonomy on non-contractible space (Aharonov-Bohm), and boundary data. **Transfer: REAL as a warning / DECORATIVE as a difference.** The warning is real: some "different sources" are not different at all - they are one physical state written two ways. That maps onto C7: RGB and CMYK may be two writings of one source, not two sources. The difference is decorative because gauge redundancy is descriptive, not physical: there is no "how was it made" fact being hidden, only a choice of coordinates. This isomer is the one that says *part of the apparent fibre is not real.*

**5. Sufficient statistics (mathematical statistics).** *Reading:* a sufficient statistic `T(X)`. *Source:* the data `x`.
- Encyclopedia of Mathematics, "Factorization theorem": for a statistic `T` to be sufficient, "it is necessary and sufficient that for every θ the probability density p(x;θ) can be factorized in the following way: p(x;θ) = g(x) h(T(x);θ)."
- MathWorld, "Fisher-Neyman Factorization Theorem": "a statistic T is a sufficient statistic for a parameter θ iff the probability density function of the sample can be written f_θ(x)=g_θ(T(x))h(x)." (Neyman 1935; Halmos and Savage 1949 for every dominated family.)
- *Indistinguishable:* data sets with the same `T`, for inference about `θ`. *Proved:* yes, an iff theorem. *Separator:* the raw data separates them - but the separating part is *ancillary*, irrelevant to `θ`; a different question can make it relevant. **Transfer: REAL.** It is the sharpest statement of *what the reading is for*: `T` is exactly the part of the source that bears on the question `θ`, and the rest is provably irrelevant *to that question*. It predicts that "how was it made" has no answer until a question is fixed - and that for a fixed question, some of the source is provably unanswerable and need not be. It also predicts that a scheme change (a different `θ`) can promote what was ancillary into what is sufficient.

### Recursion - the classification

- **REAL:** metamerism (1), density-matrix ambiguity (3), sufficient statistics (5); isospectral drums (2) real in structure.
- **SEPARATING:** isospectral drums (2) - scattering poles; metamerism (1) - spectrometer, observer-relative; density-matrix ambiguity (3) - many-copy fluctuations; sufficient statistics (5) - raw data, for non-`θ` questions.
- **DECORATIVE:** gauge equivalence (4) as a *difference* - the redundancy is not a hidden source; it is useful only as a warning that some fibre points are one point.
- **SILENT / not opened:** computability (6), quotient/canonical form (7), degenerate eigenstates (8), renormalization (9), codes (10), capacity (11) - named, not quoted.

The pattern across the opened fields, kept separate: color and quantum mechanics both give a **continuum** fibre (affine vs unitary orbit); drums give a **discrete** fibre with a *different* separating instrument; statistics gives an **exact functional** characterization of what part of the source matters; gauge gives a fibre that is **partly illusory**. No average across them is taken - they are four different answers to "what is the shape of the fibre," and the green experiment's fibre is the color one, with the others as structural corroboration.

---

## TRIANGULATE

Each bullet: the figures' verdict, then the world's contribution (corroborates / silent / conflicts).

- **The fibre is many-to-one and the reader holds only the reading.** Figures: Fig 14 :2-3, :57-58 (projection, lossy, indiscernibility ≠ identity); Fig 12 :14-16 (ingredients recorded, arrangement not). World: metamerism (MathWorld), density-matrix ambiguity (Preskill; Wikipedia) - both prove the fibre is a continuum. => **Triangulated, both halves agree.**
- **The named options are not one kind of thing; RGB/CMYK are instruments, not sources.** Figures: Fig 14 :6, :48 (every term an instrument); Fig 8 :13 ("same atoms, different names" - from the figure's collapse list) and Fig 6 :22 (a new instrument is an import). World: gauge equivalence (Encyclopedia of Math; SEP) shows some apparent differences are descriptive redundancy. => **Triangulated: the scheme question is a notation question, and part of its fibre is illusory.**
- **The bond, not the ingredients, decides the substance.** Figures: Fig 12 :46, :94-96, :117; Fig 13 :121-124. World: the chemistry precedent is quoted *inside* the figure; no external source was needed. => **Single-source in the figures (Fig 12), consistent with the world's isomerism.*
- **No instrument certifies the source; separation is always partial and instrument-relative.** Figures: Fig 14 :117-118, :152; Fig 6 :32-35. World: drums (GWW; scattering poles), metamerism (observer change re-merges), density matrices (need many copies). => **Triangulated: every opened field that has a separator also has a residual it cannot reach.**
- **The open source set cannot be closed from inside.** Figures: Fig 6 :21-23; Fig 8 :32, :39; Fig 9 :20, :44. World: silent - no field opened supplies a way to enumerate all schemes; the gauge case only shows how to quotient a known set. => **Held as a gap (C4 OPEN).**
- **A conflict, recorded not resolved:** Fig 14 :58 says the lineage is *kept* even when the copy is perfect, while the green observer holds only the reading (C2). The reconciliation is Fig 13 :127-130 - the lineage is kept *in the record*, not in the reading. The record is what the observer lacks. No figure is contradicted; the two lines are about different seats (Fig 10 :86: "Whoever is measured by a reading cannot own it").

---

## THE LADDER'S STATUS

The ladder named in the prompt is `iO -> OW -> P != NP`. Its three legs, each marked honestly. This is a *report of status*, not a claim made here.

| leg | statement | status | note |
|---|---|---|---|
| **A** | `iO` exists | **UNKNOWN** | No proof is known; nothing in this loop bears on it. |
| **B** | `iO => OW` | **UNPROVEN PREMISE** | As usually stated the claim is `iO + OWF => OW`; `iO` alone is not the standard hypothesis. This loop does not supply either premise. |
| **C** | `OW` exists `=> P != NP` | **KERNEL-CHECKED** | The corridor's chain (Lean-checked). This is the one leg that is machine-checked. |

So: **one leg kernel-checked (C), one leg a premise (B, and the premise is `iO + OWF`, not `iO`), one leg unknown (A).** The ladder's top - whether `iO` exists - is open. Nothing in the green loop moves any of the three.

Why the green experiment is an isomer of this ladder *at all*, and why it is only a shape: an obfuscator is a map that takes two extensionally equivalent programs (same reading, different source) and makes them indistinguishable, which is exactly the "reading vs source" fibre of the green experiment; a one-way function is a map whose fibre is *hard to invert*, which is the green experiment's inverse problem made computationally hard. The green experiment is the **manifest** version: its fibre is easy to describe and its inversion is easy once you have a spectrometer. iO and OWF need a **hidden** fibre - one that is hard to invert or hard to distinguish. The *shape* transfers; the *hardness* does not. That is the whole honest content of the connection, and it is why this loop is a WATSON search and not a proof.

---

## VERDICT

What the family of isomers says about the green's structure:

1. **The green is a reading, not a source.** It is a 3-dimensional projection of a continuous spectrum (metamerism, PROVED). "How was it made" asks for what the projection discarded (Fig 14 :57-58), and the observer never holds it (C2).
2. **The fibre is a continuum, not a list.** Two independent fields - color (affine subspace ∩ positive cone) and quantum ensembles (unitary orbit) - prove this. The four named options are a handful of points in a set with the cardinality of the continuum.
3. **The named options are of three different types** (C7): a recipe with an unnamed bond (blue + yellow), two coordinate schemes (RGB, CMYK), and an open-world hypothesis. The experiment's apparent difficulty is largely this bundling; Fig 9 :54 says to unbundle before searching.
4. **The bond is the missing half.** "Blue + yellow" is not an answer until additive vs subtractive is named (Fig 12 :46, :94-96) - the same words give white-ish under one bond and green under the other.
5. **Some of the fibre is illusory.** Gauge equivalence warns that not every distinct description is a distinct source: RGB and CMYK may be two writings of one source (C7), and part of the "isomer" set is notation, not substance.
6. **Separation is real, partial, and instrument-relative.** A spectrometer separates tristimulus metamers; a changed observer re-merges a different pair; drums are separated by scattering poles but never by more listening; quantum ensembles need many copies. No instrument certifies that the source is reached (Fig 14 :117; C5).
7. **The open set stays open.** "A scheme we do not know" is an import, not a composition (Fig 6 :22), and cannot be closed by search from inside (Fig 8 :39; Fig 9 :20).

The honest summary of the loop: the green experiment is a **REAL** instance of a lossy many-to-one reading whose fibre is a continuum, whose bond is underdetermined by its ingredients, and whose source is separable only by a richer instrument that still does not certify the source. The isomers in drums, quantum ensembles and statistics **corroborate** the shape; gauge equivalence **separates** the part that is notation from the part that is substance; the rest are **decorative or silent**. The loop **does not** turn any of this into hardness: it exhibits no one-way function and no obfuscator, and it moves none of the ladder's legs.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line).

World (opened this loop: full pages or excerpts, as marked):
- "Metamerism", Wolfram MathWorld, https://mathworld.wolfram.com/Metamerism.html (cites Ohno 2000).
- D. H. Smith and J. Pokorny, "Color Matching and Color Discrimination", in *The Science of Color*, 2003, https://sites.socsci.uci.edu/~kjameson/SmithPokorny2003.pdf (Grassmann 1853).
- "Metamerism (color)", Wikipedia, https://en.wikipedia.org/wiki/Metamerism_(color).
- C. Gordon, D. L. Webb and S. Wolpert, "One cannot hear the shape of a drum", Bull. Amer. Math. Soc. 27 (1992) 134-138, https://arxiv.org/abs/math/9207215 ; M. Kac, "Can one hear the shape of a drum?", Amer. Math. Monthly 73 (1966); T. A. Driscoll, SIAM Rev. 39 (1997) 1-17, https://www.math.ucdavis.edu/~saito/courses/ACHA.READ.F03/driscoll-drum.pdf ; "Can one hear the shape of a drum? revisited", J. Phys. A 38 (2005), https://iopscience.iop.org/article/10.1088/0305-4470/38/9/L02
- J. Preskill, "Quantum Information", Ph219/CS219 notes, https://www.lorentz.leidenuniv.nl/quantumcomputers/literature/preskill_2_update.pdf ; "Density matrix", Wikipedia, https://en.wikipedia.org/wiki/Density_matrix (Hughston, Jozsa, Wootters 1993); "Density Matrix in Quantum Mechanics and Distinctness of Ensembles ...", arXiv:quant-ph/0508207, https://arxiv.org/html/quant-ph/0508207v1
- "Gauge transformation", Encyclopedia of Mathematics, https://encyclopediaofmath.org/wiki/Gauge_transformation ; MIT 8.321, "Quantum Theory I, Lecture 12", https://ocw.mit.edu/courses/8-321-quantum-theory-i-fall-2017/01b5d22a8f12b211a70729d74666f166_MIT8_321F17_lec12.pdf ; "Gauge Theories in Physics", Stanford Encyclopedia of Philosophy, https://plato.stanford.edu/entries/gauge-theories ; Physics Stack Exchange answer citing Mostow and Shnider (1983), "Counterexamples to Some Results on the Existence of Field Copies", https://projecteuclid.org/euclid.cmp/1103940415
- "Factorization theorem", Encyclopedia of Mathematics, https://encyclopediaofmath.org/wiki/Factorization_theorem ; "Fisher-Neyman Factorization Theorem", MathWorld, https://mathworld.wolfram.com/Fisher-NeymanFactorizationTheorem.html (Neyman 1935; Halmos and Savage 1949).

Not opened, named plainly (no quote is attributed to these): Rice's theorem on intensional vs extensional equivalence; quotient structures and canonical forms (graph isomorphism); degenerate eigenstates; renormalization / effective field theory scheme dependence; error-correcting codes (code vs encoder); channel capacity as a coarse functional.
