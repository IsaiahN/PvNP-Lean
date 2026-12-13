# WATSON Proper-Math Fishing Bank

Run: propermath_fishing | 2026-12-12 | Mode: specified
Question (one, well-formed): for each gap in the gaps' table [1-6], what is the known formal structure that anchors it, and does each anchor actually fit the gap's face?
The user's directive carried: the Tether is self-consistent but the formalization's gaps are lowkey a hack; the anchors pulled from the literature; the fit checked, never assumed.
No-claim discipline: no P=NP or P!=NP claim appears anywhere in this bank.

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## SEARCHED (A3, banked)

- `TetherCore.lean` DB4: `negPrice_carried_open` already carried as an explicit unresolved parameter (Operators :77-78), provably not consumed by the current bridge, never silently zero. The certified theorem `bondCount_neg` fixes negation out of the bond count.
- Run 155: Bennett's logical depth already read once, as the two-currencies reverser (depth is lexical; one significance bit flips computability; Kt the canonical sum).
- Run 1265: Rissanen MDL banked as the cost model's units; the units are not open.
- Run 1288: the Wright-Fisher model banked as the H-candidate's C1 (the existence side only).
- No prior propermath bank existed; this is the first fishing pass.
- Corridor Lean lane intact and untouched: `WDConsumption.lean`, `TetherCore.lean`, `CryptomaniaChain.lean`.

## THE PRE-REGISTRATION (C2, stated before the fishing)

Per gap, the fit check's faces, as carried:

1. **GAP 1 negation's price**: the figure's own three faces (Operators :78: "an atom slot, nothing, or the choice of what to negate"), plus the pre-registered reading: the price of negation is NOT a constant but the find side's own price - the cost of the search that finds what to negate. The anchor must price a unary operator's face without silently zeroing it.
2. **GAP 2 the substrate bridge**: a bits-to-bp declaration (the user's authored convention, Fig 10 :47: "a convention that decides an outcome has stopped being one"); the zone must fall out as a consequence, not be fixed by the bridge.
3. **GAP 3 the stationarity law's two faces** (Run 1295): the network's balance condition vs the time-face law, kept apart, not blended.
4. **GAP 4 the corridor-map interface** (Run 1294): whether the corridor's accepted SAT_n population is the map's range's image at all - a semantic question, not an encoding question.
5. **GAP 5 the ground's refusal's semantics**: the ground external, non-negotiable, at most an opaque oracle type; the kernel certifies the protocol, never the ground's outputs.
6. **GAP 6 the three-role division's own face**: decay protects the verdict, lineage establishes legitimacy, the kernel decides rightness; the boundary between the roles is the framework's statement, not the kernel's provable property.

Gaps 7 (Layer 3's seven decisions) and 8 (the direction check) were not in the pre-registration's scope: not fished this loop. Bundling them here would violate the one-question discipline. Gap 8 stands as carried: a named gap for Isaiah, no obligation priced.

## THE FISHING (per gap: anchor, exact statement, fit check, verdict, remainder)

### GAP 1 - Negation's price

**Anchor: Rissanen's MDL (stochastic complexity), 1986/1987.** Exact content: the two-part code `l(M) + l(x|M)` prices the model's description and the data-given-the-model; stochastic complexity `SC(x) = -log f(x|theta_hat) + log integral f(y|theta_hat_y) dy` is the shortest code length relative to a declared model class; the extended coding theorem: no process g has mean code length below SC by more than o(log n) off a measure-zero set; SC is also the greatest lower bound for prediction errors.

**Fit check.** Face requirements: a price for the unary operator, in the record's two currencies, never silently zero, with three candidate faces. Anchor guarantees: prices descriptions in bits, relative to a declared class; the price of a choice is the code length of the index over the enumerable alternatives.

- The "choice of what to negate" face: Fig 5 :58 makes the candidates ENUMERABLE (every bound term is one). An index code over N enumerable candidates costs log2(N) bits - exactly the shape of the bond term `(k-1) log2(|bonds|)`. The bits face is therefore bounded: `<= log2(#bound terms)`, strictly positive when more than one candidate stands. That is the MDL face of the price, and it matches the figure's own flat-case logic: one bond type costs nothing, one candidate costs nothing - "nothing" is the degenerate case of the same formula, not a separate zeroing.
- The actions face: MDL prices descriptions only. The search that finds what to negate spends the OTHER currency (Fig 12 :125-130: bits price the description, actions price finding out whether it holds; they do not add). The pre-registered reading (the price is the find side's own price) lands in the actions currency, outside MDL's reach.

**Verdict: FITS-WITH-AMENDMENT.** The amendment: MDL anchors the bits face only; the price stays carried per-face.
**Remainder:** (i) the actions face (the find side's own price) - open, now with its currency named; (ii) the atom-slot face (the arity of the unary constructor) - not priced by MDL, open; (iii) `negPrice_carried_open` stands, now three-faced: bits bounded (an index code, >0 under more than one candidate), actions open, atom-slot open.

### GAP 2 - The substrate-identity declaration (the bits-to-bp bridge)

**Anchor: the Solomonoff-Kolmogorov-Chaitin invariance theorem** (Li-Vitanyi Thm 2.1.1). Exact content: there exists an optimal universal machine U such that for any other machine T there is a constant c_T (independent of x) with `C_U(x|y) <= C_T(x|y) + c_T` for all x, y; between any two universal machines U, U': `|K_1(x) - K_2(x)| <= C(L1,L2)` for all x, the constant depending on the machines, never on x.

**Fit check.** Face requirements: a convention that changes the corridor's units without deciding an outcome (Fig 10 :47); the zone falls out as a consequence. Anchor guarantees: any two UNIVERSAL encodings differ by at most an additive constant, everywhere; the constant's size is undecidable in principle; the ordering of complexities is eventually machine-independent (the theory is inherently asymptotic - a statement about a fixed small string is not meaningful).

- The theorem is the exact formal content of Fig 10 :47's guard: a convention is legitimate iff the outcomes it changes lie only in the constant's shadow; a convention that moves outcomes outside the shadow is a verdict-decider. The zone's side is invariant in DIRECTION for objects far from the threshold; within C of the threshold it is not decidable from the convention at all.
- The condition: the theorem applies only when BOTH encodings are universal (partial recursive). A bits-to-bp bridge is an invariance face only if the bp encoding is itself universal. If the bp encoding is a restricted substrate, the bridge is not an encoding change but a lossy transform - and that is membrane territory, priced by the round trip (Fig 4 :28-32), metered as R_T.

**Verdict: FITS-WITH-AMENDMENT.** The amendment: the bridge's formal face splits by the substrate's universality - universal: invariant up to a constant, the zone falls out as a consequence exactly as carried; not universal: the bridge is a crossing, metered by R_T, and the zone falls out of the meter, not the convention.
**Remainder:** (i) the constant's size - undecidable in principle for a universal pair, measurable only per instance; (ii) the bp encoding's universality - a property of the substrate to be declared or measured, not decidable from the figures.

### GAP 3 - The stationarity law's two faces

**Anchor: the Wright-Fisher stationary distribution** (Wright 1931/1945; Crow-Kimura 1970; Griffiths 2003; Burden-Tang 2016/2017). Exact content: under two-way mutation with rates u, v > 0 absorption is impossible; a unique stationary distribution exists and is reached from ANY initial condition; the diffusion stationary density of the allele frequency is Beta(2N*nu, 2N*mu) with mean nu/(mu+nu); multi-allelic, parent-independent mutation: `P*(x) = Gamma(2R) * prod_i x_i^(2 m_i - 1) / Gamma(2 m_i)`, `R = sum_j m_j`, with full-interior support iff all m_i > 0.

**Fit check.** Face requirements: the time-face law (the population reaches a stationary state) and the network-face balance condition (its structural form), kept apart. Anchor guarantees: the theorem carries BOTH faces as one result's two readings, and they are provably distinct objects.

- Time-face: the convergence theorem - existence, uniqueness, reachability from any initial condition; the mean converges to nu/(mu+nu) exponentially at rate (1-u-v); the density converges to Beta(2N*nu, 2N*mu).
- Network-face: the stationary density's functional form, determined by the mutation matrix's structure - irreducibility (all m_i > 0) is exactly what makes the support the full interior. The balance's shape is read off the density, not off the convergence proof.

**Verdict: FITS.** The two faces are the distribution's existence (time) and its support's shape (network), the anchor provides both, and their separation is the theorem's own, not an imposed read.
**Remainder:** (i) the corridor's own parameters - what plays mu, nu in the corridor's population is the corridor's to supply; the anchor gives the form; (ii) the regime declaration - the Beta/closed form is the diffusion approximation (N large, rates small); the exact finite chain also has a unique stationary distribution (irreducible finite chain) but not the Beta form; the bank must say which regime is claimed; (iii) the divergence case has formal content: under one-way or zero mutation the time-face puts the mass on the boundary while the interior balance fails - the faces' disagreement NAMES the mutation regime, which is how the law's two faces stay kept apart rather than blended.

### GAP 4 - The corridor-map interface

**Anchor: the fitness-landscape formalism** (Watson et al. JR Interface 2019; Fontana-Schuster; Stadler line). Exact content: the landscape is TWO distinct mappings - the GP map and the phenotype-to-fitness function `f : P x E -> R`; the GP map is a relation `R_GP subset (G x E) x P`, typically many-to-one, not necessarily a function; the genotype space `(G, mu)` is a directed graph under the mutation mapping; a non-injective GP map makes the induced fitness degenerate and non-invertible; the fibers `f^{-1}(t)` are the neutral networks; the induced phenotype neighborhoods are `A(t) = union over g in f^{-1}(t) of f(N(g))`.

**Fit check.** Face requirements: whether the corridor's accepted SAT_n population is the map's range's image at all - semantic (are the SAT instances the genomes' fitness targets), not encoding. Anchor guarantees: the question's exact formal shape - `pop subset image(f)` iff every accepted instance has a nonempty fiber under the declared map; the fibers' structure (many-to-one, non-invertibility) is what Fig 10 :70 already names ("The tree of life is what a non-invertible transform looks like from outside").

- The pre-registered negative check confirmed: the invariance theorem does NOT fit this face. Whether the corridor's population is the map's image is not an encoding question; a universal-encoding constant says nothing about whether SAT instances sit in the map's range. That non-fit is recorded (PF-F2), not forced.
- The anchor cannot DECIDE the corridor's fibers: it gives the question's shape. Deciding needs the corridor's GP map EXHIBITED - the genotype encoding declared, which is a Fig 10 :45-46 authorable convention (the seat may author what has no truth value; the declared map is one).

**Verdict: FITS-WITH-AMENDMENT.** The amendment: the map must be declared for the corridor first; then fiber-nonemptiness is a SEARCHED question on the corridor, decidable per accepted instance by construction.
**Remainder:** (i) the map's declaration itself (which encoding of SAT instances is the phenotype space); (ii) whether the accepted population is a biased SAMPLE of the image (a second question - the map's sampling measure vs the corridor's acceptance rule - priced separately, not bundled here).

### GAP 5 - The ground's refusal's semantics

**Anchor: the oracle-machine formalism** (Turing 1939; the standard definition, Arora-Barak flavor). Exact content: an oracle TM is a TM with a designated oracle tape, a query state, and yes/no answer states; in one step the external module answers "is the query string in A" for an opaque `A subset Sigma*`; the machine's transition function governs every state EXCEPT the query state; the oracle's answers are inputs the machine cannot reconstruct, certify, or enumerate; Turing reduction `A <=_T B`; relativization: every result provable from the machine's uniformity properties alone holds for EVERY oracle.

**Fit check.** Face requirements: a type under which "the kernel certifies the protocol, never the ground's outputs" is provable, and the refusal has semantics. Anchor guarantees:

- The type IS the face: the oracle is opaque; the machine type is well-defined without characterizing the oracle; and relativization is literally the three-role division's kernel face stated as a theorem - the protocol's provable properties are exactly the oracle-independent ones.
- The Lean face exists: the tcslib blueprint carries `Turing.OracleTM` with well-formedness, step semantics relative to an oracle, and the embedding results - the corridor's Lean lane can carry this type directly, kernel-checked.
- The refusal: the standard oracle is TOTAL (every query answered yes or no). The ground's refusal - no answer - needs a PARTIAL oracle face: a third answer state, or an undefined transition at the query state (the query never resolves). This is a conservative extension of the definition and the relativization discipline carries over, but it is an AMENDMENT, named here, not assumed.

**Verdict: FITS-WITH-AMENDMENT.** The amendment: partial-oracle variant for the refusal semantics; total oracle covers the answering ground only.
**Remainder:** (i) which oracle the ground instantiates is not formalizable from inside - that is the anchor's feature, not a gap in it; the framework is oracle-agnostic by construction; (ii) the refusal's frequency and content stay outside the kernel by construction - no formal pull can price them, and none is owed.

### GAP 6 - The three-role division's own face

**Anchor: the soundness/completeness/independence separation** (Goedel I and II; Tarski's undefinability; the reflection scheme; SEP 2013, read). Exact content: First theorem - any consistent, effectively axiomatized F containing Robinson arithmetic Q has a sentence G_F neither provable nor refutable (consistency bars `F |- G_F`; 1-consistency bars `F |- not G_F`); Second theorem - `F does not |- Con(F)`; the reflection scheme `Prov_F(ulcorner A urcorner) -> A` expresses soundness only as a SCHEME, entails `Con(F)`, and is not provable in F; the proof relation `Prf_F(x, y)` is strongly representable and decidable.

**Fit check.** Face requirements: the kernel decides rightness but cannot certify its own role's boundary; lineage establishes legitimacy; decay protects the verdict; the boundary is the framework's statement, not a kernel-provable property. Anchor guarantees:

- Kernel/rightness: soundness is exactly the property NOT internally statable - no truth predicate in the language (Tarski), only the reflection scheme, which entails Con(F) and is barred by Goedel II. "The boundary between the roles is the framework's statement, not the kernel's provable property" is this, verbatim in formal dress.
- Lineage/legitimacy: the proof relation `Prf_F(x,y)` is strongly representable and decidable - legitimacy is internally certifiable, rightness is not. This is Fig 10 :65-66 carried by a theorem: provenance shows a ruling was reached legitimately, never that it was right.
- Independence: G_F exists and is independent - the boundary is a METATHEOREM, provable from outside F and not inside. The framework's statement stands at the meta-level, which is exactly the division's own face.

**Verdict: FITS.** The three roles map onto the separation's three properties with no strain, and the mapping keeps the faces apart.
**Remainder:** (i) the decay role has no Goedel face - it prices through the other currency (Landauer, banked Run 1260: erasure >= kT ln 2), and the two-currencies discipline keeps it there; (ii) the anchor applies to the corridor's kernel iff its axiomatization is effectively decidable and consistent - the Lean receipts certify the derivations; consistency is assumed, never certified internally, which is the division's own face restated, not a new gap; (iii) no complexity-class content is claimed or implied - the anchor is provability structure only.

## THE ADJUDICATION (the ledger)

| Gap | Face | Anchor | Verdict | What the anchor provides | Remainder |
|---|---|---|---|---|---|
| 1 negation's price | the unary operator's cost, three faces, never zero | Rissanen MDL (stochastic complexity, two-part code) | fits-with-amendment | the bits face bounded: index code over enumerable candidates, `<= log2(#bound terms)`, >0 under more than one; "nothing" = the flat case of the same formula | actions face open (the find side's own price, actions currency); atom-slot face open; `negPrice_carried_open` stands, three-faced |
| 2 substrate bridge | a convention that does not decide an outcome; the zone falls out | Kolmogorov invariance theorem | fits-with-amendment | Fig 10 :47's guard in formal dress: outcomes change only within the constant's shadow; direction invariant far from the threshold | constant's size undecidable in principle; bp encoding's universality to be declared or measured; non-universal case = an R_T-metered crossing |
| 3 stationarity's two faces | network balance vs time law, kept apart | Wright-Fisher stationary distribution | fits | time-face = existence/uniqueness/reachability (Beta form, mean nu/(mu+nu)); network-face = the density's form and support (irreducible mutation) | the corridor's mu, nu analogue; the regime declaration (diffusion vs exact finite chain); the divergence case names the mutation regime |
| 4 corridor-map interface | is the accepted population the map's image | fitness-landscape formalism (GP map + fibers) | fits-with-amendment | the question's exact shape: `pop subset image` iff every accepted instance has a nonempty fiber; invariance theorem recorded DOES-NOT-FIT this face | the GP map must be EXHIBITED (an authorable convention); then fiber-nonemptiness is a corridor SEARCHED question; sampling bias priced separately |
| 5 ground's refusal | opaque oracle type; kernel certifies the protocol, never the outputs | oracle-machine formalism (+ tcslib `Turing.OracleTM`) | fits-with-amendment | the type IS the face; relativization = the kernel face as a theorem; Lean-checkable today | the partial-oracle variant for refusal (conservative extension, named); which oracle the ground instantiates stays outside by construction |
| 6 three-role division | the boundary is the framework's statement | soundness/completeness/independence (Goedel I+II, Tarski, reflection) | fits | soundness external (reflection scheme, barred inside); lineage = strongly representable proof relation; the boundary = the metatheorem face | decay has no Goedel face (priced in the other currency, Landauer banked); consistency assumed, never certified internally |

Branch table: GAP 3 and GAP 6 branch (a) fits; GAP 1, 2, 4, 5 branch (b) fits-with-amendment, each amendment named; no gap branches (c) does-not-fit as its final verdict - but one anchor WAS refused on fit (the invariance theorem at GAP 4, recorded under PF-F2, replaced by the GP-map anchor that fits the face).

Falsifiers held: PF-F1 every fit check run per anchor, face requirements vs anchor guarantees; PF-F2 the need match enforced (one non-fit recorded rather than forced); PF-F3 no merging - one anchor per gap, verdicts kept separate, nothing averaged.

## THE NEXT MOVE

1. Carry the two Lean-carryable anchors into the corridor's lane: GAP 5's oracle type (tcslib `Turing.OracleTM`, with the partial-oracle amendment as a separate module so the total and partial faces stay separate) and GAP 6's division (a provenance/rightness separation lemma mirroring the reflection scheme's non-provability).
2. Declare GAP 2's and GAP 3's parameters: the bp encoding's universality (decides invariance vs R_T), and the corridor's mutation analogue plus the regime (diffusion vs exact chain).
3. Exhibit GAP 4's GP map as an authorable convention, then run the fiber-nonemptiness check as a corridor SEARCHED question.
4. GAP 1's three-faced price stays carried; the actions face awaits its own loop (it is a currency question, not an anchor question).
5. GAPs 7 and 8 stand as carried, each owed its own loop.

## SCOPE LINE

One question this loop: the anchors and their fit per gap [1-6]. Gaps 7-8 not fished. Nothing here claims P=NP or P!=NP. All verdicts are specified-mode candidate rows: anchored, not ground-settled. Sources read this loop: Li-Vitanyi (CWI 1992; arXiv:0809.2754), Bennett 1988 (UC Davis copy), Rissanen 1986/1987 (+ PMC8871178), the WF/diffusion sources (Springer JMBl 2018, PMC5837693, Griffiths 2003, zefr OIPI 2025), the fitness-landscape sources (JR Interface 20190332, Open Biology 180069, Fontana-Schuster topoJTB), the oracle formalism sources (RWTH KTQC ch.4, Princeton, Colorado Mayr, Buffalo Regan, tcslib blueprint, Patey), and the SEP Goedel entry. Never cite what was not read: all above were read in full or in the sections quoted.
