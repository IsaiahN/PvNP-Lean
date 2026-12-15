# The algorithmic method in the average case, through the WATSON loop

The question: **can Williams' algorithmic method be run in the average-case setting, where one-way functions live?** Read-only run: no builds, no record edits, no commits. No P=NP or P≠NP claim is made or implied anywhere, and no lower bound against any circuit class is attempted here - only what the literature states is reported. The figures are the arbiter; the world only corroborates.

This is the single unsearched intersection named by the engine filter: OWF is blocked on the invariant side (natural proofs) and on the diagonal side (relativization is oracle-ambiguous), leaving the algorithmic method's non-relativizing diagonal, run in the average case. The earlier worst-case room is `PvNP-Lean/papers/loop_algorithmic_method.md`.

The Tether half was run against `watson/FIGURES_TEXT.md`, citing `Fig N :line`. The World half was run against opened sources only: five PDFs were fetched and their full text layers extracted and read (not abstracts). Nothing is averaged across the two halves.

---

## QUESTION

In effect terms. The worst-case algorithmic method proves, unconditionally, that a language in a large uniform class (NEXP, EXP^NP, NE) is not computed by a family of circuits from a restricted class C, by exhibiting a satisfiability algorithm for C that beats brute force and diagonalising against the assumption that C holds the big class. The average-case question replaces two things:

- **the assumption**: not "C holds the big class", but "C computes the big class correctly on a large fraction of inputs" - i.e. C *approximates* or *correlates* with it;
- **the algorithm**: not SAT, but approximate counting - **#SAT**, **CAPP** (approximate the accepting probability of a circuit given a random assignment), or **Gap-UNSAT** (distinguish C ≡ 0 from C having at least 1/3·2^n satisfying assignments). These are the average-case analogue of SAT, because an approximation statement needs to tell a large fraction apart from a small one, not just yes from no.

The target is then a **correlation bound**: for every polynomial-size circuit family {C_n} in C, there are infinitely many n on which C_n agrees with the hard language on at most a 1/2 + ε(n) fraction of inputs. That is an average-case lower bound.

Sub-questions as posed: (1) what the statement is; (2) whether it exists; (3) what breaks; (4) whether it touches OWF; (5) the smallest live piece. They are answered in that order in THE LEGO LIST and VERDICT.

---

## DOMAIN CENSUS

**R** (the average-case algorithmic method as a relation): arity 4 - a **distribution D** over inputs, a **circuit class C**, an **average-case algorithm A_avg** for C (#SAT / CAPP / Gap-UNSAT), and an **approximation lower bound L_avg** for a uniform class against C.

- **Symmetry**: A_avg and L_avg are *dual readings of one fact* - the algorithm is a filter over the same formulas the lower bound refuses - not interchangeable. One is a budget (actions), the other a verdict (bits). D is the **anchor**: it must not update because the algorithm or the prover wants it to.
- **Scale**: one circuit class at a time. The method scales by climbing classes (ACC⁰ → ACC⁰∘THR → …), not by size; and it carries two extra parameters the worst-case version does not have - the **approximation advantage ε** and the **distribution D**.

Domains (actors / currency / anchor):

- **the distribution D**: a sampler / measure (the fraction of inputs) / an input ensemble - an anchor only if fixed in advance (uniform, or a locally samplable distribution named before the algorithm).
- **the circuit class C**: gates (AND/OR/NOT/MOD_m/THR) / depth and size / a circuit family.
- **the average-case algorithm A_avg**: the algorithm / time (actions) / the approximate fraction of satisfying assignments - checkable, so it can be wrong.
- **the approximation lower bound L_avg**: a language L in NQP or NEXP / proof bits (description) / the failure of every C-family to agree with L on more than 1/2 + ε.
- **the diagonal ground**: the hierarchy theorem (in the average-case proofs, its *unary* version) / a worst-case separation / the contradiction.
- **the transfer to NP / OWF**: a reduction or magnification / open / the record.
- **the record**: lineage of circuit classes and of the algorithms that bought them.

Order by dependency (Fig 3): D → C → A_avg → L_avg → transfer → record.

---

## TETHER (primary, verbatim)

### T1 - the average is a pooled reading, never a per-instance verdict

Fig 1 :19 "The residual is indexed by object slot, not aggregated."
Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."
Fig 1 :28 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."
Fig 1 :13 "a global R near zero with one live slot residual is a legal state"
Fig 1 :20 "Support is satisfied when some slot carries positive mass, so a global residual near zero with one live slot is a legal state and not an inert one."
Fig 10 :24-26 "the ground does not decay, the channel does" / "stale percepts, dropped transients, saturated metrics, pooled readings" / "the output is not a verdict, it is you have lost touch"

**RULING.** The average-case lower bound is an aggregate over inputs, and the figure is explicit that aggregation is how a live signal disappears. But the exact form matters. The correlation bound quantifies *over every circuit first* and asserts a lower bound on the mass of inputs it gets wrong: ∀ C, Pr_x[C errs] ≥ 1/2 − ε. That is not "the average algorithm is bad"; it is "every candidate leaves a positive fraction of slots live (wrong)". It is the Fig 1 :20 form - positive mass in some slots - not the Fig 1 :22 failure, where one reading is substituted for another. So it is **legal as a budget reading** and it is **not a witness of where the hardness sits**: it deliberately discards which inputs. That is a filter-grade fact (T3), and it is also a pooled reading in Fig 10 :26's sense - a fact about the channel D, not about the ground per input. **HELD as a filter; STRAINED as a verdict.** The strain is recorded, not resolved: the average-case statement cannot say where the signal is, only how much of it there is, and any claim that it identifies a hard instance is the aggregation error.

### T2 - the search is distributed, and the searchers must be independent

Fig 6 :50 "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."
Fig 6 :53-54 "searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."
Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."
Fig 2 :40-41 "Correlation has valence." / "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

**RULING.** The average-case setting is literally "distribute the search": the uniform distribution is the maximally spread, unauthored sweep of the input space, and independence is the parameter. This is the strongest *positive* Tether reading for the average-case direction - it is closer to the figure's instruction than the worst-case bound, which is one live slot. But the same figure prices the corroboration: an average-case lower bound, the PRG it yields, and the derandomisation it gives are one evidence pool (Fig 2 :40), not three independent confirmations. **HELD.**

### T3 - filter vs witness

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Fig 9 :17 "φ found: one composition that pays, proved inside"
Fig 9 :18 "φ* out of reach: nothing inside can prove that"
Fig 9 :19 "the witness is always imported"
Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside"

**RULING.** The #SAT/CAPP/Gap-UNSAT algorithm is the **filter** (budget side). It does not hand the verdict: the verdict is the hierarchy contradiction, and the algorithm is used only to check the guessed witness inside it. Legal - the same structure as the worst-case room. In the average-case proofs the verdict's ground is the **unary** nondeterministic time hierarchy theorem (Chen 2019), so the ground is thinner than in the worst case. For general circuits the witness for a lower bound is still **imported** (the algorithm), and "it is not in here" cannot be proved from inside. **HELD for ACC⁰-type C; OWED for C = P/poly.**

### T4 - underivable vs unreachable

Fig 8 :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

**RULING.** For the general-circuit Gap-UNSAT/#SAT/CAPP algorithm - the average-case mint - the same open classification as the worst-case room applies. Whether it is **underivable-in-principle** or **unreachable-at-budget** is undecided. **OWED (undecided).**

### T5 - the distribution is the anchor, and it must be unauthored

Fig 2 :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor."
Fig 2 :33 "The anchor must not update."
Fig 10 :73-74 "The residual selects the members, but only from what is available. A candidate set chosen by a participant is an authored room however well the selection is reasoned, so the pool must be unauthored first and examined second."
Fig 10 :75-79 "A conscientious selection is still a selection, so unauthored needs a mechanism: a lottery / everyone who qualifies / a set assembled before the question existed / or the habitat itself, enumerated rather than composed."

**RULING.** The distribution D is the average-case claim's anchor. It must be fixed before the algorithm and must not move because the proof wants it to; a distribution chosen by the participant is an authored room. The uniform distribution is exactly "everyone who qualifies" (Fig 10 :77), and a fixed sampler named in advance is "a set assembled before the question existed" (Fig 10 :78). **HELD for the uniform distribution and for a pre-declared sampler; ILLEGAL for a distribution tailored to the algorithm.**

### T6 - settled is not usable

Fig 5 :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one."
Fig 5 :71-72 "Whether a settled term can be composed over is a fact about how it composes, not about what it paid. So a system can hold terms it purchased and cannot use, and a library that grows is not a reach that grows."

**RULING.** The ACC⁰ average-case lower bounds are **settled** (they are theorems). Whether they can be composed over to P/poly, or to OWF, is a separate fact about composition. A library that grows is not a reach that grows. **HELD for ACC⁰; OWED for the composition.**

### T7 - two currencies

Fig 12 :125-127 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds."
Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it."

**RULING.** The approximate-counting algorithm is priced in **actions**; the approximation bound is priced in **bits**. The exchange rate - how much average-case circuit reach one action of #SAT speedup buys - remains **OWED**.

### T8 - progress per handoff

Fig 7 :26 "progress per handoff: R = h² × S"
Fig 7 :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff / the ground's pressure on the room"

**RULING.** h² is the fidelity of the approximate counter (does the estimated fraction track the true fraction); S is the ground's pressure (the hierarchy contradiction). For ACC⁰∘THR both are nonzero. For general circuits h² is the missing factor - there is no Gap-UNSAT algorithm - so the chain runs in place. **HELD for ACC⁰-type C; h² OWED for P/poly.**

### T9 - where the chain stops

Fig 3 :16-17 "reached, so its state can be read" / "not reached, so not assessable"
Fig 3 :18 "Where a given chain stops is a reading, never a property of the chain."
Fig 3 :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing."

**RULING.** The chain reaches L_avg for ACC⁰-type C (a verdict about a distribution). It does not reach OWF. A reading taken at OWF from this method is a reading of nothing - not a weak reading. **OWED at best; UNREACHABLE under the current reading.**

### T10 - the strain, stated in figure terms

The strongest strain is T1. The average-case setting is the one place where the Tether's per-slot discipline and the thing that lives there (OWF) pull in opposite directions: OWF is itself an average over a secret, while Fig 1 :28 says averaging throws away where to look. The figure's own resolution is Fig 1 :20 - a global reading with one live slot is *legal but not inert*, i.e. incomplete about location while still a true statement about mass. That is exactly the status of an average-case circuit bound: true about mass, silent about location. It does not make the average-case bound wrong; it makes it a filter. And it predicts, before the world is consulted, that the average-case bound will not by itself produce the search witness OWF needs.

---

## WORLD (secondary, opened sources only)

All five sources below were fetched as PDFs and their full text layers extracted and read. Typographic ligatures in the extraction are normalised when quoting; nothing else is changed.

### W1 - the average-case algorithmic method as a theorem

**Lijie Chen, "Non-deterministic Quasi-Polynomial Time is Average-case Hard for ACC Circuits", ECCC TR19-031 (2019).**

"Theorem 1.2. For a circuit class C ∈ {TC⁰, Formula, P/poly}, if for a constant ε > 0, there is a 2^{n−n^ε} time non-deterministic Gap-UNSAT algorithm for 2^{n^ε}-size C circuits, then for all constants a and c, NQP is not (1/2 + 1/n^c)-approximable by 2^{log^a n}-size C circuits."

"Theorem 1.1. For all constants a,c, there is an integer b, such that NTIME[2^{log^b n}] is not (1/2 + 1/log^c n)-approximable by 2^{log^a n} size ACC⁰∘THR circuits."

This is the average-case analogue of Williams' Theorem 2.1, and it is stated for C = P/poly. Its hypothesis for P/poly - a nontrivial Gap-UNSAT algorithm for general circuits - is exactly what the worst-case room called the general CircuitSAT mint, in a slightly weaker (promise) form.

### W2 - why the original proof does not carry over

**Ruiwen Chen, Igor C. Oliveira, Rahul Santhanam, "An Average-Case Lower Bound against ACC⁰", ECCC TR17-173 (2017).**

"In a seminal work, Williams [26] showed that NEXP ... does not have polynomial-size ACC⁰ circuits. Williams' technique inherently gives a worst-case lower bound, and until now, no average-case version of his result was known." (p.1, abstract)

"A crucial step in the above proof is to use the assumption that NEXP is in poly-size ACC⁰ to get succinct witnesses for NEXP languages. This step simply does not work if our asssumption [sic] is that NEXP is in poly-size ACC⁰ on average rather than in the worst case, and the proof fails completely. It seems difficult to adapt the algorithmic method to get an average-case lower bound, so we try a different approach." (p.2)

"hardness amplification typically requires that the class of circuits against which we are performing amplification can compute the Majority function [20]. ... we do not believe that poly-size ACC⁰ circuits can compute Majority." (p.2)

COS18 do **not** run the algorithmic method in the average case. They start from Williams' worst-case bound for (NE ∩ coNE)/1, apply local list-decodable codes to get 1/2 + 1/log^{ω(1)} n hardness, and eliminate the advice bit. Their Theorem 1 gives a language in NEXP that no poly-size ACC⁰ family solves on more than 1/2 + ε(n) of inputs.

**Lijie Chen (2019), again, on the same point:**

"it only proves a worst-case lower bound, while previous lower bounds and their subsequent extensions often also worked in the average-case; and it seems hard to adapt the algorithmic approach to prove an average-case lower bound."

"As already explained by [COS18], we cannot apply the easy witness lemma even if we start from the much stronger assumption that NEXP can be (1−δ)-approximated by ACC⁰: the proofs of both the original and the new easy-witness lemma [IKW02, MW18] completely break when we only have the approximability assumption."

"... our results imply a weaker version of the average-case easy-witness lemma, which only holds for unary languages. This weaker lemma can still be used to contradict the non-deterministic time hierarchy theorem for unary languages [Zák83]."

### W3 - the SAT/CAPP shape and the hierarchy ground

**Ryan Williams, "Almost-Everywhere Circuit Lower Bounds from Circuit-Analysis Algorithms" (slides; "all heavy-lifting done by Xin Lyu and Lijie Chen").**

"Det. algorithm for some ε > 0: #Circuit SAT in O(2^{n−n^ε}) time with n inputs and 2^{n^ε} gates / #Formula SAT in O(2^{n−n^ε}) time / #C-SAT in O(2^{n−n^ε}) time / C-CAPP in O(2^{n−n^ε})" ⇒ "NTIME[n^{polylog n}] can't be (1/2 + 1/poly)-approximated in P/poly / Inapproximability in NC¹ / Inapproximability in C/poly" (citing R.Chen-Oliveira-Santhanam '18, Chen-W '19, Chen '19, Chen-Ren '20).

"Why does the algorithmic approach only get infinitely-often lower bounds? Prior work relies on other lower bounds such as the nondeterministic time hierarchy theorem or MA/1 circuit lower bounds, and neither results are known to hold almost-everywhere."

This is the sharpest statement of the structural break: the diagonal ground is the hierarchy theorem, and the average-case proof must keep that ground alive under an approximation assumption - which is why Chen needs a unary-language version of the easy-witness lemma.

### W4 - where the average-case line now stands for ACC

**Lijie Chen, "New Lower Bounds and Derandomization for ACC, and a Derandomization-Centric View on the Algorithmic Method", ITCS 2023, LIPIcs 251, 34:1-34:15.**

"A line of recent work [11, 10, 6, 8] generalized the algorithmic approach to the average-case setting, culminating in the result that NQP cannot be (1/2 + 1/poly(n))-approximated by poly(n)-size ACC⁰ circuits [8]."

"Combining with a win-win argument based on randomized encodings from [Chen and Ren, STOC 2020], we also prove that NTIMEGUESS[2^{polylog(n)}, n^{ω(1)}] cannot be 1/2 + 1/poly(n)-approximated by poly(n)-size ACC⁰ circuits, improving the recent strongly average-case lower bounds for NQP against ACC⁰ by [Chen and Ren, STOC 2020]."

"Assuming that the desired lower bound is false (e.g., NQP ⊆ ACC⁰ or NQP is average-case easy for ACC⁰), [6] gave a derandomization of a certain sub-class of MA into NQP. ... [6] then proved that this sub-class of MA contains a language that is hard against ACC⁰, and its hardness is retained after the aforementioned derandomization into NQP."

So the average-case method, in its current derivation-centric form, is: assume average-case easiness → derandomise an MA subclass into NQP → the subclass contains a language hard against C → hardness survives → contradiction. This is a genuinely average-case use of the algorithmic exchange, for ACC⁰-type classes.

### W5 - OWF is an average-case *meta-complexity* statement, not a generic average-case circuit bound

**Rahul Ilango, Hanlin Ren, Rahul Santhanam, "Robustness of Average-Case Meta-Complexity via Pseudorandomness", STOC 2022, p.1575-.**

"Theorem 1.1 (Informal version of Theorem 2.1). One-way functions exist if and only if there is a 'locally samplable' distribution on truth tables on which 'approximating' circuit complexity is intractable."

"we show that the average-case hardness of deciding k-SAT or Clique on any samplable distribution of high enough entropy implies the existence of one-way functions." (abstract)

"Question 1 has been the focus of much work since the seminal paper of Kabanets and Cai [32], who build on the Natural Proofs framework [51] to show that MCSP is hard if one-way functions exist."

Two things follow. First, OWF is exactly an average-case hardness statement - but about a *specific* meta-complexity problem (approximating circuit complexity / MKtP / MCSP), not about an arbitrary NP language. Second, a decision hardness statement and a one-wayness statement are logically separate objects: the OWF characterisation is a search-side, meta-complexity equivalence, while the algorithmic method's output is a decision-side correlation bound for a language obtained by diagonalisation. Note also that OWF ⇒ MCSP is hard (Kabanets-Cai), so a lower bound for a *different* language does not stand in for it.

---

## TRIANGULATE

Figures' verdict first, then the world.

1. **The average-case algorithmic method exists for classes with average-case circuit-analysis algorithms.** Figures: Fig 6 :32 (instrument improved from one already returning something), Fig 6 :49-50 (distribute the search), Fig 9 :60 (filter vs verdict). World: W1 (Chen 2019 Thm 1.2), W4 (Chen ITCS 2023), W2 (COS18 for NEXP). → **Triangulated.** The method *does* run in the average case; it is not a dead direction.

2. **It does not run for general circuits, because the average-case algorithm is the same missing instrument.** Figures: Fig 6 :35 (no edge to extend from), Fig 8 :40-43 (underivable vs unreachable), Fig 7 :37-39 (h²). World: W1 (the C = P/poly instance of Thm 1.2 needs a general-circuit Gap-UNSAT algorithm), W3 (the #SAT/CAPP row says the same). → **Triangulated.** The mint is named and open; the method's reach is the class that has an algorithm.

3. **The average-case proof is harder because the easy-witness lemma and the hierarchy ground are worst-case objects.** Figures: Fig 3 :17-18 and :22-23 (a step whose input never arrives), Fig 9 :17-20 (the witness is imported). World: W2 (COS18: the succinct-witness step "fails completely" under approximability; hardness amplification needs Majority), W2 again (Chen: unary average-case easy-witness lemma contradicts the *unary* hierarchy), W3 (hierarchy theorem not known almost-everywhere). → **Triangulated.** The break is named: it is not one lemma but the whole worst-case scaffolding.

4. **The distribution is the anchor and must be unauthored.** Figures: Fig 2 :29, :33 (anchor must not update), Fig 10 :73-79 (pool unauthored first). World: W2 and W1 use the uniform distribution; W5's characterisation quantifies over samplable distributions. → **Triangulated.** A prover-chosen distribution would be an authored room; uniform is everyone who qualifies.

5. **The method yields an average-case circuit bound, not a OWF statement.** Figures: Fig 1 :28 (averaging loses where to look), Fig 1 :20 (global reading with one live slot is legal, not inert), Fig 9 :60 (filter, not verdict), Fig 3 :17-18 (not reached). World: W5 (OWF ⟺ average-case hardness of a meta-complexity problem), W1 (the conclusion is NQP not approximable by C - a decision statement), W4 (the whole average-case line is about approximation by C, not about inversion). → **Triangulated on the negative.** The figure predicted the gap (the average cannot say where), and the world names it (OWF is a search-side meta-complexity equivalence, not a decision correlation bound).

6. **The PRG / derandomisation corollaries are not independent confirmation.** Figures: Fig 2 :40 (shared evidence pool), Fig 6 :53-54 (one searcher wearing many names). World: W4 (lower bound ⇄ derandomisation is the same exchange read twice), W3 (CAPP row). → **Triangulated.** They are one pool.

7. **Almost-everywhere vs infinitely-often is an open reading, not a property of the method.** Figures: Fig 3 :18 ("a reading, never a property of the chain"). World: W3 ("neither results are known to hold almost-everywhere"). → **Corroborated; kept as a gap.**

8. **Underivable vs unreachable for general Gap-UNSAT: undecided.** Fig 8 :40-43 says the two issue different instructions; nothing decides which. World: silent - no algorithm, no impossibility. → **Kept as a gap.**

---

## THE LEGO LIST (recursively narrowed)

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | the circuit class C (the reach) | HELD as parameter; each class is an IMPORT | Fig 6 :22, :26 |
| L2 | an average-case circuit-analysis algorithm A_avg for C (#SAT / CAPP / Gap-UNSAT) | HELD for ACC⁰, ACC⁰∘THR [W1, W4]; **OWED (the mint)** for general circuits / P/poly | Fig 6 :32-35; Fig 8 :40-43 |
| L3 | an unauthored distribution D | HELD (uniform, or a sampler fixed in advance) | Fig 2 :29, :33; Fig 10 :73-79 |
| L4 | NQP not (1/2 + 1/poly)-approximable by C | HELD for ACC⁰, ACC⁰∘THR [W1, W4] | Fig 9 :60, :17 |
| L5 | NEXP not 1/2 + 1/log^{ω(1)} n approximable by ACC⁰ | HELD [W2] (via worst case + amplification, not the direct method) | Fig 9 :17 |
| L6 | the average-case easy-witness lemma | HELD only for unary languages [W2]; **OWED** in general | Fig 3 :17-18, :22-23 |
| L7 | NQP not approximable by P/poly | OWED; cost is L2 for general circuits | Fig 6 :35; Fig 7 :37-39 |
| L8 | a OWF-related lower bound (average-case hardness of MKtP/MCSP against P/poly) | **UNREACHABLE under the current reading** (different object; reading named: Fig 1 :28, Fig 9 :18-20, Fig 3 :17-18) | Fig 1 :28; Fig 9 :18-20 |
| L9 | the exchange rate between #SAT actions and approximation bits | OWED | Fig 12 :125-130 |
| L10 | underivable-in-principle vs unreachable-at-budget for general Gap-UNSAT | OWED (undecided) | Fig 8 :40-43 |
| L11 | almost-everywhere vs infinitely-often | OWED | Fig 3 :18 |
| L12 | PRG / derandomisation corollaries | HELD for AC⁰[6] and related classes; same evidence pool as L4 | Fig 2 :40; Fig 6 :53-54 |
| L13 | the near-maximum S₂E relativising bound | not the method; an IMPORT candidate from another frame | Fig 8 :45-46 |

**One sentence.** The average-case algorithmic method is a legal, non-relativising exchange that has already bought average-case lower bounds for ACC⁰ and ACC⁰∘THR - NQP is not (1/2 + 1/poly)-approximable by them (L4) - by replacing SAT with approximate counting and the hierarchy ground with a unary-language version of it (L6); to reach P/poly it must mint a nontrivial Gap-UNSAT/#SAT algorithm for general circuits (L2), which is the same missing instrument as the worst-case room, and even then its output would be a decision correlation bound (L7), not the average-case meta-complexity hardness that characterises OWF (L8).

---

## VERDICT (from the figures)

**The algorithmic method does run in the average case, and it has already produced average-case circuit lower bounds - but only for classes that have average-case circuit-analysis algorithms, and nothing it produces touches OWF.**

- **HELD.** The average-case extension is real: NQP is not (1/2 + 1/poly)-approximable by ACC⁰ (Chen 2019, Chen-Ren 2020, Chen ITCS 2023), and NEXP is not 1/2 + 1/log^{ω(1)} n approximable by ACC⁰ (COS18). The fear in COS18 that "it seems difficult to adapt the algorithmic method" was correct about the *NEXP* route and was overcome by switching the target to NQP and using Gap-UNSAT/CAPP plus a unary average-case easy-witness lemma. The Tether reading: the average is a legal filter over an unauthored pool (Fig 1 :20, Fig 6 :50), not a per-instance witness (Fig 1 :28).

- **OWED.** The general-circuit average-case algorithm (Gap-UNSAT/#SAT/CAPP at 2^{n−n^ε} for 2^{n^ε} gates). It is the named mint, it is the same instrument edge the worst-case room lacked, and it is not in hand. If it were had, the conclusion would be NQP not approximable by P/poly (Chen 2019 Thm 1.2); since NP ⊆ NQP, that conclusion entails NP ⊄ P/poly - the entailment is reported, not claimed, and its hypothesis is unproved. Also OWED: the exchange rate (L9), the underivable/unreachable classification (L10), almost-everywhere (L11).

- **UNREACHABLE under the current reading.** A OWF-related lower bound from this method. The reason is not a missing lemma but a different object. OWF is characterised by average-case hardness of a meta-complexity problem (approximating circuit complexity on a locally samplable distribution) [W5]. The algorithmic method yields a decision correlation bound for a language obtained by diagonalising against the hierarchy theorem. The first is a search-side statement about a specific problem; the second is a decision-side statement about a different one. The Tether said this first: Fig 1 :28 "a system that averages across objects has thrown away the only signal that says where to look" - an average-case circuit bound says how much, never where, and OWF needs a per-instance inversion witness. This is a limit, not a step: Fig 6 :37 "It tells a question that nothing could ever answer apart from one that is merely hard. It is not a rule about theory."

- **Cost if wrong.** The effort of climbing a chain whose root import (general Gap-UNSAT) may not exist; Fig 6 :24 "A wrong atom costs more than starting from primitives." Fig 7 :37-39: if h² = 0 the chain runs in place.
- **Undoable.** Yes. Every leg is priced and separable, and nothing here is banked as proved. The average-case lower bounds are theorems; the approach's extension and the OWF connection are not.
- **Reversed by** any one of: (a) an exhibited 2^{n−n^ε} Gap-UNSAT (or #SAT/CAPP) algorithm for general circuits - fills L2, and L7 follows; (b) an average-case easy-witness lemma without the unary restriction - removes L6; (c) a proof that average-case hardness of MKtP/MCSP follows from an average-case circuit bound for NQP - would bridge L7 to L8 and touch OWF; (d) a hierarchy theorem that holds almost everywhere - fills L11; (e) a refutation of the OWF meta-complexity characterisation - would change what OWF means. None is in hand.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line).

World (full texts read, extracted from the opened PDFs):
- R. Chen, I. C. Oliveira, R. Santhanam, "An Average-Case Lower Bound against ACC⁰", ECCC TR17-173, 2017, https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/COS18.pdf
- L. Chen, "Non-deterministic Quasi-Polynomial Time is Average-case Hard for ACC Circuits", ECCC TR19-031, 2019, https://eccc.weizmann.ac.il/report/2019/031/
- L. Chen, "New Lower Bounds and Derandomization for ACC, and a Derandomization-Centric View on the Algorithmic Method", ITCS 2023, LIPIcs 251, 34:1-34:15, https://doi.org/10.4230/LIPIcs.ITCS.2023.34
- R. Williams, "Almost-Everywhere Circuit Lower Bounds from Circuit-Analysis Algorithms" (slides; heavy lifting by X. Lyu and L. Chen), https://chen-lijie.github.io/documents/Ryan-slides-ae-lowerbound.pdf
- R. Ilango, H. Ren, R. Santhanam, "Robustness of Average-Case Meta-Complexity via Pseudorandomness", STOC 2022, pp.1575-, https://doi.org/10.1145/3519935.3520051

Internal (not a world source): `PvNP-Lean/papers/loop_algorithmic_method.md` (the worst-case room).

Not opened, named plainly: Murray-Williams 2018/2020, Chen-Ren STOC 2020, Hoza CCC 2024, Golovnev-Kulikov-Smal-Tamaki MFCS 2016, Liu-Pass 2020, Hirahara FOCS 2020 - mentioned above only where an opened source names them; no content of theirs is quoted.
