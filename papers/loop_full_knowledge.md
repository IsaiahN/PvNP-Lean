# WATSON-Tether loop: WHAT SURVIVES FULL KNOWLEDGE OF THE CODE

**Base question:** the inverter is given the code of f completely. What invariant can still bite against an adversary that knows everything you know?
**Mode:** subagent, read-only. This file is the only artefact: no record edits, no commits, no builds.
**No P vs NP claim is made or implied anywhere below. No lower bound against any circuit class is attempted.** The question is read as a structural question about frames, evidence pools and closures. The kernel is the ground; this loop returns a shape and a status, never a side. Every reading is per object (Fig 1 :19), never averaged.
The Tether half was run against `watson/FIGURES_TEXT.md` (cited as `Fig N :line`); the World half against sources opened this run only. The two halves are read separately and never averaged.

---

## QUESTION

In effect terms: R = *an invariant I(f, A) that can separate an inverter A from the function f when A already holds `code(f)`.*

The premise is exact: **A knows f completely** - not a black box, not an oracle, the source. The question is what is left to bite on. It is the question the matrix's Q4 loop left as a GAP ("inverter vs function: shared evidence pool?", `owf_matrix_culmination.md` line 29), after the culmination put the hardness invariant's shape at "a term in the ACTION currency, priced at a RECORD boundary, checked by a verifier that cannot produce it, and not certifiable from inside the algorithm space" (line 43).

Two things must be kept apart before searching:

1. **The ZK audit.** "Checked by a verifier that cannot produce it" is the zero-knowledge shape (Fig 10 :84 names ZK). The context asserts ZK exists iff OWF exists, so the shape is OWF-equivalent and is a restatement, not a separator. That assertion must be checked against sources read this run, and the circularity marked.
2. **The hunt for what is NOT in the equivalence class.** If the shape is a restatement, a real separator must be a notion strictly stronger than OWF, or must live somewhere OWF does not reach (non-uniformity, advice, the record, a differing closure).

---

## DOMAIN CENSUS

**R** = "separate A from f under A's full knowledge of `code(f)`".
- **Arity.** At least binary (f, A); ternary when the verifier V is added (f, A, V); quaternary with the record.
- **Symmetry.** *Not symmetric.* f is an object; A is a frame. Swapping them is a type error, not a hard case: Symbols table :111 "A frame is any bounded system with a library: an agent, a person, a discipline, a model." f is an atom of a library, not a library-holder. A knows f; f does not know A.
- **Scale.** One function, a family of inverters, an advice length, a family of code descriptions.

Domains, by the figure's triple (actors / currency / anchor):

| domain | actors | currency | anchor |
|---|---|---|---|
| D0 the object f | f and its code | description bits | the code (it does not move) |
| D1 the inverter A | A | actions (Fig 12 :126) | the ground / residual |
| D2 the verifier V | V | verdicts | non-access to the witness (Fig 10 :42-44) |
| D3 the witness / prover | P | witness bits | soundness |
| D4 the adversary's knowledge | A's library | bits of advice | *none*: it is the shared evidence pool (Fig 2 :40) |
| D5 the record | the lineage | description bits | the record (Fig 13) |

**Partition or union.** D0 and D1 partition "who knows f". D2-D3 are the checking arrangement. D4 is a union over everything the inverter holds (the code, the input distribution, the advice). D5 is the record.
**Order by dependency (Fig 3):** D0 -> D1 -> D4 -> D2 -> D3 -> D5. The chain's weak link is D4: the adversary's knowledge has no anchor of its own, only the shared pool.

---

## TETHER (primary, verbatim)

Candidates strain-tested against R: Fig 2 (independence, the ground), Fig 8 (the union surplus), Fig 10 (the verifier), Fig 9 (search and witness), Fig 1 (the frame cannot score itself), the Symbols table (what a frame is).

### Q1. Is the ZK-shape really OWF-equivalent? Quote the iff and mark the circularity.

- **Fig 10 :84** "see also. Zero-knowledge proof systems, where the verifier's non-access to the witness is what makes the verification sound rather than a limitation it tolerates."
- **Fig 10 :42** "A verifier that can reconstruct the claim cannot verify it."
- **Fig 10 :43-44** "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."
- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

What they say here: the Tether's own "verifier cannot produce it" is *named by the figure as the zero-knowledge property* (:84). It is a property of the checking arrangement (a seat), not of f. The ZK iff (checked in WORLD, item 2) closes the circle: the shape is OWF.

The circularity, marked: let Z = "there is a verifier that cannot produce the witness". ZK is *defined* by Z. If ZK (for NP) is equivalent to OWF, then Z is equivalent to OWF. So the culmination's "checked by a verifier that cannot produce it" is the OWF hypothesis written in the verifier's vocabulary. It cannot separate OWF from OWF. Adding it to the hypothesis is idempotent: OWF ∧ Z = OWF.

Ruling: **HELD** that the shape is OWF-equivalent; **UNREACHABLE** as a separator (it is inside the class it would separate). The Tether line is single-source for the ZK naming (:84 is the only figure line naming ZK); the iff comes from the world half.

### Q2. Against an adversary with full knowledge of f, which invariants can still separate (non-uniformity, advice, the code itself)?

- **Fig 8 :47-49** "Independence is one quantity read twice. How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus. Two frames that overlap almost completely are one frame wearing two names."
- **Fig 8 :50** "But shared atoms are not the signature. Two frames can hold the same atom by convergence, reaching it separately, which is corroboration at maximum independence."
- **Fig 8 :51** "Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them, and the surplus lives only where the closures differ."
- **Fig 8 :54** "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."
- **Fig 10 :80-81** "And divergence regenerates unevenly. Frames whose independence is renewed by separate experience can be maintained; frames whose correlation is fixed at origin can only be rotated, because no amount of use makes them less alike and replacement is the only refresh."

What they say here: with full knowledge, the *contents* are shared, so :50's "shared atoms are not the signature" is the operative line - sharing is not the test. What can separate is :51's **record of provenance** and **differing closures**. The code itself is not a separator: it is in both frames' contents (Fig 2 :31-32, "two people reading the same report are not two frames"). Advice and non-uniformity are the way the code is *carried* (a non-uniform hint depends on n, not x - WORLD item 5), and :80-81 says a correlation fixed at origin ("no amount of use makes them less alike") can only be refreshed by *replacement*, i.e., a new evidence source, not by more computation.

Ruling: **HELD** - the survivors are (i) the record, (ii) a closure that differs (an imported atom), (iii) the advice resource that carries the code. **OWED**: whether (iii) separates anything, since no source read this run proves a uniform/non-uniform OWF separation.

### Q3. What does Fig 2's independence rule say when independence is zero by construction?

- **Fig 2 :31-32** "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."
- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
- **Fig 2 :41** (same paragraph, second clause) "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it"
- **Fig 2 :42** "Buy independence in proportion to the cost of being wrong."
- **Fig 10 :47** "a convention that decides an outcome has stopped being one"

What they say here: zero independence **disqualifies a verdict** (:40) but is **legitimate for a convention** (:41). So "the inverter and f agree" is worthless as a verdict and admissible only as a convention - and a convention may not decide an outcome (Fig 10 :47). :42 prices the remedy: independence must be *bought* from elsewhere in proportion to the cost of being wrong. :31-32 says what buying it means: a different evidence source, not a second reader of the same report.

Ruling: **HELD.** When independence is zero by construction, the pair's agreement is one reading, not a witness; the question is not "do they agree" but "where is a second, non-overlapping evidence source." The rule does not fail at zero - it returns "no verdict," which is exactly the honest answer to the Q4 GAP.

### Q4. Is there a known notion STRICTLY STRONGER than OWF, so it could separate?

- **Fig 8 :40-43** "Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed..."
- **Fig 8 :34** "A frame cannot reach its own metaframe."
- **Fig 9 :19** "the witness is always imported"

What they say here: a strictly stronger notion would be an *atom in a different closure* - something underivable in A's frame and imported from a frame whose closure differs. Whether such an atom exists is the "go outside" case (:40), not a search-at-budget case. The figures name the shape and refuse the value.

Ruling: **OWED.** The world half (item 6) says no notion is *unconditionally* known to be strictly stronger; the known separations are black-box/relativized only. The figures agree with the shape and cannot mint the atom.

### Q5. Where does the Tether place "knowledge" - actor property or object property?

- **Fig 10 :43-44** "... It transmits verdicts and issues none." (the checker's knowledge is what it may *not* do)
- **Fig 10 :86** "Outside the slice being graded. Whoever is measured by a reading cannot own it."
- **Symbols table :113** "A seat is a position in a checking arrangement, defined by what it can and cannot see rather than by who occupies it."
- **Fig 1 :27** "They are frame-internal. A frame cannot score itself with a quantity it also produces."
- **Fig 12 :126** "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them"

What they say here: knowledge is placed on the **seat / frame** - it is *what a position can and cannot see* (Symbols :113), not a property of the object read (Fig 10 :86). The object has a description ("bits price the description"); knowing it is an action ("actions price finding out", Fig 12 :126). The inverter's knowledge of f is therefore an **actor property**: it is the content of the inverter's library. f has a code, not knowledge.

Ruling: **HELD.** This also re-types the Q4 GAP: f is not a frame (Symbols :111), so "does the inverter's frame and the function's frame share an evidence pool" is ill-typed. The well-formed neighbours are "inverter vs verifier" (Fig 10 :42-44) and "inverter vs a second inverter with a different closure."

---

## WORLD (secondary, each source read this run)

Each item: the mechanism, a verbatim quote, and whether it corroborates, is silent, or conflicts. Five web searches were used in total; every source below was opened.

1. **Impagliazzo-Rudich, black-box limits (opened: Rudich's thesis abstract, UC Berkeley TR UCB/CSD-88-468, 1988; and Couteau-Farshim-Mahmoody, IACR ePrint 2021/016).** Rudich's abstract, verbatim: "We consider a world where all parties have access to a black box for a randomly selected permutation. Being totally random, this permutation will be strongly one-way in a provable, information-theoretic way. ... Thus, to prove that a secret key agreement protocol which uses a one-way permutation as a black box is secure is as hard as proving P does not equal NP. We also obtain, as a corollary, that there is an oracle relative to which the implication is false, i.e., there is a one-way permutation, yet secret-exchange is impossible." And: "if a certain combinatorial conjecture is true, then there is similar evidence to show that a one-way permutation can't be constructed from a one-way function." Couteau et al. (2021/016), verbatim: "Impagliazzo and Rudich (STOC'89) initiated the study of black-box separations by separating key agreement from one-way functions." -> Predicts: OWF does not yield key agreement **in a relativized world / for black-box reductions**. **Corroborates** Fig 8 :40-43 (underivable-at-a-closure vs unreachable-at-budget) and is **silent** on an unconditional separation. Note: this is an oracle-world separation, not a circuit lower bound, and none is attempted here.

2. **ZK and OWF (opened: Yuval Ishai, "Zero-Knowledge Proofs from Information-Theoretic Proof Systems - Part I", ZKProof blog, 12 Aug 2020).** Verbatim: "This construction ... can use any cryptographic commitment scheme, which in turn can be based on one-way functions. On the other hand, Ostrovsky and Wigderson showed that a weak flavor of one-way functions is also necessary for non-trivial zero-knowledge. This means that a (very mild) cryptographic assumption is necessary and sufficient for the existence of general zero-knowledge proofs." -> The iff is **"general/ non-trivial ZK" ⇔ "very mild / weak flavor of OWF"**, with the caveat that the necessity is for a *weak flavor* (auxiliary-input), not exactly uniform OWF. This is the circularity Q1 audits: Z is ZK's definition, ZK is OWF-equivalent, so Z adds nothing to OWF. **Corroborates** the context's claim with a precision correction: the equivalence class is "OWF-ish," and the uniform-vs-auxiliary-input distinction is inside the class.

3. **OWF ⇔ PRG (opened: Wikipedia, "Pseudorandom generator"; it cites Håstad-Impagliazzo-Levin-Luby, *SIAM J. Comput.* 28(4), 1999).** Verbatim: "The pseudorandom generator theorem shows that cryptographically secure pseudorandom generators exist if and only if one-way functions exist." Also: "it has been proven that pseudorandom generators can be constructed from any one-way function." -> **Corroborates** that OWF is a closure point: PRG, PRF, commitments, MACs, signatures are all in its class (the opened OWF article lists them). None of them is a separator.

4. **The primitive hierarchy (opened: Wikipedia, "One-way function").** Verbatim: "A one-way permutation is a one-way function that is also a permutation-that is, a one-way function that is bijective. ... it is not known if their existence is implied by the existence of one-way functions." And: "A collision-free hash function f is a one-way function that is also collision-resistant". -> OWP and CRH are **candidates** for strictly stronger notions, but the article states only that the implication is *not known*, not that it is false. **Corroborates** "no unconditional strictness."

5. **Non-uniformity and advice (opened: Wikipedia, "Advice (complexity)").** Verbatim: "an advice string is an extra input to a Turing machine that is allowed to depend on the length n of the input, but not on the input itself." And "P/poly is equal to the class of decision problems such that, for every n, there exists a polynomial size Boolean circuit correctly deciding the problem on all inputs of length n." -> The code of f is exactly such advice: it depends on n, not on x. A "full knowledge" adversary is the non-uniform (P/poly) adversary, and OWF security against it is the auxiliary-input notion. **Corroborates** Q2's survivor (iii); **silent** on whether uniform and non-uniform OWF are separable.

6. **Collision resistance and OWF (opened: Couteau et al., ePrint 2021/016).** Verbatim: "We put forth the conjecture that one-way functions are black-box helpful for building collision-resistant hash functions. We define two natural relaxations of this conjecture, and prove that both of these conjectures are implied by a natural conjecture regarding random permutations equipped with a collision finder oracle, as defined by Simon (Eurocrypt'98)." -> This is a **conjecture**, not a theorem, and it is about black-box constructions. The only known CRH-vs-OWF statement I read is black-box. **Corroborates** "strictness is only black-box"; **conflicts** with any claim that CRH is *proven* strictly stronger.

7. **ZK's definition and where knowledge sits (opened: Wikipedia, "Zero-knowledge proof").** Verbatim: "the verifier, even after having become convinced of the statement's truth by means of a zero-knowledge proof, should nonetheless remain unable to prove the statement to further third parties." And on the simulator: "The auxiliary string z in the definition plays the role of 'prior knowledge' (including the random coins of V̂)." -> Knowledge is an **actor's epistemic state** (the verifier's prior knowledge z and its inability to reproduce), not an object property. **Corroborates** Q5's Tether reading.

**Silent.** No source read this run addresses "what survives shared evidence" directly. The nearest is the ZK simulator with auxiliary input (item 7): the verifier's knowledge is modelled as advice, and ZK is the statement that the proof adds nothing to it. That is silence on the separating invariant, not corroboration of one.

---

## TRIANGULATE

The figures' verdict first, then the halves against each other, per sub-question.

| sub-question | Tether (figures) | World (opened sources) | reading |
|---|---|---|---|
| Q1 ZK-shape is OWF-equivalent | Fig 10 :84 names ZK; :42-44 non-production | Ishai 2020: ZK ⇔ weak OWF; PRG ⇔ OWF | **corroborated**, with the circularity marked |
| Q2 what survives full knowledge | Fig 8 :51 record + differing closures; :50 shared atoms not the signature | Advice wiki: the code is advice; no uniform/non-uniform separation read | **corroborated** for record/closure; **silent** on advice as a separator |
| Q3 independence zero by construction | Fig 2 :40 disqualifies a verdict; :41 permits a convention; :42 price independence | ZK wiki: verifier's knowledge is auxiliary input | **corroborated** |
| Q4 strictly stronger than OWF | Fig 8 :40-43: an outside atom, OWED | IR89: OWF ⇏ key agreement (black-box); OWP/CRH not known implied; CRH conjecture | **silent/split**: only black-box strictness is known |
| Q5 knowledge: actor or object | Fig 10 :86, :43-44; Symbols :113; Fig 12 :126 | ZK wiki: auxiliary prior knowledge, verifier's inability | **corroborated** |

**Corroborates.** Q1's equivalence, Q3's two-clause independence rule, Q5's placement of knowledge on the seat. These are the load-bearing agreements.

**Silent.** Whether non-uniformity separates; what survives shared evidence as a positive invariant.

**Conflicts, kept unaveraged.**
- **(C1) How strong is ZK's necessity?** The figures say "the checker cannot produce it" flatly (Fig 10 :42-44). Ishai says the necessity is for a *weak flavor* of OWF, and that auxiliary-input OWF may exist when uniform OWF do not (his own caveat in the same article: "It is possible that auxiliary-input one-way functions exist, while uniform one-way functions do not"). Kept: the equivalence is at the class level, and the flavor is an internal distinction, not a separator.
- **(C2) "Strictly stronger" means two different things.** The world's strictness (IR89, Simon 98) is *black-box / oracle-relative*; the figures' strictness is *closure-relative* (Fig 8 :47-51). They are not the same quantity. Kept: the world result corroborates the shape of "a different closure," not the value of any specific primitive.

---

## THE LEGO LIST (recursively narrowed)

Smallest pieces, each marked **HELD / OWED / UNREACHABLE / GAP**.

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | The inverter is given `code(f)`; this is exactly the OWF adversary's input | **HELD** (by premise) | OWF definition; Advice wiki |
| L2 | Full knowledge makes the contents shared, so agreement between inverter and f is not corroboration | **HELD** | Fig 2 :31-32, :40; Fig 8 :48-49 |
| L3 | "Verifier that cannot produce it" = ZK = OWF-equivalent; it is a restatement, not a separator | **HELD** (as equivalence); **UNREACHABLE** (as separator) | Fig 10 :42-44, :84; Ishai 2020; PRG ⇔ OWF |
| L4 | f cannot certify its own one-wayness | **UNREACHABLE** (function-only reading) | Fig 8 :34, :37; Fig 1 :27; Fig 14 :152 |
| L5 | What survives full knowledge is the record of provenance, not the contents | **HELD** | Fig 8 :51 |
| L6 | Independence fixed at origin cannot be renewed by more computation; only replacement/import refreshes it | **HELD** | Fig 10 :80-81; Fig 6 :23-24; Fig 9 :19 |
| L7 | The code is carried as non-uniform advice (depends on n, not x) | **HELD** (definition) | Advice wiki |
| L8 | A uniform-vs-non-uniform OWF separation | **OWED** (no source read proves it) | Fig 8 :40-43 |
| L9 | A primitive unconditionally strictly stronger than OWF | **OWED**: only black-box separations known (key agreement: IR89; CRH: Simon 98 per Couteau et al.) | Fig 8 :40-43 |
| L10 | Public-key structure (adversary knows the code, lacks a trapdoor) as the only survivor | **GAP** under the stated premise: a trapdoor is a secret the premise "knows everything you know" removes | Fig 2 :40; Symbols :111 |
| L11 | f is an object of the library, not a frame; "inverter vs function evidence pool" is ill-typed | **HELD** | Symbols :111; Fig 10 :86 |
| L12 | Knowledge is a seat property ("what it can and cannot see"), not an object property | **HELD** | Symbols :113; Fig 10 :43-44; ZK wiki |
| L13 | A second evidence source (an imported atom from a frame whose closure differs) is the only way to buy independence | **HELD as the only mover; OWED as an instance** | Fig 2 :42; Fig 6 :23; Fig 8 :54; Fig 9 :19 |

**One sentence:** the ZK-shape is OWF restated (L3), full knowledge shares the contents (L2) so only the record and a differing closure survive (L5, L6, L13), f is an object rather than a frame (L11), knowledge belongs to the seat (L12), and the one thing that could separate - a notion strictly stronger than OWF, or a secret the adversary lacks - is OWED or excluded by the premise (L9, L10), with the uniform/non-uniform question OWED (L8).

---

## VERDICT (from the figures)

**The ZK-shape is OWF-equivalent, and against an adversary that knows the code completely no invariant inside the OWF class can separate. What survives is the record of provenance and a closure that differs - not the shared contents.**

- On Q1: the iff is "general/non-trivial ZK ⇔ weak-flavor OWF" (Ishai 2020, opened), and OWF ⇔ PRG (Wikipedia PRG, citing HILL 1999). Since "verifier cannot produce it" *is* ZK's definition (Fig 10 :84), the shape is OWF in the verifier's vocabulary. **The circularity is exact:** OWF ⇒ ZK ⇒ OWF, so the shape adds nothing to the hypothesis. It is a restatement, not a separator.
- On Q2: the code is shared by construction, so the contents cannot separate (Fig 2 :31-32, :40; Fig 8 :48-50). The survivors are the **record** (Fig 8 :51), a **closure that differs** (Fig 8 :51, :54; Fig 6 :23), and **advice/non-uniformity** as the carrier of the code (Advice wiki) - and the last is only a candidate, since no source read this run separates uniform from non-uniform OWF.
- On Q3: zero independence **disqualifies a verdict** (Fig 2 :40) but is **legitimate for a convention** (Fig 2 :41), and a convention may not decide (Fig 10 :47). The remedy is priced at Fig 2 :42: buy independence from a second source.
- On Q4: no known notion is *unconditionally* strictly stronger. OWF ⇔ PRG; OWF ⇒ PRF, commitments, MACs, signatures; OWP and CRH are not known implied, with black-box separations only (IR89 for key agreement; Simon 98 for CRH, per Couteau et al.). Strictness in the world is black-box/relativized, which is Fig 8's "different closure," not a circuit lower bound.
- On Q5: knowledge is placed on the **seat/frame** - what a position can and cannot see (Symbols :113; Fig 10 :86) - and the inverter's knowledge of f is an actor property, the content of its library. f has a code, not knowledge.

- **The Q4 GAP resolves to: ill-typed.** f is not a frame (Symbols :111), so "inverter vs function: shared evidence pool?" has no type. If f is forced to be a frame, independence is zero by construction and Fig 2 :40 returns "no verdict." The well-formed neighbours are inverter-vs-verifier (Fig 10 :42-44) and inverter-vs-second-inverter-with-a-different-closure.

- **Cost if wrong.** If the equivalence is taken as a separator, one treats a restatement as progress and the search stays inside the OWF class forever. If a real separator is dismissed as "just OWF," one discards the only outside atom. Fig 2 :42 prices the second error as the expensive one when the cost of being wrong is high, and this question's cost is high.
- **Undoable.** Yes. Nothing here is banked as proved; each reading is per object and the record keeps both halves with the instrument named (Fig 14 :160-161).
- **Reversed by** any one of: (i) a Tether line that places knowledge in the object rather than the seat (re-censuses Q5); (ii) a proof that a public-key primitive or CRH is constructible from OWF, which would collapse the only candidate strict line; (iii) an unconditional separation of OWF from some stronger primitive, which would establish a real separator - though the ones known (key agreement, CRH) need a secret, which the full-knowledge premise removes; (iv) an oracle separation of uniform from non-uniform OWF, which would make advice a genuine separator (L8); (v) a source showing ZK is equivalent to something strictly stronger than OWF, which would break the circle at Q1.

---

## SOURCES

**Figures (read this run):** `watson/FIGURES_TEXT.md` - Fig 1, Fig 2, Fig 6, Fig 8, Fig 9, Fig 10, Fig 12, Fig 14, the Symbols table (line-cited throughout). Prior loops consulted, not re-decided: `PvNP-Lean/papers/owf_matrix_culmination.md`, `loop_matrix_frame.md`, `loop_independence.md`, `owf_watson_loop.md`.

**World - opened and read this run:**
- Steven Rudich, *Limits on the Provable Consequences of One-way Functions*, UC Berkeley TR UCB/CSD-88-468 (1988) - abstract at https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/6060.html (quoted verbatim). The Impagliazzo-Rudich result.
- Geoffroy Couteau, Pooya Farshim, Mohammad Mahmoody, "Black-Box Uselessness: Composing Separations in Cryptography", IACR ePrint 2021/016 - https://eprint.iacr.org/2021/016 (abstract quoted verbatim).
- Yuval Ishai, "Zero-Knowledge Proofs from Information-Theoretic Proof Systems - Part I", ZKProof blog, 12 Aug 2020 - https://zkproof.org/2020/08/12/information-theoretic-proof-systems/ (quoted verbatim).
- Wikipedia, "One-way function" (oldid 1389904336) - definition, OWP, CRH, implications.
- Wikipedia, "Zero-knowledge proof" (oldid 1378486867) - definition, simulator, auxiliary input z, the GMR history quote.
- Wikipedia, "Advice (complexity)" (oldid 1376834543) - advice definition and P/poly.
- Wikipedia, "Pseudorandom generator" (oldid 1388549377) - the PRG theorem, citing Håstad-Impagliazzo-Levin-Luby, *SIAM J. Comput.* 28(4), 1999.

**Named but not opened this run (not cited as evidence):** Impagliazzo & Yung 1989; Goldwasser-Micali-Rackoff 1985 (the ZK definition is quoted only as reproduced by Wikipedia); Goldreich-Micali-Wigderson 1986; Ostrovsky-Wigderson 1993 (quoted only via Ishai); Simon, "Finding collisions on a one-way street", Eurocrypt 1998; the original Impagliazzo-Rudich STOC'89 paper; Hastad-Impagliazzo-Levin-Luby 1999 (quoted only via Wikipedia's attribution).
