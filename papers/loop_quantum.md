# Quantum computation's bearing on P vs NP and on one-way functions

A WATSON loop (recursive narrowing). Read-only: no builds, no record edits, no commits.

**No P = NP or P ≠ NP claim is made or implied anywhere below.** The deliverable is a shape: what the figures govern, what the world corroborates, and what stays open.

The Tether half was run against the figure text (`watson/FIGURES_TEXT.md`, cited `Fig N :line`); the World half against opened sources only. The two halves were read separately and nothing is averaged across them.

---

## QUESTION

Does quantum computation change what is known about **P vs NP**, and what does it do to **one-way functions (OWFs)**?

In effect terms, the two readings of one instrument:

- **The P vs NP reading.** The wall between "checkable in poly time" and "solvable in poly time". Does a quantum computer reach across it? The prior, which the world half is to test: no — BQP sits between P and PSPACE, factoring is in BQP but is not known NP-hard.
- **The OWF reading.** A function easy forward, hard back. Does the quantum instrument break the notion, break only some instances, or leave it standing with a stronger adversary? The prior: Shor breaks the factoring/discrete-log instances; "quantum OWF" is a separate notion; post-quantum cryptography is the same arrangement priced against a bigger adversary.

Both options lead somewhere different, so they are decided separately and never summed (Fig 12 :125-130, two currencies).

---

## DOMAIN CENSUS

**R** (the residual the question is about): a *reach* question, not a *state* question. Arity 3 — (a computation model, a target class or a target hardness, a proof/exhibit). Symmetry: classical and quantum are **two instruments over one web**, not two spellings of one frame (Fig 14 :5-8); they are not interchangeable, and their agreement is not evidence. Scale: one frame (complexity theory) plus the instruments it can hold, read against a ground that does not update.

One line per domain (actors / currency / anchor):

- **the computation model** / quantum or classical circuits, algorithms / time and space / the ground: a proven theorem, or the kernel.
- **the instrument** / what returns something at some resolution (Shor, Grover, MIP* provers) / problems made reachable / what it actually returns, not what it promises.
- **the wall (P vs NP)** / the classes P, NP, BQP, PSPACE / separations / *no nameable anchor* — no separator is held.
- **the OWF** / f, the inverter / description bits and actions / the hardness assumption (conjectural, so an OWED anchor).
- **the record** / what fell and what stayed after a refutation / the lineage / what the record never deletes.

**Partition or union.** This is a *union of two questions*, not one: the P-vs-NP reading is about a closure limit; the OWF reading is about a hardness currency. Fig 9 :54-59 says unbundle before searching. They share one instrument but not one residual.

**Order by dependency** (Fig 3): instrument → computation model → wall / OWF → record.

---

## TETHER (primary, verbatim)

### The instrument (quantum computation as such)

Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
→ An instrument changes **access**, not the world's primitives. Quantum computation is exactly this: a new way of reading/representing, not a new atom.

Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
→ Quantum speedups were built on classical algorithms already returning something (period-finding on the Fourier transform, search on the oracle). Shor is an improvement of an instrument, not a description dropped from nothing.

Fig 14 :5-8 "Every term reads the web as itself. Each reading is complete for one question and blind to what the other readings hold … The six instruments, what each reads the web as, and what each discards".
→ Quantum computation is one projection of the same web: complete for its question, blind to the others. It does not read the wall by being a second opinion; a second opinion from the same web is one evidence pool (Fig 2 :40-41).

Fig 6 :37-40 "It tells a question that nothing could ever answer apart from one that is merely hard. It is not a rule about theory … What is unavailable is a sensor for something that has never registered anywhere, at any resolution."
→ The instrument rule separates *could never answer* from *merely hard*. It does not license "hard, so unanswerable". A quantum instrument returning nothing on a problem is the *hard* case, not proof of absence.

**Ruling:** the instrument is **HELD** (it returns real readings), and its reach is **OWED**. It is not an import: it moves within the same closure.

### The wall (P vs NP)

Fig 6 :21 "MINT composes inside the closure and can never add an atom."
Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 13 :113-115 "the array is unbounded and the reach is not … The set is closed. The arrangements are not. That gap is why import exists."

→ Quantum computation is an arrangement *inside* the closure of poly-resource computation, not an atom added from outside. The world half shows BQP is contained in PSPACE, i.e. inside the same house as P and NP. So by Fig 6 :21-23 the wall does not move: a new instrument is not an import.

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."
→ This is Grover exactly: a quadratic speedup is *more of the space visited*, not a new closure. It is the figure's third reachability question, the one that "moves nothing".

Fig 8 :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
→ A quantum speedup is an unreachable-at-budget improvement. The separation is underivable-in-principle. The instrument answers the first and not the second.

Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
Fig 8 :34-37 "A frame cannot certify its own limit."
→ No quantum (or classical) instrument certifies the wall from inside.

**Ruling:** the wall is **UNREACHABLE by this instrument** as a separator; **OWED** otherwise. Nothing is held here. [triangulated: Fig 6, Fig 8, Fig 9, Fig 13]

### The complementarity (why quantum does not evade the lower-bound barrier)

Fig 14 :137-141 "a reader cheap to run and universal over the space / a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"
Fig 14 :145-146 "Partial complementarity theorems … named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."

→ The barrier that blocks classical lower bounds is a complementarity of *readings*, and a quantum instrument is still one reading. The world half (quantum natural proofs) corroborates: quantumness does not supply the missing co-occurrence. This is the figure's "partial instance", not a completion.

**Ruling:** a quantum shortcut to a lower bound is **OWED**; the complete statement is **UNREACHABLE from one instrument** by Fig 14's own reading. [single-source on the quantum reading; the barrier shape is triangulated with Fig 8]

### The OWF

Fig 12 :4-5 "Figures 5 and 6 say when a composition is worth having and where it may reach. Neither says what a composition is. A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
Fig 12 :95-96 "Two entries with an identical ingredient set are not variants of one thing. They are different things whose notation cannot tell them apart, and the difference is carried entirely by the bond."
→ An OWF is a *molecule*: the ingredients (f computable, f hard to invert) plus the bond (which hardness, against which adversary). Changing the adversary from PPT to QPT changes the **bond**, so it is a different substance, not a variant. That is why "quantum OWF" and "post-quantum OWF" are separate entries.

Fig 5 :53 "refuted: a term we hold is wrong; a term is owed that says so"
Fig 5 :54-55 "A term that refuses another pays the same bargain … What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach."
Fig 6 :41-46 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted … a term cannot cycle in and out, because the refusal never leaves the record".

→ This is Shor's effect, exactly. Factoring-based one-wayness does not leave the library; a refusal (the quantum algorithm) is added, and the *reach* of that candidate falls. Nothing is deleted. The OWF notion itself is untouched; a particular molecule loses its standing to be composed over as a hardness assumption.

Fig 12 :42-44 "the arrangement is priced or it is free" / "one bond type costs nothing; seven cost 2.8 bits each" / "→ the arrangement is priced or it is free"
Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds … Summing them into one figure is the error this names, not the fix for it."

→ Post-quantum cryptography is the same arrangement re-priced in the *actions* currency: the adversary's action budget is a quantum one, so the price rises, but the description has not changed. The two currencies must not be summed.

**Ruling:** the OWF **atom is HELD** (the arrangement exists); its **hardness is OWED** and must now survive a larger instrument. The factoring-based instance is **REFUTED** (reach fell, term not deleted). Quantum OWF is a **different molecule** (OWED as a separate claim).

### The record

Fig 13 :127-130 "That record is not documentation of the term. It is the term."
Fig 10 :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right."

**Ruling:** HELD as discipline, OWED as content.

### Tether summary

| Domain | State |
|---|---|
| the instrument | HELD; reach OWED |
| the wall (P vs NP) | UNREACHABLE by this instrument; OWED otherwise |
| quantum shortcut to a lower bound | OWED; complete statement unreachable from one reading |
| the OWF atom | HELD |
| OWF hardness | OWED (must be quantum-hard now) |
| factoring-based OWF | REFUTED (reach fell) |
| quantum OWF as a distinct molecule | OWED |
| the record | HELD as discipline |

---

## WORLD (secondary, opened sources only)

Each entry: the mechanism as the source states it, then whether it corroborates, is silent, or conflicts.

- **BQP's place in the hierarchy** (Bernstein-Vazirani, *SIAM J. Comput.* 26, 1997; Adleman-DeMarrais-Huang, 1997; Fortnow-Rogers 1998; as stated in Aaronson's *P = NP* survey, ECCC TR17-004, §5.5): "P ⊆ BPP ⊆ BQP ⊆ PP ⊆ P^#P ⊆ PSPACE." Read also in O'Donnell's CMU lecture 23 and Gharibian's Paderborn notes (§3.3, Theorem 3.23 `BQP ⊆ PSPACE`). → **Corroborates** the instrument-stays-inside reading: the quantum instrument is inside the same closure as P and NP.

- **Shor** (P. W. Shor, "Algorithms for Quantum Computation: Discrete Logarithms and Factoring", FOCS 1994; *SIAM J. Comput.* 26, 1997, arXiv:quant-ph/9508027): "Efficient randomized algorithms are given for these two problems on a hypothetical quantum computer. These algorithms take a number of steps polynomial in the input size." The paper's own abstract: "We thus give the first examples of quantum cryptanalysis." → **Corroborates** "a refutation adds a term; the reach falls": factoring/discrete-log one-wayness loses standing, nothing is deleted. It is a *reach* result for two structured problems, not a general inversion.

- **Grover and its optimality** (L. K. Grover, STOC 1996; C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, "Strengths and Weaknesses of Quantum Computing", *SIAM J. Comput.* 1997, arXiv:quant-ph/9701001; C. Zalka, *Phys. Rev. A* 60, 1999, arXiv:quant-ph/9711070; M. Boyer, G. Brassard, P. Høyer, A. Tapp, arXiv:quant-ph/9605034): BBBV: "relative to an oracle chosen uniformly at random, with probability 1, the class NP cannot be solved on a quantum Turing machine in time o(2^{n/2}) … The former bound is tight since recent work of Grover shows how to accept the class NP relative to any oracle on a quantum computer in time O(2^{n/2})." Zalka: "Grover's quantum searching algorithm gives the maximal possible probability of finding the desired element." → **Corroborates** Fig 6 :49 exactly: more of the space visited, the closure unchanged; the quadratic is optimal, so the instrument cannot add a new atom by searching harder.

- **MIP\* = RE** (Z. Ji, A. Natarajan, T. Vidick, J. Wright, H. Yuen, arXiv:2001.04383, STOC 2020 / *J. ACM* 2021 / v4 accepted to *Annals of Mathematics*; abstract read): "the class MIP* of languages that can be decided by a classical verifier interacting with multiple all-powerful quantum provers sharing entanglement is equal to the class RE of recursively enumerable languages … An immediate byproduct … is that there is an efficient reduction from the Halting Problem." Vidick's blog (Quantum Frontiers, 2020-01-30) and CACM (Nov 2021) read. → **A real growth of reach, at a different scale.** Entanglement between *all-powerful* provers moves a proof-verification class all the way to RE. This is the strongest counter-sign to "quantum changes little", and it is **kept as a conflict with the naive reading** that quantum is merely a modest speedup. But by Fig 10 :67-69 ("Different actors, a different currency, a different ground, and a lossy transform between") it does not transfer to P vs NP: the actors (all-powerful provers), the currency (interactive queries), and the anchor (a verifier's acceptance) are different. It is a fact about *interactive proof*, not about the P/NP wall.

- **Quantum PCP** (D. Aharonov, I. Arad, T. Vidick, "The quantum PCP conjecture", SIGACT News 2013, arXiv:1309.7495; Buhrman-Helsen-Weggemans, *Quantum* 9, 1791, 2025; as summarized in the QIQCOP/Open Quantum Problems entries read): the constant-gap local-Hamiltonian problem is conjectured QMA-hard; "its resolution remains elusive"; NLTS was proved (Anshu-Breuckmann-Nirkhe, arXiv:2206.13228) but is weaker than qPCP. → **Corroborates** the "OWED" state: the quantum analogue of the PCP theorem is open, and the 2025 work shows any proof "requires … (quantumly) non-relativizing techniques" — the same barrier shape Fig 14 names.

- **Quantum natural proofs** (S. Aaronson, *P = NP* survey §6.2.5 and §6.4; C. Li, N. Parham, "Natural proofs for quantum state preparation lower bounds", arXiv:2610.06826, 2026): Aaronson: "Might we then have a 'quantum natural proof' …? The answer is that at best, we'd get a quantum Turing machine … For a natural proof of TC⁰ ≠ P, we'd still need a classical algorithm to break pseudorandom functions in TC⁰." Li-Parham: "we establish a quantum analogue of the Razborov–Rudich natural proofs barrier for state-preparation lower bounds." → **Corroborates** Fig 14's complementarity: quantumness is one reading; it does not co-occur with the other at preserved cost. The barrier follows the instrument rather than dissolving under it.

- **Post-quantum OWFs** (G. M. Nikolopoulos, "Quantum one-way functions and related cryptographic primitives", *New J. Phys.* 28, 081202, 2026; S. Buxbaum, M. Mahmoody, ePrint 2024/2095; J. Bartusek, A. Coladangelo, D. Khurana, F. Ma, arXiv:2011.13486): Nikolopoulos: "Unlike some traditional OWF candidates based on factoring or discrete logarithms, which are broken by Shor's quantum algorithm, current candidate post-quantum OWFs rely on the hardness of problems that are believed to withstand quantum attacks, such as Learning With Errors and other lattice-based problems, code-based problems, and assumptions underlying hash-based constructions." Buxbaum-Mahmoody: "analogues of OWFs in the quantum setting might not be minimal"; they show OWFs are minimal for post-quantum primitives in many natural settings. Bartusek et al.: "Quantum oblivious transfer can be based on the assumption that quantum-hard one-way functions exist." → **Corroborates** the bond-account: the same arrangement, re-priced against a bigger adversary; and **corroborates** that quantum OWF is a different molecule (minimality can fail quantumly where it holds classically).

- **The uncoupling of the two questions** (Aaronson, Chia, Fefferman, Li, Liu, et al., "The Acrobatics of BQP", CCC 2022, LIPIcs 234:20; abstract read): "There exists an oracle relative to which P = NP but BQP ≠ QCMA", and conversely "an oracle relative to which P ≠ NP and yet BQP = QCMA = QMA … as far as relativizing techniques are concerned, the classical and quantum versions of the P vs NP question are completely uncoupled from one another." Also Raz-Tal 2018: an oracle relative to which BQP ⊄ PH. → **Corroborates** the union/partition reading: the quantum instrument does not decide the classical wall, in either direction; the two are independent questions.

---

## TRIANGULATE

| Claim | Figures | World | Status |
|---|---|---|---|
| Quantum computation is an instrument, not an import; it stays in the same closure as P/NP | Fig 6 :21-23, :26; Fig 13 :113-115 | BQP ⊆ PP ⊆ PSPACE (BV97, ADH97) | **TRIANGULATED** |
| Quadratic search speedup is the black-box limit; more search ≠ new closure | Fig 6 :49 | BBBV 1997, Zalka 1999 | **TRIANGULATED** |
| A quantum instrument does not evade the lower-bound complementarity | Fig 14 :137-146, :151 | quantum natural proofs (Aaronson; Li-Parham 2026) | **TRIANGULATED** |
| Shor refutes an instance without deleting the notion; the reach falls | Fig 5 :53-55; Fig 6 :41-46 | Shor 1994/97 | **TRIANGULATED** |
| OWF hardness is an arrangement property, re-priced against a bigger adversary | Fig 12 :95-96, :125-130 | post-quantum OWF literature (Nikolopoulos 2026; Buxbaum-Mahmoody 2024; Bartusek et al.) | **TRIANGULATED** |
| The P-vs-NP and quantum questions are independent | Fig 9 :54-59 (unbundle); Fig 2 :40-41 | "Acrobatics of BQP" CCC 2022 (oracle uncoupling) | **TRIANGULATED** |
| Entanglement can move a proof class enormously | Fig 6 :26 (instruments extend reach) | MIP* = RE (Ji et al.) | **SINGLE-SCALE** (a real reach gain, but at a different actor/currency/anchor; does not transfer) |
| Quantum analogue of PCP | Fig 6 :37-40 (merely hard vs unanswerable) | quantum PCP open (AAV 2013; BHW 2025) | **SILENT** (open in the world) |
| Does quantum decide P vs NP? | Fig 8 :34-37; Fig 9 :44 | no separation known either way | **UNREACHABLE** from this instrument |

**A conflict, kept and not averaged.** MIP* = RE shows entanglement can be *extremely* powerful (proof class → RE), while BBBV/Zalka and quantum natural proofs show it is *bounded* in search and lower bounds. These are not contradictory: they range over different actors, currencies and anchors (all-powerful provers vs poly-time algorithms vs circuit properties). The conflict marks that "quantum" is not one frame but several instruments, and each must be read in its own domain. Per Fig 2 :31-32 a conflict sends the census back, not the verdict: the census already split the domains, so the figures stand.

---

## THE LEGO LIST (recursively narrowed)

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | quantum computation as an instrument returning real readings | HELD | Fig 6 :32; Fig 14 :5-8 |
| L2 | BQP inside the same closure as P, NP (⊆ PSPACE) | HELD | Fig 6 :21-23; Fig 13 :113-115 |
| L3 | Shor's factoring/discrete-log speedup | HELD as a reach result | Fig 6 :41-46 |
| L4 | factoring-based OWF as a hardness assumption | REFUTED (reach fell) | Fig 5 :53-55 |
| L5 | Grover search | HELD; quadratic, optimal | Fig 6 :49 |
| L6 | a quantum proof of the P/NP separation | UNREACHABLE by this instrument; OWED otherwise | Fig 8 :34-37; Fig 9 :44 |
| L7 | a quantum shortcut past the natural-proofs barrier | OWED; complete statement not readable from one instrument | Fig 14 :137-151 |
| L8 | OWF as an arrangement (the bond is the hardness) | HELD | Fig 12 :95-96 |
| L9 | OWF hardness against QPT adversaries | OWED | Fig 12 :125-130 |
| L10 | quantum OWF (a distinct molecule) | OWED | Fig 12 :4-5 |
| L11 | MIP* = RE: entanglement moves a proof class | HELD at its own scale | Fig 6 :26; Fig 10 :67-69 |
| L12 | quantum PCP | OWED (open) | Fig 6 :37-40 |
| L13 | the concrete PCP/relativization barrier for any quantum proof | OWED (must be non-relativizing) | Fig 14 :151 |
| L14 | the record of what fell and what stayed | HELD as discipline; OWED as content | Fig 13 :127-130; Fig 10 :65-66 |

**One sentence.** Quantum computation is a new instrument inside the existing closure (L1-L2): it reaches two structured problems (L3), re-prices a hardness assumption without deleting the notion (L4, L8-L9), and reaches exactly as far as black-box search allows and no further (L5) — so it cannot separate the wall from inside (L6) and does not co-occur with the missing lower-bound reading (L7); the one place it plainly extends reach is interactive proof (L11), which is a different actor/currency/anchor and does not transfer, while the quantum analogue of PCP (L12) stays open, and the load-bearing unfilled pieces are L6, L7 and L13.

---

## VERDICT (from the figures)

**On P vs NP:** quantum computation is an instrument that extends reach within the same closure and cannot move the wall. The figures force this shape: BQP is an arrangement inside the closure (Fig 6 :21-23), its search advantage is more-of-the-same-space (Fig 6 :49), and no frame certifies its own limit (Fig 8 :34-37; Fig 9 :44). The world corroborates: BQP ⊆ PSPACE, and the P/NP question is oracle-uncoupled from the quantum questions (Acrobatics of BQP). **What quantum changes about P vs NP is what is known about a few structured problems, not what is known about the separation.**

**On OWFs:** the notion survives; instances fall. Shor adds a refusal that lowers the reach of factoring-based one-wayness without deleting the term (Fig 5 :53-55; Fig 6 :41-46). What remains is the same arrangement with a larger adversary, priced in the actions currency (Fig 12 :125-130) — post-quantum. A quantum OWF is a different molecule, not a variant (Fig 12 :4-5, :95-96).

- **Cost if wrong:** a proof spent on an instrument that cannot reach the wall, or a hardness assumption banked against the wrong adversary.
- **Undoable:** yes. Every leg is priced and separable; nothing is banked as proved. A refutation lowers reach and leaves the record intact (Fig 6 :44-46).
- **Reversed by:** exhibiting a quantum algorithm for an NP-complete problem (then the wall moves by witness); or a quantum lower-bound technique that holds both readings at once (then L7 fills and Fig 14 :151's duality ends); or a completed quantum PCP theorem; or a post-quantum OWF broken by a new quantum algorithm (then that molecule's reach falls too). Each reverses the current reading.

---

## SOURCES

**Figures:** `watson/FIGURES_TEXT.md` (Fig N :line) — Fig 2, 3, 5, 6, 8, 9, 10, 12, 13, 14.

**World (opened):**
- S. Aaronson, *P = NP*, ECCC TR17-004 / 2017 survey.
- S. Aaronson, *BQP and the Polynomial Hierarchy*, arXiv:0910.4698 / STOC 2010.
- S. Aaronson et al., *The Acrobatics of BQP*, CCC 2022, LIPIcs 234:20.
- E. Bernstein, U. Vazirani, *Quantum Complexity Theory*, *SIAM J. Comput.* 26, 1997.
- A. Adleman, J. DeMarrais, M.-H. Huang, *Quantum Computability*, *SIAM J. Comput.* 26, 1997.
- P. W. Shor, *Algorithms for Quantum Computation: Discrete Logarithms and Factoring*, FOCS 1994; *SIAM J. Comput.* 26, 1997; arXiv:quant-ph/9508027.
- L. K. Grover, STOC 1996.
- C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum Computing*, *SIAM J. Comput.* 1997; arXiv:quant-ph/9701001.
- C. Zalka, *Grover's quantum searching algorithm is optimal*, *Phys. Rev. A* 60, 1999; arXiv:quant-ph/9711070.
- M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight bounds on quantum searching*, arXiv:quant-ph/9605034.
- Z. Ji, A. Natarajan, T. Vidick, J. Wright, H. Yuen, *MIP\* = RE*, arXiv:2001.04383 (STOC 2020 / J. ACM 2021 / v4, Annals of Mathematics); CACM 64(11), 2021; T. Vidick, Quantum Frontiers blog, 2020-01-30.
- D. Aharonov, I. Arad, T. Vidick, *The quantum PCP conjecture*, SIGACT News 2013, arXiv:1309.7495.
- H. Buhrman, J. Helsen, S. Weggemans, *Quantum PCPs: on adaptivity, multiple provers and reductions to local Hamiltonians*, *Quantum* 9, 1791, 2025.
- A. Anshu, N. Breuckmann, C. Nirkhe, *NLTS*, arXiv:2206.13228, 2023.
- C. Li, N. Parham, *Natural proofs for quantum state preparation lower bounds*, arXiv:2610.06826, 2026.
- R. Raz, A. Tal, oracle separation BQP ⊄ PH, 2018/2019 (as reported in the Acrobatics of BQP paper).
- G. M. Nikolopoulos, *Quantum one-way functions and related cryptographic primitives*, *New J. Phys.* 28, 081202, 2026.
- S. Buxbaum, M. Mahmoody, *A Note on the Minimality of One-Way Functions in Post-Quantum Cryptography*, IACR ePrint 2024/2095 / CiC 1(4), 2025.
- J. Bartusek, A. Coladangelo, D. Khurana, F. Ma, *One-Way Functions Imply Secure Computation in a Quantum World*, arXiv:2011.13486.
- S. Gharibian, *Quantum Complexity Theory*, Paderborn lecture notes, 2024; R. O'Donnell, CMU 6.845 lecture 23.
