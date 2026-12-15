# LOOP: MK^tP NOT IN TC0/NC1 - THE SMALLEST LIVE LOWER BOUND

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read or marked as owed. Every "cannot" is a figure line or a named reading.

---

## QUESTION

What is the **smallest live lower bound** for the time-bounded Kolmogorov complexity of a string, what **techniques** exist for it, and what is the **state**?

Context (established, not re-derived): the MK^tP loop (`loop_mktp.md`, Run 1464) found MK^tP ∈ NP ∩ EXP, with neither NP-hardness nor a poly algorithm known, and the per-object ceilings held apart [not in P ⇒ P ≠ NP; not in TC0 ⇒ NP not in TC0; not in P/poly ⇒ NP not in P/poly]. It named the smallest live lower bound as **MK^tP ∉ TC0/NC1** (its O-F), the next rung above the held AC0[p] result. This loop tests O-F: what is actually proven on that rung, which techniques reach it, and why they stop.

Notation (as in `loop_mktp.md`, kept apart throughout):
- **K^t(x)** = length of a shortest program p such that U(p) prints x within t steps.
- **MK^tP** = { (x, 1^t, 1^s) : K^t(x) ≤ s }, t and s in unary.
- **MKTP** = { (y, θ) : KT(y) ≤ θ }, with KT the bit-wise random-access measure. A *different* problem from MK^tP: different program model, different measure (Fig 1 :22; Fig 13 :36-39).
- **TC0** = constant-depth, poly-size, unbounded fan-in AND/OR/NOT plus MAJORITY (threshold) gates. **NC1** = O(log n)-depth bounded fan-in circuits. Known: AC0 ⊊ AC0[p] ⊆ TC0 ⊆ NC1 ⊆ L ⊆ P.

Sub-questions:
1. What lower bounds are known for MKTP/MK^tP [AC0[p], branching programs, others]?
2. What TC0 lower-bound techniques exist and which apply to K^t-like functions?
3. Why does TC0 matter - what would MK^tP ∉ TC0 imply?
4. Does the polynomial method extend to TC0 here - what is the obstruction?
5. What is the smallest live piece on this side?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *the smallest circuit class from which MK^tP is provably absent.*

- **Arity.** Three places: the **class** 𝒞 (TC0, and its sub-class AC0[p] already held), the **problem** MK^tP (a decision language, yes-set existential over programs, no-set universal over programs), and the **technique** (a measure the class cannot compute). A statement about the class and a statement about the technique are different statements about the same rung (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence").
- **Symmetry.** 𝒞 is nested: AC0 ⊆ AC0[p] ⊆ TC0 ⊆ NC1. So a lower bound against a *larger* class is *stronger*: MK^tP ∉ NC1 ⇒ MK^tP ∉ TC0 ⇒ MK^tP ∉ AC0[p]. The smallest live target is therefore the *innermost* unheld class, **TC0**, not NC1. The class hierarchy is the symmetry; the target is the smallest element not yet closed.
- **Scale.** The seat is the **proof**; the level is the **family** (parameterised by n, t); the game is a **worst-case instance**; the lineage is the **technique**. A lower bound at one class scale does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| the class TC0 | threshold gates, fan-in, depth | a resource TC0 cannot compute | TC0's defining closure (AC0 + MAJORITY) |
| the problem MK^tP | instances (x,1^t,1^s), witness programs p | bits (\|p\|) and actions (t) | the universal machine U |
| the technique (degree) | low-degree polynomials over GF(p) | approximation error | MAJORITY's high approximate degree |
| the technique (branching program) | states, width, nondeterminism | size of the program | Nechiporuk's sub-function entropy |
| the reduction (TC0-hardness) | the reduction, the primitive | non-relativizing bits, randomness | DET / TC0 |
| the measure (KT vs K^t) | bit-access machine vs whole-string machine | |p| + t vs |p| | the program model |

**Partition or union?** A **union** of overlapping conditions, not a partition: a lower bound (MK^tP ∉ 𝒞), a hardness result (𝒞 ⊆ MK^tP), an upper bound (MK^tP ∈ NP), and a transfer question (does a bound for MKTP apply to MK^tP). By Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound" - so O-F is **unbundled** before it is searched: the held side, the technique side, the consequence side, the transfer side.

**Order by dependency** (Fig 3): definition → upper bound → held restricted bounds → the next rung (TC0) → the consequence → the ceiling. Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### What governs O-F: it is a verdict question on a rung, not the ceiling

Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the narrowing: which one is it?"
→ "Is MK^tP in TC0?" is the **first** question, the verdict.

Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
→ The ceiling (MK^tP ∉ P) and the rung (MK^tP ∉ TC0) are **different facts**. A rung proof does not climb to the ceiling, and a ceiling argument does not settle the rung. This is exactly why TC0 is the *smallest live* piece rather than the ceiling.

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
→ MK^tP ∉ TC0 is a **witness** about TC0 (a verdict at that scale) but only a **filter** about MK^tP ∈ P. It must not be read as a P vs NP step.

**Triangulated** (Fig 9 verdict, Fig 8 scope, Fig 9 filter/witness): three lines, different quantities, agreeing.

### What governs why a proof of absence is expensive

Fig 9 :18-20 "φ* out of reach: nothing inside can prove that / the witness is always imported / → "it is not in here" cannot be proved from inside"
Fig 8 :39 "So a search that finds nothing is never a proof of absence."
→ "No TC0 circuit computes MK^tP" quantifies over **all** TC0 circuits. A finite list of failed circuits is not a proof.

### What governs the polynomial-method obstruction (sub-question 4)

Fig 1 :27 "They are frame-internal. A frame cannot score itself with a quantity it also produces."
→ The polynomial method scores a circuit class by a **degree** quantity. TC0 *produces* MAJORITY, and MAJORITY is exactly the function of maximal approximate degree. The measure the technique uses is a quantity the class already produces. In the figure's terms, the technique is trying to score TC0 with TC0's own product.

Fig 6 :27 "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
→ The polynomial method's failure against TC0 does not distinguish "TC0 cannot hold MK^tP" (genuine absence) from "this technique cannot reach it" (depth). From inside the degree instrument the two look the same.

Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."
Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
→ The technique's frame and TC0's frame draw on the same evidence: both are built over MAJORITY. Their "agreement" (the technique proves MAJORITY hard; TC0 contains MAJORITY) carries no separation.

**Triangulated** (Fig 1 self-scoring, Fig 6 depth-vs-absence, Fig 13/2 shared evidence): the degree instrument cannot separate TC0.

### What governs restricted bounds and non-transfer

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."
Fig 6 :51 "Figure 8 separates underivable-in-principle from unreachable-at-this-budget."
→ A branching-program bound, or an AC0[p] bound, is more search at the same wall unless a new atom is imported. It does not become a TC0 verdict by being sharpened.

Fig 13 :36-39 (independence): MKTP's bounds are for a *different measure* than MK^tP. The two are read separately and never averaged.
Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

### What governs the route (if one exists)

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."
→ A TC0 lower bound for MK^tP is an **import**: contact with a frame whose closure differs from TC0's. The technique that reaches it is not a longer run of the degree or branching-program instruments.

Fig 14 :139-141 "a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"
→ A natural property against TC0 is the shape the Tether says cannot read the target.

Fig 14 :151-152 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it. Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

### Where the Tether is silent

No figure line says whether MK^tP is or is not in TC0, nor which technique would separate it. The figures govern the **shape** of the claim (a rung verdict, a proof of absence, an import) and the **reason the degree instrument fails** (self-scoring). That is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read, opened as a PDF and text-extracted. At most five searches; MKTP and MK^tP kept apart.

### 1. Allender & Hirahara - MKTP is TC0-hard and not in AC0[p]

Allender, E., Hirahara, S., "New Insights on the (Non-)Hardness of Circuit Minimization and Related Problems", MFCS 2017 (LIPIcs 83), DOI 10.4230/LIPIcs.MFCS.2017.54. Read at the abstract and §1:

- Abstract: "We also prove that MKTP is hard for the complexity class DET under non-uniform NC0 reductions. ... MKTP is not in AC0[p]."
- §1: "Contrary to these expectations, we show that MKTP is hard not only for TC0 but even for the complexity class DET under non-uniform NC0 reductions (Theorem 9). Consequently, MKTP is not in AC0[p] for any prime p."
- §1 (the conditional consequence): "if MCSP or MKTP is hard for TC0 under Dlogtime-uniform ≤AC0_m reductions, then NP ⊄ P/poly and DSPACE(n) ⊄ io-SIZE(2^{εn})"
- §1 (what is still open): "Note that it is still not known whether MCSP or RKT = {x : KT(x) ≥|x|} is in AC0[p]."
- §1 (derandomization): "Under a plausible derandomization hypothesis, this non-uniform reduction can be converted into a logspace-uniform ≤AC0_tt reduction that is an AND of NC0-computable queries."

Reads: MKTP is **hard for TC0** (indeed DET) under **non-uniform NC0** reductions, hence ∉ AC0[p]. TC0-hardness is *not* the same as membership: it says every TC0 set reduces to MKTP. The NP ⊄ P/poly consequence needs the **Dlogtime-uniform** version; the proven one is non-uniform. I make no claim that NP ⊄ P/poly. Note also: MKTP is TC0-hard, so MKTP ∉ TC0 would say MKTP is strictly harder than a class it is hard for.

### 2. Razborov-Smolensky polynomial method - MAJORITY ∉ AC0(⊕)

Rutgers complexity-theory lecture notes (topics course, `sites.math.rutgers.edu/~sk1233/courses/topics-S13/lec4.pdf`; author page attributed to Swastik Kopparty). Read at §2 "MAJORITY ∉ AC0(⊕)":

- "The result given in the section title implies that majority is strictly harder than parity for AC0, since there is no polynomial-size AC0 circuit to compute majority even if we are given parity gates. The result is Razborov's, and the proof technique uses ideas due to both Razborov and Smolensky."
- Lemma 3 (Razborov's Lemma): "For all AC0 circuits C of size s, depth d, there exists a distribution P of polynomials p(x1,...,xn) ∈ F2[...] such that ... deg(p) ≤ (log(s/ϵ))^d always."
- Claim 4: "For all polynomials p(x1,...,xn), deg(p) = t, Pr_{x∈{0,1}^n}[p(x) = Maj(x)] ≤ 1/2 + O(t/√n)."
- The conclusion: "s ≥ 2^{Ω(n^{1/2d})}".

Reads: the polynomial method proves **MAJORITY ∉ AC0(⊕)** by showing MAJORITY has no low-degree approximating polynomial. MAJORITY is *in* TC0 by definition. So the very function the method proves hard is a TC0 function - the measure cannot separate TC0.

### 3. Cheraghchi, Hirahara, Myrisiotis, Yoshida - branching-program bounds for MKTP

"One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103. Read at §1.1.2 and Theorem 4:

- "MKTP is the problem of deciding whether KT(x) ≤ s given (x,s) as input."
- Theorem 4: "The size of a branching program computing MKTP is at least Ω(N²/ log² N). The size of a non-deterministic branching program or a parity branching program computing MKTP is at least Ω(N^{1.5}/ log N)."
- "We mention that the same lower bound can be obtained for MKtP, which is an exponential-time analogue of MKTP."
- "Theorem 4 is the first non-trivial lower bounds against non-deterministic and parity branching programs."

Reads: the strongest unconditional lower bounds for MKTP are against branching programs (deterministic, nondeterministic, parity). They are not TC0 bounds and not NP-hardness.

### 4. Where the world is silent (recorded, not filled)

No source I read proves MK^tP ∉ TC0, nor MKTP ∉ TC0, nor any TC0 lower bound for a K^t-like or KT-like function. The literature's strongest classes for these problems are AC0[p] (MKTP), branching programs (MKTP/MKtP), and one-tape Turing machines. I did not open a source proving a TC0 lower bound for a meta-complexity problem, because none is in the material I could reach; this is recorded as a gap, not asserted.

---

## TRIANGULATE

**Figures' verdict (triangulated):** O-F is a **rung verdict** (Fig 9 :6-8), not the ceiling (Fig 8 :40), and it is a **witness** for TC0 while only a **filter** for P (Fig 9 :60). Any proof of it is a proof of absence (Fig 8 :39; Fig 9 :18-20). The **degree instrument cannot reach it** because it scores TC0 by a quantity TC0 produces (Fig 1 :27; Fig 6 :27). Four figures, low overlap, agree.

**World: corroborates.**

| figure claim | world source | match |
|---|---|---|
| the rung above AC0[p] is TC0 | Allender-Hirahara: MKTP ∉ AC0[p], TC0-hard | corroborates (for MKTP) |
| the degree measure cannot separate TC0 | Rutgers lec: MAJORITY ∉ AC0(⊕), and MAJORITY ∈ TC0 | corroborates |
| restricted bounds are not the rung | Cheraghchi et al: branching-program Ω(N²/log²N) | corroborates (a different model) |
| MKTP and MK^tP are different measures | Cheraghchi: MKTP is KT; "MKtP ... exponential-time analogue" | corroborates |

**What the world adds that the figures do not:** the exact held ledger for MKTP - TC0/DET-hardness under NC0 reductions, ∉ AC0[p], branching-program bounds - and the concrete obstruction: the polynomial method's hard function (MAJORITY) is a TC0 function.

**Tension recorded, not a conflict:** MKTP is *hard for* TC0 while MK^tP ∉ TC0 is *unproven*. These are different objects: hardness (𝒞 ⊆ problem) and non-membership (problem ∉ 𝒞). No world source contradicts a figure.

**Single-source:** the TC0-hardness uniformity caveat (Allender-Hirahara, one paper); the degree obstruction (one lecture note, but the underlying Razborov-Smolensky fact is standard).

---

## THE LEGO LIST

**HELD** = met as stated, with the source. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD (proven unconditionally, or proven for a named problem)

- **H1 - MAJORITY ∉ AC0(⊕).** The polynomial method: no low-degree polynomial approximates MAJORITY, and AC0(⊕) is approximated by low-degree polynomials. (Razborov-Smolensky, read in Rutgers lec4.)
- **H2 - MKTP is hard for TC0 (and DET) under non-uniform NC0 reductions.** (Allender-Hirahara, Theorem 9.)
- **H3 - MKTP ∉ AC0[p] for every prime p.** A consequence of H2. (Allender-Hirahara.)
- **H4 - MKTP branching-program bounds:** deterministic Ω(N²/log²N); nondeterministic/parity Ω(N^{1.5}/log N); the same for MKtP. (Cheraghchi et al, Theorem 4.)
- **H5 - the conditional TC0 consequence:** *if* MKTP is TC0-hard under Dlogtime-uniform AC0 reductions, *then* NP ⊄ P/poly and DSPACE(n) ⊄ io-SIZE(2^{εn}). (Allender-Hirahara §1; the antecedent's uniformity is not the one they proved.)
- **H6 - MK^tP ∈ NP ∩ EXP** (elementary; from `loop_mktp.md`).

### OWED (named, not proven)

- **O-F - MK^tP ∉ TC0.** The smallest live lower bound. Implies NP ⊄ TC0 (MK^tP ∈ NP), a circuit lower bound, but not P ≠ NP. Named, not attempted.
- **O-F′ - MK^tP ∉ NC1.** Stronger (TC0 ⊆ NC1). Also named, not attempted.
- **O-F″ - MKTP ∉ TC0.** Even for the KT measure, not proven; only TC0-*hardness* is known.
- **O-T - a TC0 lower-bound technique that applies to a K^t-like function.** The degree and branching-program instruments stop where the class begins.
- **O-U - the uniform version of the TC0-hardness reduction** that would license H5's consequence. (Allender-Hirahara prove the non-uniform one.)

### UNREACHABLE (named reading)

- **U1 - the polynomial method extended to TC0.** Under Fig 1 :27 ("A frame cannot score itself with a quantity it also produces") and Fig 6 :27 ("from inside the frame the two look the same"): the degree measure is a quantity TC0 produces (MAJORITY), so it cannot separate TC0. This is a verdict about the *technique*, corroborated by H1 (MAJORITY ∈ TC0), not a claim about MK^tP.
- **U2 - a natural property against TC0.** Under Fig 14 :139-141 ("constructivity and largeness are complementary; the universal reader cannot read the protected target").
- **U3 - an unconditional MK^tP ∉ P from inside the meta-complexity closure.** Under Fig 9 :18-20 and Fig 6 :23 (from `loop_mktp.md` U1).

### GAP

- **G1 - KT vs K^t.** Every held restricted bound (H2-H4) is for MKTP (the KT measure) or MKtP (Levin's measure, exponential analogue); none transfers to MK^tP. (Fig 13 :36-39.)
- **G2 - TC0-hardness vs TC0-membership.** Hardness (H2) says TC0 ⊆ MKTP; non-membership (O-F) says MK^tP ∉ TC0. Different directions; no source relates them.
- **G3 - the natural-proof barrier against TC0.** I saw a search preview (Kabanets lecture notes) saying no natural proof can prove a superpolynomial TC0 lower bound under the OWF assumption, but I did not open that source. Recorded unread; not cited as a finding.
- **G4 - the two currencies.** K^t's value is a bit count; its hardness is priced in actions (Fig 12 :125-130). The branching-program bound prices actions (size), the AC0[p] bound prices bits (degree).

---

## VERDICT

**What lower bounds are known (sub-question 1).** For **MKTP** (the KT measure): ∉ AC0[p] for every prime p, and hard for TC0 (indeed DET) under non-uniform NC0 reductions (Allender-Hirahara); branching-program bounds Ω(N²/log²N) deterministic and Ω(N^{1.5}/log N) nondeterministic/parity (Cheraghchi et al); one-tape Turing-machine bounds; SZK/NISZK/DET-hardness (Allender et al, from the prior loop). For **MK^tP** specifically: nothing beyond NP ∩ EXP and the general meta-complexity machinery; the branching-program theorem explicitly covers MKtP, the exponential analogue, not MK^tP. **No TC0 lower bound for either problem is in the sources I read.**

**What TC0 techniques exist, and which apply (sub-question 2).** The techniques are: random restrictions/switching lemma (parity ∉ AC0); the polynomial method over GF(p) (MAJORITY ∉ AC0[⊕], MOD_q ∉ AC0[p]); and, for branching programs, the Nechiporuk method. The degree-based techniques separate **AC0[p]**, which is *strictly inside* TC0 - they do not touch TC0. The only technique that reached a K^t-like function is Nechiporuk, and only against branching programs. So the answer is: the techniques that reach the K^t-like functions are the branching-program ones, and the techniques that define TC0 lower bounds do not reach them.

**Why TC0 matters (sub-question 3).** Because MK^tP ∈ NP, MK^tP ∉ TC0 implies **NP ⊄ TC0** - a genuine circuit lower bound - while implying nothing about P ≠ NP (TC0 ⊆ P; indeed P ≠ NP would *imply* NP ⊄ TC0, so NP ⊄ TC0 is the *weaker* statement). It is the next rung above the held AC0[p], and the innermost unheld class in the nesting AC0[p] ⊆ TC0 ⊆ NC1. It is a **witness** for TC0 and only a **filter** for P (Fig 9 :60).

**Does the polynomial method extend - the obstruction (sub-question 4).** No. The polynomial method works by approximating a circuit class by low-degree polynomials and exhibiting a function of high approximate degree. The canonical such function is **MAJORITY**, and MAJORITY is a **TC0** function by definition (a threshold gate). So the degree measure is one TC0 *already produces*; it separates AC0[⊕] from MAJORITY but cannot separate TC0 from anything, because the witness it uses lives inside TC0. In the figures' language: a frame cannot score itself with a quantity it also produces (Fig 1 :27), and from inside the degree instrument, depth and genuine absence look the same (Fig 6 :27).

**The smallest live piece (sub-question 5).** O-F is a union and is unbundled (Fig 9 :54-58). The honest ladder:
- The **held** pieces are H1-H4: MAJORITY ∉ AC0(⊕); MKTP ∉ AC0[p]; MKTP TC0-hard; MKTP branching-program bounds.
- The **smallest live lower-bound target** is **MK^tP ∉ TC0** (O-F) - smaller than ∉ NC1 because TC0 ⊆ NC1, so ∉ NC1 already implies it. It is a rung, not the ceiling (Fig 8 :40).
- The **obstruction** is the degree instrument's self-scoring (U1), corroborated by MAJORITY ∈ TC0. The route that remains is an **import** - a technique that is not a longer run of degree or branching-program search (Fig 6 :23; Fig 13 :115).
- **MK^tP ∉ P** is not the smallest piece: it implies P ≠ NP and is the ceiling, not the rung.

So the smallest live piece is **MK^tP ∉ TC0**, and its named blocker is that the standard TC0-lower-bound instrument (the polynomial method) provably cannot separate a class that contains MAJORITY.

**Cost if wrong:** the corridor would treat the TC0 rung as if it climbed to P ≠ NP, or would treat MKTP's AC0[p]/branching-program bounds as if they were MK^tP TC0 bounds. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- a proof of MK^tP ∉ TC0 (or MKTP ∉ TC0);
- a proof of MK^tP ∉ NC1 (which would imply the above);
- a TC0 lower-bound technique that applies to a K^t-like function, or a proof that one cannot exist;
- a proof that MKTP's restricted bounds transfer to MK^tP (G1 would close);
- a uniform version of the TC0-hardness reduction (which, with H5, would give NP ⊄ P/poly - a ceiling, not a rung).

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

- Allender, E., Hirahara, S., "New Insights on the (Non-)Hardness of Circuit Minimization and Related Problems", MFCS 2017 (LIPIcs 83). DOI 10.4230/LIPIcs.MFCS.2017.54. Read as PDF (abstract, §1).
- Rutgers complexity-theory lecture notes (topics course, S. Kopparty), "§2 MAJORITY ∉ AC0(⊕)". <https://sites.math.rutgers.edu/~sk1233/courses/topics-S13/lec4.pdf>. Read as PDF.
- Cheraghchi, M., Hirahara, S., Myrisiotis, D., Yoshida, Y., "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103. DOI 10.4230/LIPIcs.STACS.2021.23. Read as PDF (§1.1.2, Theorem 4).
- Prior loop: `PvNP-Lean/papers/loop_mktp.md` (Run 1464; names O-F).
- Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22, :27; Fig 2 :31, :40-41; Fig 4 :20; Fig 6 :23, :27, :49, :51; Fig 8 :32, :39, :40; Fig 9 :6-8, :18-20, :21-22, :54-58, :60; Fig 12 :125-130; Fig 13 :36-39, :115; Fig 14 :139-141, :151-152).
