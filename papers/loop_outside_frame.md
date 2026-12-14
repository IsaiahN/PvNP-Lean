# Outside-frame re-census of the seven UNREACHABLE rows

Mode: WATSON loop (Tether primary, World secondary). Read-only: this file only; no record edits, no commits, no builds.
No P vs NP claim is made or implied. No lower bound against any circuit class is attempted (route-ceiling).

---

## QUESTION

The four-question matrix (`owf_matrix_culmination.md`) marks seven rows UNREACHABLE, all of the family "X cannot certify Y about itself." That verdict answers the INSIDE question correctly: the algorithm space cannot certify its own floor, the observer cannot certify the entropy it defines, f cannot certify its own one-wayness, no frame closes the energy account.

But a OWF proof is meant to be an OUTSIDE frame's proof ABOUT the algorithm space, with the kernel as checker. So the question is a re-census, not a re-derivation:

> When the certifying frame is **mathematics** rather than the algorithm space itself, which of the seven "cannot certify from inside" verdicts change?

In effect terms: for each row, does the verdict survive a change of certifying frame (a genuine limit), or does it dissolve into "was only the object's own frame" (self-certification)? And separately: does "unreachable by the algorithm space" mean the same thing as "unreachable by any proof technique we recognize" or "unreachable in principle"? The answer decides whether the UNREACHABLE label is a wall or a placement.

---

## DOMAIN CENSUS

R = `Cert(F, Y, O)`: frame F certifies claim Y about object O.
- **Arity 3.** Asymmetric: certification is directed, and the frame must not be the object (Fig 10 :86).
- **Symmetry.** None. `Cert` is not commutative; swapping frame and object is exactly the error the rows are about.
- **Scale.** One row at a time, one object at a time. Never averaged (Fig 1 :19).

Domains, one line each (actors / currency / anchor):

| domain | actors | currency | anchor |
|---|---|---|---|
| algorithm space | algorithms, inverters | time · work · energy | a run's outcome (the ground) |
| mathematical frame | derivations, formal systems | proof steps · consistency strength | the standard model of arithmetic (ω) |
| observer frame | observers, verifiers | entropy estimates | a measurement outcome |
| process frame | microstates, a reversible dynamics | phase volume · free energy | the thermodynamic arrow |
| function frame | f and its inverters | circuit size · time | a witness pair (x, f(x)) |
| metaframe of mathematics | stronger theories, large cardinals | consistency strength | Con(T) |

**Partition or union.** The seven rows are a **union of overlapping conditions**, not a partition: the same wall is named under different readings. Fig 9 :4-5 "Disagreements that do not shrink with effort, where each rule keeps working well on a different subset, are not one hard question but several well-formed ones. Split it rather than search." So the re-census unbundles first (Fig 9 :54-58): each row is split into *what is being certified*, *by which frame*, and *under which reading*.

**Order by dependency.** object frames (algorithm, function, observer, process) first; certifying frames (mathematics, then its metaframe) second. The recursion is the point: whatever frame certifies, it is itself a frame.

**A census finding that governs everything below.** "Outside X" is two conditions, and mathematics meets only one of them:
- *closure differs*: yes. The mathematical frame can reach the metaframe (diagonal, self-reference, encoding), which the algorithm space cannot (Fig 6 :23).
- *evidence independent*: not established. A proof in ZFC about a class defined in ZFC is closer to "two people reading the same report" than to "two instruments pointed at the same thing" (Fig 2 :31-32).

So mathematics is outside the algorithm space's *closure* but may share its *evidence pool*. That is enough to change a verdict from UNREACHABLE to reachable-in-principle, and not enough to count as independent corroboration.

---

## TETHER (primary, verbatim)

### The split that decides the whole loop
Fig 8 :40-41 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
→ This is the exact distinction the question asks for, stated by the figure: "go outside" is the licensed move for underivable. It also separates the three levels (frame-internal / budget / principle) that the rows conflate.

### The metaframe theorems (the genuine-limit home)
Fig 8 :34 "A frame cannot reach its own metaframe. Godel's second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable within that language."
→ Applies to *any* consistent frame, mathematics included. It does not say the algorithm space's floor is unknowable; it says the algorithm space cannot reach the level above it. Changing the frame changes *which* frame is stuck, not the existence of a stuck frame.

Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."
→ The quantity governed is *an object's own complexity vs the system's*. It is a genuine limit from outside too. It governs a row only if the row is about that quantity (see III5, below).

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
→ A caution that survives every frame change: an absent witness is not an absence proof. It strrains against reading any "not found" as a certificate.

Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."
→ The figure's own statement that underivable ≠ unknowable. This is the pivot: the seven rows say "underivable from inside," not "unknowable."

### The verifier's non-access (why "cannot certify from inside" is the condition of an outside proof)
Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
Fig 10 :43-44 "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."
Fig 10 :84 "see also. Zero-knowledge proof systems, where the verifier's non-access to the witness is what makes the verification sound rather than a limitation it tolerates."
→ The strongest line for this loop: the rows' "cannot certify from inside" is not an obstacle to an outside proof; it is what makes one *sound*. The inside frame's non-access is the verifier's non-access. So the seven verdicts are compatible with an outside certification by construction - which is why the re-census must be done rather than assumed.
Fig 10 :50 "Looking inside the frame it grades is how the seat stops being outside."
Fig 10 :86 "Outside the slice being graded. Whoever is measured by a reading cannot own it."
→ The outside frame must not read the interior. A mathematical proof that *reconstructs the algorithm space's own reasoning* would stop being outside; a proof that treats it as an object stays outside.

### Self-scoring
Fig 1 :27 "They are frame-internal. A frame cannot score itself with a quantity it also produces."
→ The generic self-certification limit. Pure form of the I5 row.

### Contact, and what an outside frame can move
Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 6 :27 "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
→ Inside, depth and genuine absence are indistinguishable. Only a frame with a different closure can tell them apart. This is exactly the re-census move, and it also says the mathematical frame is the instrument that could.

### Sealed rooms
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
→ Applies to mathematics too. No exact certification of a closed account; only a budget. This is what keeps R29 partly UNREACHABLE.

### What "unreachable" is and is not
Fig 13 :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence,"
Fig 13 :135 "It cannot say which primitive is missing, because naming it would mean already holding it."
Fig 13 :136-138 "What it can do is narrow. ... And it can say the answer is out of reach with the library as it stands, so something has to be imported before it is asked again."
→ "Unreachable" is relative to the library as it stands. It is a statement about the current closure, and it explicitly says: import, then ask again.

### Import and independence
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
Fig 14 :160-161 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately."
Fig 2 :31-32 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."
Fig 2 :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you."
→ The outside frame's certification counts only if it is independent. Mathematics about algorithms is not automatically independent.

**Tether status:** the metaframe-limit claim is triangulated (Fig 8 :34, :37, :40-41; Fig 14 :152; Fig 1 :27). The verifier-non-access reading is triangulated (Fig 10 :42-44, :84, :86; Fig 8 :54). The independence caveat is single-source (Fig 2 :31-32).

---

## WORLD (secondary, each source read)

Four searches; five sources read. Each is quoted as read, with author/venue/year.

- **Relativization.** Baker, Gill, Solovay, *SIAM J. Comput.* 4(4), 1975: "We construct a recursive set A such that P^A = NP^A. On the other hand, we construct a recursive set B such that P^B ≠ NP^B." Read consequence (MIT 18.405 notes on the same theorem): "there can be no relativizing proof for P = NP."
  → Predicts: a barrier to *techniques*, not to the question. It rules out relativizing proofs in either direction, so it is neither a P=NP nor a P≠NP fact. Matches the figures' technique-vs-principle split.

- **Bounded arithmetic (lower bounds).** Razborov, "Unprovability of lower bounds on circuit size in certain fragments of bounded arithmetic," *Izv. Math.* 59(1):205, 1995. As summarized by Aaronson's survey: "Razborov [55] showed that if there exists a pseudorandom generator that requires circuits of size Ω(2^{n^ε}) to break ... then NP ⊈ P/poly is unprovable in the theory S^2_2."
  → Predicts: unprovability *in a named weak theory S^2_2*, under a hardness assumption. It is a statement about S^2_2, not about ZFC, and not about the world.

- **Bounded arithmetic (co-nondeterministic bounds).** Pich, Santhanam, *STOC 2021*, pp. 223-233: "We show unconditionally that Cook's theory PV formalizing poly-time reasoning cannot prove, for any non-deterministic poly-time machine M defining a language L(M), that L(M) is inapproximable by co-nondeterministic circuits of sub-exponential size."
  → Predicts: the same shape, unconditional, but again for PV - a weak theory of feasible reasoning.

- **The metamathematics survey.** Oliveira, "Meta-Mathematics of Computational Complexity Theory," *SIGACT News* complexity column / ECCC TR25-041, 2025: "the unprovability of an inclusion such as NP ⊆ SIZE[n^k] is equivalent to the consistency of NP ⊄ SIZE[n^k] with the corresponding theory"; "while we cannot confirm the separation is true in the standard model of natural numbers, we know it holds in a non-standard model of a theory so strong that complexity theory appears almost indistinguishable from the standard one"; "establishing the consistency of a lower bound is a necessary step towards showing that the lower bound is true."
  → Predicts: "unprovable in T" = "consistent with T" = "true in some non-standard model." It is *relative to T* and is not a proof of the statement. This is the world's version of Fig 8 :40-41. (The survey's last sentence is its own claim, quoted, not adopted as a P vs NP claim here.)

- **Pi-2 and absoluteness.** Aaronson, "P =? NP," survey (ECCC TR17-004, 2017; earlier 2003/2005 versions): "by arguments going back to Gödel, and generalized by the so-called Shoenfield absoluteness theorem, if an arithmetical statement, such as P ≠ NP, is provable in ZF using the Axiom of Choice or the Continuum Hypothesis, then it's also provable in ZF alone"; "P ≠ NP, which is a Π2-sentence"; "if P ≠ NP ... were proven independent of ZF, it would be an unprecedented development." From the 2005 version: "if P ≠ NP could be proven independent of PA + Π1, that would mean that no Π1-sentence of PA implying P ≠ NP could hold. And thus, for example, NP-complete problems would have to be solvable in n^{log log log log n} time."
  → Predicts three things: (i) the statement is Π2, hence arithmetic, hence absolute between transitive models - forcing cannot make it independent; (ii) independence, if it holds, is of the "true but unprovable" (consistency-statement) kind, and even that carries algorithmic consequences (the magnification clause); (iii) no independence proof of it falls into any known class.

---

## TRIANGULATE

Per claim, the figures' verdict first, then the world's relation.

1. **"Cannot certify from inside" is a non-access that makes outside certification sound, not a wall.**
   Figures: Fig 10 :42-44, :84; Fig 8 :54. → soundness requires non-access.
   World: zero-knowledge proofs are a working field whose soundness rests on verifier non-access (the figure's own analogue); relativization shows barriers bind *techniques*. **Corroborates.**

2. **Frame-internal unprovability ≠ unprovability in principle.**
   Figures: Fig 8 :40-41 ("different facts ... different instructions"); Fig 6 :27; Fig 13 :134-138. → two levels, must not be read as one.
   World: Razborov 1995 / Pich-Santhanam 2021 (unprovable in S^2_2, PV) and Oliveira 2025 ("unprovable in T" = "consistent with T") say exactly this, relative to a theory. **Corroborates**, and adds the precise sense: unprovability is theory-relative.

3. **The floor/one-wayness statement is Π2 and has a definite truth value.**
   Figures: silent on Π2 specifically. Fig 6 :27 is adjacent (inside, two facts look the same) but does not state absoluteness. **Gap in the figures.**
   World: Aaronson (Π2; Shoenfield; forcing cannot decide it). The world fills a gap; it does not overrule a figure.

4. **Even the mathematical frame has a metaframe it cannot reach.**
   Figures: Fig 8 :34. → applies to any consistent frame.
   World: Aaronson "if P ≠ NP were proven independent of ZF, it would be an unprecedented development"; Oliveira "non-standard model." Both are consistent with "a given theory may fail to prove a true Π2 statement." **Corroborates** (independence ≠ no truth value).

5. **No exact closure of the energy account; only a budget.**
   Figures: Fig 9 :44 ("no frame is a sealed room"). World: silent (no source read addressed exact thermodynamic closure). **Silent.**

No conflict between figures and world was found. The world's barrier results agree with the figures that the obstruction is technique-relative, which is what the re-census needs.

---

## THE LEGO LIST

Each row unbundled to its smallest pieces, labelled **HELD / OWED (mint named) / UNREACHABLE (reading named) / GAP**. "Outside verdict" is the re-census from the mathematical frame.

### Row 1 - Q1 R06: "Is a parallel inverter less dissipative, or only faster?"
- Restated: from *the current algorithm-space readings*, the dissipation ordering of parallel vs serial inversion is not certifiable.
- **UNREACHABLE (reading: budget, not self-certification)**. The row's own citation is Fig 6 :51-52 ("Nothing here answers the second"), i.e. the budget question.
- **HELD** from outside: it is a thermodynamics-of-computation question, and the outside frame separates it - parallelism buys time; energy per reversible step is unchanged; dissipation changes only where erasure changes (Landauer/Bennett). So "only faster" unless the schedule erases less.
- **OWED (mint: an energy-per-step counter)**: a per-run instrument to make the claim measurable (Fig 6 :26 "instruments extend what can be represented at all").
- **GAP**: no figure line fixes the machine model's energy currency.
- **Outside verdict: CHANGES.** It is not of the self-certification family at all. Per Fig 8 :40-41, budget-unreachability is remedied by more search / an import, not by another atom. It moves to OWED/HELD.

### Row 2 - Q1 R29: "Does the energy account of inversion close on any one frame?"
- Restated: no single frame certifies a closed energy account for inversion.
- **UNREACHABLE (reading: no sealed room)**. Fig 9 :44 "no frame is a sealed room."
- **HELD** from outside: the *composite* frame (system ⊗ environment) closes the account to a budget - heat is carried away, so the account closes when the boundary includes the environment.
- **OWED (mint: a gauge-fixing convention - the II2 mint)** that names the boundary at which the account is closed.
- **UNREACHABLE (reading: exact closure)**: zero-slack closure survives every frame change (Fig 9 :44). This is the genuine-limit core.
- **Outside verdict: MIXED.** The self-certification part changes (an auditor frame closes it to a budget); the exact-closure part does not.

### Row 3 - Q2 R15: "Is the space of all algorithms the reservoir, and is a hardness proof a claim the reservoir cannot make about itself?"
- Restated: from *the algorithm space*, "no algorithm cools below the floor" is not certifiable.
- **UNREACHABLE (reading: self-certification by the algorithm space)**. Fig 8 :34, :37.
- **HELD** from outside: the class is definable; the floor statement is a Π2 arithmetic sentence, absolute between transitive models (Aaronson: "P ≠ NP ... is a Π2-sentence").
- **OWED (mint: a Π2 proof from named axioms, or a witness algorithm, or a reduction)**. Not independent by forcing (Shoenfield).
- **UNREACHABLE (reading: the certifying frame's own metaframe)**: whatever proves it, that frame cannot prove its own consistency (Fig 8 :34). This is the *next-level* residue, not the row.
- **GAP**: the row bundles "is the reservoir" (a definition) with "cannot make the claim" (a limit). Split (Fig 9 :4-5).
- **Outside verdict: CHANGES** from UNREACHABLE to OWED, with a new UNREACHABLE minted one level up.

### Row 4 - Q3 row 16: "Can the prover certify that no inversion exists?"
- Restated: from *the prover's own frame*, a certificate of non-inversion is not producible.
- **UNREACHABLE (reading: prover-internal)**. Fig 8 :39.
- **GAP first**: the row bundles two questions - "no inversion at all" (a collision / injectivity fact, decidable) and "no efficient inversion" (a hardness statement, Π2). Fig 9 :4-5 says split before searching.
- **HELD** from outside for the first: a collision is a finite witness.
- **OWED (mint: a non-existence proof or a reduction)** for the second.
- **UNREACHABLE (reading: absence from failed search)**: Fig 8 :39 stands - finding nothing is not a proof of absence, in any frame.
- **Outside verdict: CHANGES** (to OWED/HELD after a split), keeping Fig 8 :39 as a caution.

### Row 5 - Q4 I5: "Can the observer's frame certify the entropy it also defines?"
- Restated: from *the observer's frame*, entropy it defines is not certifiable.
- **UNREACHABLE (reading: frame-internal)**. Fig 1 :27.
- **OWED (mint: an independent entropy witness - a partition-indexed entropy term (I2) plus a frame-to-frame entropy-transfer bond (II5))**.
- **HELD** from outside: a *second, independent* observer can measure it (Fig 6 :23; Fig 2 :31-32). Independence is the condition, not an afterthought.
- **UNREACHABLE (reading: single frame)**: no one frame certifies it - true, and it is the recursion of Fig 8 :34, not the row.
- **Outside verdict: CHANGES** from UNREACHABLE to OWED; the residue is "no single frame," which is a placement, not a wall.

### Row 6 - Q4 III4: "Does a proof of irreversibility need a frame the process cannot reach?"
- Restated: from *inside the reversible microstate dynamics*, the arrow is not certifiable.
- **UNREACHABLE (reading: process-internal)**. Fig 8 :34.
- **HELD** from outside: the answer to the yes/no question is **yes**, and the metaframe exists - statistical mechanics derives the arrow from coarse-graining and typicality, outside the reversible dynamics.
- **Outside verdict: CHANGES to HELD.** This is the cleanest flip: the row asked whether a metaframe is needed, and the UNREACHABLE was only the process-internal reading. From outside, the answer to the question is held. The next-level residue (the metaframe's own consistency, Fig 8 :34) belongs to the metaframe, not to the arrow.

### Row 7 - Q4 III5: "Can the function's frame certify its own one-wayness?"
- Restated: from *f's frame alone*, one-wayness is not certifiable.
- **UNREACHABLE (reading: function-only)**. Cited Fig 8 :37.
- **Strain test on the citation**: Fig 8 :37 governs whether a system proves an object *exceeds its own complexity*. One-wayness is about inverter failure, not f's Kolmogorov complexity. The figure line governs a different quantity → the domain is misread, and by the WATSON rule the row must be re-censused rather than kept.
- **HELD** from outside: one-wayness is Π2 ("for all poly-time A, exists x, A fails on f(x)"), absolute, definite truth value (Aaronson).
- **OWED (mint: a Π2 proof from named axioms, or a reduction to a hardness assumption)**.
- **Outside verdict: CHANGES** from UNREACHABLE to OWED. The Chaitin limit survives only for the *complexity* claim, which is not this claim.

### Summary of the seven
| row | family | outside verdict |
|---|---|---|
| R06 | budget | CHANGES → OWED/HELD |
| R29 | sealed-room limit + self-cert | MIXED (budget closes; exact closure stands) |
| R15 | self-certification | CHANGES → OWED (+ next-level UNREACHABLE) |
| row 16 | self-certification (bundled) | CHANGES → OWED/HELD after split |
| I5 | self-certification | CHANGES → OWED |
| III4 | self-certification | CHANGES → HELD |
| III5 | self-certification (mis-cited) | CHANGES → OWED |

---

## VERDICT

From the figures: **five of the seven change** (R15, row 16, I5, III4, III5), **one is reclassified** (R06 - budget, not a limit), and **one is split** (R29 - the budget account closes from outside, exact closure does not). **None survives in its original form as a genuine in-principle limit.** The only genuine-limit cores that survive are (a) R29's exact closure (Fig 9 :44) and (b) a *new* UNREACHABLE at the next level, which every certifying frame inherits: it cannot certify its own consistency or its own limit (Fig 8 :34, :37). That is the recursion - the count of walls is not reduced to zero; the wall moves up one level and changes identity.

The three-level distinction the question asks for, kept separate:
- **L1 unreachable by this frame** - the seven rows. Changes when the frame changes. This is what they were.
- **L2 unreachable by any proof technique we recognize** - relativization (BGS 1975), natural proofs (Razborov-Rudich), bounded-arithmetic unprovability (Razborov 1995; Pich-Santhanam 2021). A statement about the toolkit, relative to a named theory; it moves when the toolkit moves. Fig 8 :40-41 names this level and refuses to read it as L3.
- **L3 unreachable in principle** - Gödel/Tarski/Chaitin for a system's *own* metaframe. Survives every frame change, exactly because it is always about the frame that is doing the certifying, never about the object below it.

The seven rows were L1. The world's barrier results are L2. Only the metaframe residue is L3. Reading L1 as L3 is the error the re-census removes; reading L2 as L3 is the error the barrier literature itself warns against.

On Π2 and the corridor (question 3): because the floor/one-wayness statement is Π2 (arithmetic), it is absolute between transitive models. So it has a definite truth value, and it cannot be made independent by forcing - "independent" would be of the true-but-unprovable kind, not the CH kind. What the corridor may use: (i) refuse any argument of the form "it is independent, hence unfalsifiable"; (ii) forbid forcing-style independence arguments; (iii) require any unprovability claim to name its axiom system, since unprovability is theory-relative (Oliveira 2025). What it may not use: any inference to *which* side is true, or any lower bound. Independence claims also carry algorithmic consequences (Aaronson's magnification quote), so they are not free.

**Cost if wrong:** moderate. If a row is actually L3 and this re-census moves it to OWED, the corridor spends effort on an unreachable target; if a row is actually L1 and stays UNREACHABLE, the corridor forfeits a reachable import.
**Undoable:** yes. The re-census changes labels, not the record; rows can be relabelled from the evidence.
**Reversed by:** (a) a figure line placing one of these rows at L3 (a Chaitin-type quantity that is really the row's), (b) a demonstration that the mathematical frame shares the algorithm space's evidence pool so completely that it is not an outside frame at all (which would restore the UNREACHABLE label but for the independence reason, not the metaframe reason), or (c) a proof that one row's Π2 statement is equivalent to a consistency statement.

---

## SOURCES

- Baker, T., Gill, J., Solovay, R. "Relativizations of the P =? NP Question." *SIAM Journal on Computing* 4(4), 1975. https://epubs.siam.org/doi/10.1137/0204037
- Razborov, A. A. "Unprovability of lower bounds on circuit size in certain fragments of bounded arithmetic." *Izvestiya: Mathematics* 59(1):205, 1995. https://iopscience.iop.org/article/10.1070/IM1995v059n01ABEH000009
- Pich, J., Santhanam, R. "Strong co-nondeterministic lower bounds for NP cannot be proved feasibly." *STOC 2021*, pp. 223-233. https://dl.acm.org/doi/10.1145/3406325.3451117
- Oliveira, I. C. "Meta-Mathematics of Computational Complexity Theory." *SIGACT News* complexity column; ECCC TR25-041, 2025. https://eccc.weizmann.ac.il/report/2025/041/download
- Aaronson, S. "P =? NP." Survey, ECCC TR17-004, 2017 (and 2003/2005 versions). https://www.scottaaronson.com/papers/pnp.pdf ; earlier: https://janos.cs.technion.ac.il/COURSES/238900-13/Papers/Is_P_Versus_NP_Formally_Independent_Scott_Aaronson.pdf
