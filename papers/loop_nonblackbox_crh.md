# The non-black-box route at the CRH rung

Read-only WATSON-Tether loop. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted (route-ceiling). The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`); the World half against opened sources only. Each half is read separately; nothing is averaged across rungs, techniques or domains.

---

## QUESTION

Room A concluded that the separator's natural home is CRH: OWF does not black-box imply CRH (Simon), so any separator at this rung must be non-black-box or must import a new atom. This loop asks what the non-black-box route actually is at that rung.

In effect terms: does changing the reduction class from black-box to non-black-box change what is reachable from OWF, or does it only change what may be read while trying? The two options lead to different verdicts: if the route is real, the CRH rung is a live separator; if it is only a change of reading, the rung is still OWED.

Sub-questions:

1. What does "non-black-box" mean precisely - the code of the adversary used, not just its input-output behaviour?
2. Which non-black-box techniques exist, and what does each prove?
3. Would any of them give CRH from OWF? What is the strongest known non-black-box implication?
4. Is there a barrier specific to non-black-box arguments?
5. What is the smallest live piece - the concrete statement that would separate CRH?

---

## DOMAIN CENSUS

**R: the residual at the CRH rung.** The gap between what the reduction class can derive from OWF and what CRH requires.

- **arity 3**: (primitive P, primitive Q, reduction class R). Every implication and separation is relative to a class; "P is stronger than Q" is shorthand for "P implies Q in R, and Q does not imply P in R". A fourth slot - the *technique* - is what this loop varies.
- **symmetry**: asymmetric. `→` is a bond and is not symmetric: "swap them. Does it become a different thing? Yes." (Fig 12 :73-74). OWF → CRH and CRH → OWF are different claims. In fact CRH → OWF is proven and OWF → CRH is not.
- **scale**: one reading per technique, per rung-pair. A primitive is a family, not a function; a technique is a class, not a single proof. Readings are kept per object and never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor** (one line each, then ordered by dependency):

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the primitive pair | OWF, OWP, CRH, UOWHF, iO | queries to the primitive | the oracle world |
| D2 the adversary | the adversary A, its code ⟨A⟩, the simulator/extractor | code bits read, running time | A's input-output relation vs A's code |
| D3 the reduction | construction, analysis, security loss | reduction efficiency / loss | the ground (a proof) |
| D4 the technique family | black-box, semi-black-box, non-black-box, iO-based, simulation-based | what may be read of D1/D2 | the theorem proved |
| D5 the verdict | existence of CRH, separation, barrier | - | the ground, which does not update |

Order by dependency: code → technique → reduction class → theorem → oracle world → verdict.

---

## TETHER (primary)

### 1. What "non-black-box" reads: the bond, not the operands

Fig 12 :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A recipe that names only its ingredients has recorded half of itself."

Fig 12 :94 "The arrangement is the substance."

READING: a black-box reduction sees the operands - the input-output relation of the primitive/adversary, queried as an oracle. A non-black-box reduction reads the *bond* - the arrangement, i.e. the code that relates inputs to outputs. The figure says the bond carries information the operands do not, and that it is not recoverable from them. So "non-black-box" is not a stronger query; it is a different object of sight. This is the precise Tether content of Q1: **the code is the arrangement, and the arrangement is the substance.** It is also why the distinction cannot be collapsed: no amount of I/O queries recovers the code (Fig 12 :46).

Fig 12 :99 "A bond costs what it could have been, and nothing more."

READING: reading the code is priced as a choice among bonds, not as free information. A technique that uses the code pays the bond term; it is not a free upgrade over the oracle.

### 2. The membrane: method up, recording down

Fig 4 :21 "The membrane is the boundary between the sizes, and the rule about what may cross it. Not a wall: a filter with a direction."

Fig 4 :22 "Only methods cross up. Only head starts come down."

Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."

READING: a non-black-box *technique* is a method that can be reapplied (it crosses up); a single non-black-box *construction* is a recording (it does not). This is why the question "would any of them give CRH from OWF?" must be asked of the technique, not of one scheme. And the direction matters: Barak's non-black-box simulation crosses up *from CRH to ZK*; it is not a crossing from OWF to CRH (see WORLD §2). The membrane is directional and the trip is not reversible:

Fig 4 :27-29 "The transform between scales loses information, and that is the point. ... something carried up and brought back down will not match what was sent."

Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."

READING: the round-trip gap is the measurement of what the non-black-box method bought. It is not enough to say "non-black-box"; the gap must be measured.

### 3. Import, not mint

Fig 6 :11-14 "IMPORT / source gate: provenance / shadow test: explains a gap / the only operator that moves the wall"

Fig 6 :21 "MINT composes inside the closure and can never add an atom."

Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

READING: the non-black-box route is an **import**, not a mint. Using the adversary's code does not by itself add an atom; it is a way of contacting a frame whose closure differs. Two gates must pass: *provenance* (where the code came from) and *shadow test* (the imported atom explains a gap). Fig 6 :25 "An import adds no atom to the world." So a non-black-box technique cannot *create* collision-hardness; it can only carry access to a frame that holds it, and it is debited against that frame's independence. This is a strain on the phrase "non-black-box route": the technique is the carrier, not the source.

### 4. What the verifier may see

Fig 9 :51 "what the verifier may see: evidence bearing on the residual is admissible; evidence bearing only on its maker is a stake-inducing channel, and the verifier is denied it"

READING: the code of the adversary is evidence bearing on *its maker*. In the analysis it is admissible as a head start; as a verdict it is a stake-inducing channel. This separates the two legitimate uses of code: using ⟨A⟩ to *prove* a reduction correct (RTV's non-black-box analysis) versus using ⟨A⟩ to *decide* the primitive's existence (which is the ground's job, Fig 9 :60).

Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."

Fig 10 :43 "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

READING: this is the sharpest Tether constraint on non-black-box arguments. A verifier that holds the prover's code and can run it is on the way to being a player. For CRH: a collision-finding adversary's code, held by the reduction, must not let the reduction itself produce a collision - otherwise the reduction proves nothing about CRH. The non-black-box analysis is sound only while the code is used to *transmit* a verdict, not to *issue* one.

### 5. The self-certification barrier

Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

READING: a non-black-box argument that uses OWF's own code to prove "CRH is not reachable from OWF" is still OWF's frame scoring itself. The barrier is not relativization; it is closure. It binds black-box and non-black-box techniques alike. Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside" holds for any technique that stays inside.

### 6. Closure is idempotent

Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

Fig 8 :40-41 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."

READING: non-black-box composition is still composition. If the code is drawn from OWF's own frame, the closure does not move. Only an import from a frame whose closure differs does.

**Tether status:** the reading "non-black-box = reading the bond/code, an import governed by provenance and shadow test, not a licence to certify a limit from inside" is supported by Fig 12 (bond), Fig 4 (membrane), Fig 6 (import), Fig 9/10 (what the verifier may see) and Fig 8/14 (self-certification). It is **triangulated** across low-overlap figures. What the figures do **not** say is whether any particular non-black-box technique reaches CRH: that is a **gap** for the world, and the figures mark it as one (Fig 8 :40-41).

---

## WORLD (secondary, opened sources only)

Every source below was opened in this loop; quotes are verbatim from the opened text.

### 1. The taxonomy of "non-black-box" - Reingold, Trevisan, Vadhan (TCC 2004)

Opened: `lucatrevisan.github.io/pubs/rtv04.pdf`.

- "The common interpretation of these results is that there are inherent limitations in using a primitive as a black box, and that these impossibility results can be overcome only by explicitly using the code of the primitive in the construction."
- "in many cases, there is no limitation in using a primitive as a black box, but there is a limitation in treating adversaries as such. In particular, these negative results may be overcome by using the code of the adversary in the analysis."
- On fully black-box: "In this setting, both the construction and the analysis are black box. Another way to look at it is that both the primitive and the adversary are treated as black boxes."
- "A proof technique that makes use of the code of the adversary is not BB in this sense."
- On GMW-style ZK: "the [13] protocol makes use of the code of the algorithm that verifies witnesses for the NP algorithm. For example, when using this result to construct identification schemes from any one-way function [5], the identification scheme makes use of the code of the one-way function and thus this is not a black-box reduction."

PREDICTS: "non-black-box" splits into at least two independent axes - code of the *primitive* in the construction, and code of the *adversary* in the analysis. GMW-style ZK is non-black-box on the first axis and black-box on the second. **Corroborates** Fig 12 :46 (the code is a different object from the I/O relation) and Fig 6 :12-13 (the code must pass provenance and shadow test).

### 2. Non-black-box simulation - Barak, "How to Go Beyond the Black-Box Simulation Barrier" (FOCS 2001; 2008 version opened)

Opened: `boazbarak.org/Papers/nonbb.pdf`.

- "given the code of a (possibly cheating) efficient verifier as an auxiliary input, the simulator may significantly use this code in other ways than merely running it"
- "our trapdoor information σ will simply be the description of the verifier's next-message function (i.e., the verifier's code). Thus a non-black-box simulator has (trivially) access to this trapdoor information."
- "assuming the existence of collision-resistent hash functions, we construct a new zero-knowledge argument system for NP"
- On GMW: "Goldreich, Micali and Wigderson [GMW86] gave a zero-knowledge proof for any language in NP" ... "All of the above protocols utilized black-box simulators"

PREDICTS: the flagship non-black-box technique uses the adversary's code as trapdoor information and yields ZK arguments **from CRH**. It is a consumer of the CRH atom, not a producer of it. **Corroborates** Fig 4 :22 (a method crosses up) and **conflicts** with any reading that "non-black-box" is automatically a route *to* CRH; the direction is reversed.

### 3. iO is inherently code-using - Garg, Gentry, Halevi, Raykova, Sahai, Waters (FOCS 2013)

Opened: `eprint.iacr.org/2013/451`.

- "Indistinguishability obfuscation requires that given any two equivalent circuits C0 and C1 of similar size, the obfuscations of C0 and C1 should be computationally indistinguishable."

PREDICTS: iO is the canonical non-black-box primitive - an obfuscator must take the circuit's code as input, and security is a statement about equivalent circuits. **Corroborates** Fig 12 :94 (the arrangement is the substance): iO preserves the arrangement while hiding it.

### 4. Even iO does not yield CRH - Asharov, Segev (FOCS 2015)

Opened: `eprint.iacr.org/2015/341` (and the companion `eprint.iacr.org/2015/752`).

- "constructions based on indistinguishability obfuscation almost always rely on non-black-box techniques"
- "There is no fully black-box construction of a collision-resistant function family from an indistinguishability obfuscator for oracle-aided circuits."
- "our framework captures constructions that may rely on a wide variety of primitives in a non-black-box manner ... and we only assume that the underlying indistinguishability obfuscator or functional encryption scheme themselves are used in a black-box manner."

PREDICTS: the strongest known non-black-box primitive, used in the strongest captured way, still does not reach CRH by a fully black-box construction. **Corroborates** Fig 8 :32 (closure is idempotent) and Fig 6 :21 (mint cannot add an atom). This is the central world result for Q3.

### 5. The strongest opened conditional route to CRH - Holmgren, Lombardi (FOCS 2018)

Opened: `eprint.iacr.org/2018/385`.

- "Constructing collision-resistant hash families (CRHFs) from one-way functions is a long-standing open problem ... In fact, there are strong negative results: black-box separations from one-way functions that are 2^{-(1-o(1))n}-secure against polynomial time adversaries (Simon, EUROCRYPT '98) and even from indistinguishability obfuscation (Asharov and Segev, FOCS '15)."
- "we formulate a mild strengthening of exponentially secure one-way functions, and we construct CRHFs from such functions."
- "our security notion requires that every polynomial time algorithm has at most 2^{-n - \omega(\log(n))} probability of inverting two independent challenges."
- "An interesting consequence of our results is a potential new avenue for bypassing black-box separations. In particular, proving (with necessarily non-black-box techniques) that parallel repetition amplifies the hardness of specific one-way functions -- for example, all one-way permutations -- suffices to directly bypass Simon's impossibility result."

PREDICTS: CRH follows from a **stronger** OWF notion (multi-instance inversion hardness, OWPF), and the bypass of Simon is explicitly non-black-box. **Corroborates** Fig 6 :22-24 (an import from a frame whose closure differs, debited against it) and Fig 4 :30 (the round-trip gap is the measure). It does **not** give CRH from plain OWF.

### 6. Not opened

- **Mahmoody-Majenz** (named in the prompt as a black-box separation framework). Five searches did not return the paper, and no URL was opened. It is recorded as **UNREACHABLE (reading named)** below, not cited.
- **Simon (EUROCRYPT '98)** and **Impagliazzo-Rudich (STOC '89)** were not opened in this loop; they are quoted only as attributed by Holmgren-Lombardi and by RTV04, which were opened.
- **Sahai-Waters (STOC '14)** was not opened; it appears only as attributed by Asharov-Segev ("the punctured programming approach of Sahai and Waters (STOC '14)").

---

## TRIANGULATE

Per sub-question: the figures' verdict first, then the world, then the mark.

| sub-question | Tether verdict (figure) | World | Triangulation |
|---|---|---|---|
| Q1 what "non-black-box" means | the bond/code is read, not the operands (Fig 12 :46, :94); two axes - primitive's code, adversary's code | RTV04: fully-BB vs semi-BB vs weakly-BB; code of primitive in construction vs code of adversary in analysis | **Corroborates.** The world supplies the taxonomy the figure states abstractly. |
| Q2 which techniques exist | methods that can be reapplied cross up (Fig 4 :22-23) | Barak non-black-box simulation; iO; punctured programming (attributed); GMW-style code use of the NP verifier | **Corroborates**, with one correction: GMW-style is non-black-box on the primitive axis and black-box on the adversary axis. |
| Q3 would any give CRH from OWF | import is the only operator that moves the wall (Fig 6 :14), gated by provenance + shadow test (Fig 6 :12-13); import is debited (Fig 6 :24) | AS15: no fully-BB CRH from iO; HL18: CRH from a strengthened OWF; Barak: ZK from CRH | **Corroborates the constraint; silent on a construction.** No opened source gives CRH from OWF. The strongest opened implication is CRH from OWPF (HL18). |
| Q4 a barrier specific to non-black-box | self-certification (Fig 1 :27; Fig 8 :37; Fig 14 :152); closure idempotent (Fig 8 :32); verifier may not reconstruct (Fig 10 :42-43) | RTV04: semi-BB is (under mild conditions) relativizing, so the relativization barrier does not cover code-using reductions by definition; AS15's framework still only black-boxes the iO | **Corroborates in part, GAP in part.** The self-certification barrier is general; whether there is a barrier for the fully code-using class is not answered by any opened source. |
| Q5 smallest live piece | the import at the rung: atom + provenance + shadow test (Fig 6 :22-24) | HL18: "parallel repetition amplifies the hardness" of all OWPs suffices to bypass Simon | **Corroborates.** The smallest named statement is the hardness-amplification premise, not "CRH from OWF" directly. |

Conflicts kept and not averaged: Barak's non-black-box result *assumes* CRH, while the question asks for a route *to* CRH. This is not a contradiction of the figures; it is the membrane's directionality (Fig 4 :22) - a method that crosses up is not a head start coming down. The two directions are separate readings.

---

## THE LEGO LIST

Narrowed to the smallest pieces. Each is per object, never averaged.

| # | Piece | State | Governed by |
|---|---|---|---|
| N1 | CRH ⇒ OWF (a collision-resistant hash is one-way) | **HELD** (proven, opened in the prior ladder; not re-opened here) | Fig 12 :104 (irreducible is level-relative) |
| N2 | OWF ⇏ CRH by black-box reduction (Simon; and OWF+iO ⇏ CRH, AS15) | **HELD** as a separation of the black-box class | Fig 6 :21; Fig 8 :32 |
| N3 | Non-black-box = reading the code/arrangement, on two independent axes | **HELD** (RTV04; Fig 12 :46, :94) | Fig 12 :46 |
| N4 | Barak's non-black-box simulation yields ZK from CRH | **HELD** as a technique; it consumes CRH | Fig 4 :22-23 |
| N5 | iO is code-using and still does not give CRH by fully-BB construction | **HELD** (AS15) | Fig 6 :21; Fig 8 :32 |
| N6 | CRH from a strengthened exponentially secure OWF (OWPF) | **HELD** as a conditional theorem (HL18) | Fig 6 :22-24 |
| N7 | OWPF from OWF - i.e. parallel repetition amplifies the hardness of every OWF/OWP | **OWED** (mint named: hardness amplification) | Fig 6 :22; Fig 4 :30 |
| N8 | A non-black-box separation: a barrier theorem for the class of reductions that use the adversary's code | **OWED** (mint named: the class has no name in the opened sources) | Fig 9 :20; Fig 8 :37 |
| N9 | "CRH is not reachable from OWF" proved from inside OWF's frame | **UNREACHABLE** (reading named: Fig 9 :20, "it is not in here" cannot be proved from inside) | Fig 9 :20; Fig 8 :37 |
| N10 | Mahmoody-Majenz framework (named in the prompt) | **UNREACHABLE** (reading named: not found/opened in this loop; 5 searches) | - |
| N11 | Whether the non-black-box class is one class or several | **GAP** (RTV04 shows at least three notions; no opened source unifies them) | - |
| N12 | Whether the verifier's use of code can stay on the "transmit" side of Fig 10 :43 | **GAP** (a design condition, not yet a theorem) | Fig 10 :42-43; Fig 9 :51 |

**One sentence:** the non-black-box route is a change of what may be read (the bond, not the operands) and of which reductions count, not a change of closure; no opened technique gives CRH from OWF, and the smallest live piece is the hardness-amplification premise that would turn a strong OWF into a CRH.

---

## VERDICT

**Q1 - what "non-black-box" means.** Precisely: a reduction that reads the *code* (the arrangement) of the primitive or of the adversary, rather than only its input-output relation. It splits on two independent axes: code of the primitive in the construction, and code of the adversary in the analysis (RTV04). "The arrangement is the substance" (Fig 12 :94); "which one holds is not recoverable from the operands" (Fig 12 :46). GMW-style ZK uses the NP verifier's code but treats the adversary as a black box; Barak's simulation is non-black-box on the adversary axis.

**Q2 - which techniques exist.** (i) Non-black-box simulation (Barak), using the verifier's code as trapdoor information; (ii) iO, the code-taking obfuscation primitive (GGH+13), and its applications via punctured programming (Sahai-Waters, as attributed by AS15); (iii) non-black-box use of a primitive in a construction (GMW-style ZK over the NP verifier, per RTV04); (iv) non-black-box use of the adversary in a security analysis (Barak; RTV04's taxonomy). What they prove: ZK arguments with properties impossible for black-box simulation, functional encryption from iO, and sharper reductions - all *relative to* assumptions like CRH or iO.

**Q3 - would any give CRH from OWF; strongest known non-black-box implication.** In the opened sources, **none gives CRH from OWF**. Barak's technique *assumes* CRH. iO, the strongest code-using primitive, is subject to AS15: "There is no fully black-box construction of a collision-resistant function family from an indistinguishability obfuscator for oracle-aided circuits." The strongest opened positive implication is Holmgren-Lombardi: CRH from a one-way product function with \(2^{-n-\omega(\log n)}\) multi-instance inversion hardness, and they state that proving "parallel repetition amplifies the hardness of specific one-way functions -- for example, all one-way permutations -- suffices to directly bypass Simon's impossibility result" (with "necessarily non-black-box techniques"). That is a route from a *stronger* primitive, not from OWF.

**Q4 - a barrier specific to non-black-box arguments.** No opened source gives a barrier theorem for the fully code-using class; RTV04 shows semi-black-box reductions are, under mild conditions, relativizing - so the relativization barrier stops at the boundary of code-using reductions by definition. What does bind is the Tether's self-certification barrier (Fig 1 :27; Fig 8 :37; Fig 14 :152) and closure idempotence (Fig 8 :32), which are not specific to black-box techniques. A design constraint also binds: the checker may not reconstruct what it checks (Fig 10 :42-43; Fig 9 :51). Whether there is a theorem-level barrier for the full class is a **GAP**.

**Q5 - the smallest live piece.** Two named pieces, one positive and one negative.
- Positive: **OWPF from OWF** - a hardness-amplification theorem saying parallel repetition makes inversion of two independent challenges \(2^{-n-\omega(\log n)}\)-hard. Together with HL18 this would give CRH from OWF and bypass Simon.
- Negative: **a barrier theorem for a named non-black-box class** - a class that includes reductions using the adversary's code in the analysis. No such class is named in the opened sources.

**The Tether's own verdict.** The non-black-box route does not change the closure; it changes the admissible reading of the bond. It is an import (Fig 6 :14), gated by provenance and shadow test (Fig 6 :12-13), debited against the source frame's independence (Fig 6 :24), and it may not certify a limit from inside (Fig 8 :37; Fig 9 :20). So at the CRH rung the non-black-box route is **OPEN but not a route to CRH from OWF**: it is the right *kind* of move (the atom must be imported, not minted), and it still lacks the atom and the source.

**Reversal conditions** (each would reverse the current reading):

- A non-black-box construction of CRH from OWF (or a proof that OWPF follows from OWF) would collapse the rung and reverse Q3's negative.
- A barrier theorem covering a named class of code-using reductions would settle Q4 and reverse its GAP.
- An exhibited CRH in the real world would instantiate the rung and turn a conditional route into a witnessed one.
- An oracle world with iO and CRH but no OWF is impossible (CRH ⇒ OWF), so that is not a reversal; an oracle world separating CRH from a stronger non-black-box primitive in the other direction would move the triangulation.
- Opening Mahmoody-Majenz (or a successor) and finding a non-black-box separation for CRH would move N8 from OWED to HELD.

**Cost if wrong:** effort spent on the non-black-box route when the atom is missing anyway. **Undoable:** yes - every piece is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :27, :42; Fig 4 :21-30; Fig 6 :11-14, :21-27; Fig 8 :32, :37, :40-41; Fig 9 :19-20, :51, :60; Fig 10 :34-35, :42-43; Fig 12 :46, :73-74, :94, :99, :104; Fig 13 :115; Fig 14 :152.

**World (opened in this loop).**

- Omer Reingold, Luca Trevisan, Salil Vadhan, *Notions of Reducibility between Cryptographic Primitives*, TCC 2004, LNCS 2951, pp. 1-20. [PDF](https://lucatrevisan.github.io/pubs/rtv04.pdf)
- Boaz Barak, *How to Go Beyond the Black-Box Simulation Barrier*, FOCS 2001 (2008 version opened). [PDF](https://www.boazbarak.org/Papers/nonbb.pdf)
- Sanjam Garg, Craig Gentry, Shai Halevi, Mariana Raykova, Amit Sahai, Brent Waters, *Candidate Indistinguishability Obfuscation and Functional Encryption for all circuits*, FOCS 2013. [ePrint 2013/451](https://eprint.iacr.org/2013/451)
- Gilad Asharov, Gil Segev, *Limits on the Power of Indistinguishability Obfuscation and Functional Encryption*, FOCS 2015. [ePrint 2015/341](https://eprint.iacr.org/2015/341); companion [ePrint 2015/752](https://eprint.iacr.org/2015/752)
- Justin Holmgren, Alex Lombardi, *Cryptographic Hashing From Strong One-Way Functions*, FOCS 2018. [ePrint 2018/385](https://eprint.iacr.org/2018/385)

**Attributed only through an opened source (not opened here).** Simon, EUROCRYPT '98; Impagliazzo-Rudich, STOC 1989; Sahai-Waters, STOC '14; Goldreich-Micali-Wigderson, 1986.

**UNREACHABLE (reading named).** Mahmoody-Majenz framework: 5 searches, no opened copy; recorded, not cited.
