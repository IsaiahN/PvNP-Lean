# WATSON-Tether loop: iO from the lattice assumptions (the JLS route)

Date: 2026-12-15. Read-only loop spawned by another session. This file is the only thing written. No record edits, no commits, no builds.

Mode: WATSON (world and tether search). The Tether figures are PRIMARY and decide; the world corroborates. No claim about P vs NP is made or implied. No lower bound against any circuit class is attempted. Readings are per object, never averaged.

---

## QUESTION

In effect terms. The abstract claim "iO exists" is not held directly. The JLS route holds it through four (or three) assumptions: if those assumptions are hard, iO exists.

The question splits into three, because they have different grounds:

1. **Does the assumption set already imply OWF?** If it does, then the JLS theorem is a route to OWF *from the assumptions*, not a route to OWF *from iO*.
2. **What does a proof of iO from these assumptions deliver to the ladder iO -> OW -> P!=NP?** Which edge of the ladder does it actually close, and which does it leave open?
3. **Is this the only viable path?**

What each answer leads to: if (1) is yes, then the JLS line and the OWF line are two terms above one imported base, not a chain. If (2) shows the iO -> OW edge is not closed, the ladder is a diamond, not a chain. If (3) is "no, and cannot be proved from inside", then the route is one import among several, and "only" is a verdict no frame can issue about itself.

---

## DOMAIN CENSUS

### R: arity, symmetry, scale

- **Arity.** The JLS statement is not binary. It is a conjunction of assumption-atoms producing one term: (A1, A2, A3, A4) ⇒ iO. The bond among the assumptions is `+`, symmetric: "both hold at once" (Fig 12 :56-59). The bond from the assumption set to iO is `⇒`, production, not symmetric: "A produces B; B did not exist before" (Fig 12 :76-79).
- **Symmetry.** The second edge, iO ⇒ OWF, is also `⇒` and also not symmetric. iO does not produce OW in the opened record; OW is an independent atom. The bond matters: under a symmetric bond the order is free; under `⇒` it is not, so "assumptions ⇒ iO" and "iO ⇒ assumptions" are different substances (Fig 12 :92-94).
- **Scale.** Asymptotic in the security parameter λ, measured in subexponential advantage. One reading per assumption, one per arrow. No averaging across the four: a conjunction is only as good as each conjunct, and Fig 1 :19 is explicit: "The residual is indexed by object slot, not aggregated."

### Domains by actors / currency / anchor

| # | Domain | Actors | Currency | Anchor |
|---|---|---|---|---|
| D1 | The JLS theorem | LWE, LPN, NC0 PRG, DLIN (or SXDH, per version) as inputs; iO as output | subexponential distinguishing advantage | each assumption's own game (a frame, not the ground) |
| D2 | Assumption ⇒ OWF | PKE, PRG, OWF | polynomial-time reductions | the proved implication |
| D3 | The ladder iO ⇒ OW | iO, OWF, plus the extra hypothesis the conditional needs | black-box reductions and oracle worlds | the literature's conditional, not the ground |
| D4 | OW ⇒ the bottom question | OWF, P, NP | worst case vs average case | none reachable here: whether OW exist is the ground |
| D5 | Competing iO routes | multilinear maps, JLS assumptions, the degenerate canonical-form world | description bits vs actions | real security, which no opened source settles |

### Dependency order

D1 -> D2 -> D3 -> D4, with D5 read in parallel. A reading below a break is a reading of nothing (Fig 3 :18, :22-23), so D1's atom list must be fixed before D3 is read - and it is not fixed (see WORLD).

---

## TETHER (primary)

Source: `watson/FIGURES_TEXT.md`, quoted verbatim as `Fig N :line`.

### 1. What the JLS line is: an import, not a mint (Fig 6)

> Fig 6 :21 "MINT composes inside the closure and can never add an atom."

> Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

> Fig 6 :25 "An import adds no atom to the world."

> Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."

READING. JLS is exactly an import: it adds LWE/LPN/NC0/DLIN as atoms and expands the closure of iO. Fig 6 :25 is the load-bearing line: the import does not make iO exist in the world, it makes iO *reachable* from atoms the frame now holds. And Fig 6 :24 prices the route: if any one conjunct is false, the iO construction falls harder than a bare assumption would. This is the per-object reading of a conjunction.

### 2. The guards: usable is not settled (Fig 5)

> Fig 5 :19-26 "the three guards, all of which must pass / is there anything to explain? / the gap has real mass somewhere / can we even build this term? / it composes from what we already have / is it actually new? / it is not already in the library / and then: does the new term cost less to state than the confusion it removes?"

> Fig 5 :33 "The three guards are a product, not a checklist."

> Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting."

> Fig 5 :43 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."

> Fig 5 :69 "AMENDMENT · settling is necessary for a term to be composed over, and it is not sufficient."

> Fig 5 :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one."

> Fig 5 :72 "a library that grows is not a reach that grows."

READING. The JLS iO passes the "build" guard (it composes from the assumptions) and the "new" guard (iO was not in the library). It does not pass the "settled" test: the ground - whether LWE/LPN/NC0/DLIN are actually hard - has not paid. Fig 5 :69-72 is the exact verdict on "a proof of iO from assumptions": it makes iO *usable* (many things compose over it), not *settled*. A growing library of iO applications is not a growing reach toward iO existing.

### 3. The bond and the two currencies: assumption -> iO and iO -> OWF are different substances (Fig 12)

> Fig 12 :42 "(k+1)·log₂(|atoms|+1)  +  (k−1)·log₂(|bonds|)"

> Fig 12 :44 "→ the arrangement is priced or it is free"

> Fig 12 :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands."

> Fig 12 :94 "The arrangement is the substance."

> Fig 12 :99 "A bond costs what it could have been, and nothing more."

> Fig 12 :104 "A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world..."

> Fig 12 :106 "Nothing composes over what was never admitted as a part."

> Fig 12 :125 "A composition costs in two currencies, and they do not add."

> Fig 12 :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

> Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

READING. Two arrows are drawn in the JLS story and they are not the same bond. "Assumptions ⇒ iO" is a description-price claim: given the atoms, the construction exists (bits). "iO ⇒ OWF" is a different claim about a different pair, and its status is not carried by the first. Fig 12 :126 is the discipline: the theorem's cost is in bits; whether the assumptions hold is in actions. A proof of iO from the assumptions buys the first currency only. Summing them - "therefore iO gives OW" - is the error :130 names.

### 4. What can be carried across, and what the round trip measures (Fig 4)

> Fig 4 :22 "Only methods cross up. Only head starts come down."

> Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."

> Fig 4 :27 "The transform between scales loses information, and that is the point."

> Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."

> Fig 4 :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

READING. The JLS proof is a method: it can be reapplied to any instantiation of the assumptions, so it crosses up. What comes down is a head start for anyone holding the assumptions. What does NOT cross is a proof that iO produces OW: the round trip assumption -> iO -> OW is not the same as assumption -> OW, and the gap between them is exactly what the ladder would need measured.

### 5. What a frame may not certify about itself (Figs 1, 2, 8, 9, 10)

> Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

> Fig 2 :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks."

> Fig 2 :33 "The anchor must not update."

> Fig 8 :39 "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

> Fig 9 :19 "the witness is always imported"

> Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside"

> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

> Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."

READING. The assumption games are frames; none is the ground. A proof of iO from them cannot be its own witness that iO exists (Fig 1 :27), and no search inside the assumption set can certify that the set is the only route (Fig 8 :39, Fig 9 :20). The oracle/model is a filter for the budget, never a verdict (Fig 9 :60). Fig 10 :42 applies to the construction: the JLS proof cannot be checked by a verifier that already holds iO.

### 6. One route among many (Fig 13, Fig 11, Fig 8)

> Fig 13 :90 "One chain is one route through a space that has no last route."

> Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."

> Fig 11 :43 "The habitat is enumerated, never composed."

> Fig 11 :61-62 "The seat's power is asymmetric. Introduction is available; exclusion is not."

> Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."

READING. "The only viable path" is an exclusion claim, and Fig 11 :61-62 says exclusion is not available to the seat. The route inventory can be extended, never closed. Fig 13 :90 says the space has no last route, so "only" is a claim about the current inventory, not about the space. Fig 8 :54 keeps the door open: underivable from where you stand is not unknowable.

### Tether status per domain

- D1 JLS theorem: **triangulated** (Fig 6 :21-24, Fig 5 :69-72, Fig 12 :126 agree from low overlap).
- D2 assumption ⇒ OWF: **triangulated** as a one-way implication (Fig 12 :76-79, Fig 6 :25); the *truth* of the atoms is **gap**.
- D3 iO ⇒ OW: **single-source / gap**: the figures give closure (Fig 6 :21) but no line produces OW from iO.
- D4 OW ⇒ the bottom question: **gap**, as in the prior iO loop.
- D5 route inventory: **single-source**; "only" is **unreachable from inside**.

---

## WORLD (secondary, opened sources only)

The world corroborates; it never overrules. Each source is marked opened (I fetched and read it) or excerpt (only a search excerpt was readable; the document itself could not be opened).

### 1. The JLS theorem and its assumption list

**Opened: Jain, Lin, Sahai, "Indistinguishability Obfuscation from Well-Founded Assumptions", ePrint 2020/1003 (revised 2020-11-12).** Verbatim from the abstract: "we show how to construct indistinguishability obfuscation from subexponential hardness of four well-founded assumptions. We prove: Theorem: ... Assume sub-exponential security of the following assumptions ... - the Learning With Errors (LWE) assumption ... - the Learning Parity with Noise (LPN) assumption ... - the existence of a Boolean Pseudo-Random Generator (PRG) in NC^0 with stretch n^{1+τ} ... - the Symmetric eXternal Diffie-Hellman (SXDH) assumption on asymmetric bilinear groups of order p. Then, (subexponentially secure) indistinguishability obfuscation for all polynomial-size circuits exists."

Note what this revision says: four assumptions, the fourth is **SXDH**, not DLIN, and the theorem is a **conjunction** ("Assume sub-exponential security of the following assumptions"), not a disjunction. The user's premise says "LWE, LPN, NC0 PRG or DLIN"; the paper's theorem is "all of them".

**Excerpt (not opened as a document): STOC'21 version at par.nsf.gov.** The indexed text lists "the DLIN assumption on symmetric bilinear groups of prime order" in place of SXDH.

**Excerpt (not opened): Jain, Lin, Sahai, ePrint 2021/1334.** The abstract says: "Assume sub-exponential security of the following assumptions: - the Learning Parity with Noise (LPN) assumption over general prime fields F_p ... - the Decision Linear (DLIN) ... - ... PRG in NC^0 ... This removes the reliance on the Learning With Errors (LWE) assumption from the recent work of [Jain, Lin, Sahai STOC'21]."

READING. Per object and never averaged: the atom list is version-dependent. The revision I opened uses SXDH; the STOC'21 text uses DLIN; the 2021/1334 text removes LWE. This is not a detail. Fig 6 :24 prices it: a wrong atom costs more than starting from primitives. Fig 5 :72: a library that grows is not a reach that grows.

### 2. LWE ⇒ PKE ⇒ OWF

**Opened: Wikipedia, "Learning with errors"** (citing Regev, J. ACM 56(6), 2009; STOC 2005). "The LWE problem was introduced by Oded Regev in 2005 ... Regev showed that the LWE problem is as hard to solve as several worst-case lattice problems." And: "Regev proposed a public-key cryptosystem based on the hardness of the LWE problem."

**Opened: Papex, "Existence of one-way functions"** (citing Impagliazzo & Luby, FOCS 1989). "Russell Impagliazzo and Michael Luby showed in 1989 that any secure protocol for several standard tasks, among them private-key encryption, authentication, bit commitment and coin flipping, can be converted into a one-way function."

READING. LWE ⇒ PKE (Regev 2005) and PKE ⇒ OWF (Impagliazzo-Luby 1989). The first is an opened secondary statement of Regev's theorem; the second is opened. So LWE implies OWF.

### 3. DLIN ⇒ PKE ⇒ OWF

**Opened: Wikipedia, "Decision Linear assumption"** (citing Boneh, Boyen, Shacham, CRYPTO 2004). "Boneh, Boyen, and Shacham define a public key encryption scheme by analogy to ElGamal encryption ... Further, this scheme is IND-CPA secure assuming that the DLIN assumption holds."

READING. DLIN ⇒ PKE (linear encryption, IND-CPA) ⇒ OWF (Impagliazzo-Luby). So DLIN implies OWF.

### 4. NC0 PRG ⇒ PRG ⇒ OWF

**Opened: Papex, "Existence of one-way functions"** (citing Håstad, Impagliazzo, Levin, Luby, SIAM J. Comput. 28(4), 1999). "Johan Håstad, Impagliazzo, Levin and Luby showed that a pseudorandom generator can be built from any one-way function, so one exists if and only if the other does."

READING. An NC0 PRG is a PRG; a PRG is a OWF (the easy direction of the "if and only if"). So NC0 PRG implies OWF - provided NC0 PRGs exist, which is an assumption, not a theorem.

### 5. LPN ⇒ OWF

**Opened: ECCC TR10-066 (Arora, Ge), abstract.** "In the learning parities with noise problem ... we have access to an oracle ... The goal is to recover u. This task is conjectured to be intractable."

**Excerpt (not opened): Rosen's cryptography notes, chapter 2 (PDF).** On LPN: "for suitable noise rates, its hardness supports public-key encryption ... a regime already sufficient for one-wayness."

READING. The opened abstract confirms LPN is conjectured hard and that it is a *search* problem with a secret; the explicit OWF/PRG construction (Blum et al.) sits in a source I could not open in this loop. Mark LPN ⇒ OWF as **OWED**: believed and standard, not read here. It is not load-bearing for the verdict, because the other conjuncts already imply OWF.

### 6. What iO alone gives

**Opened: Moran, Rosen, "There is no Indistinguishability Obfuscation in Pessiland", ePrint 2013/643.** "We show that if NP ≠ co-RP then the existence of efficient indistinguishability obfuscation (iO) implies the existence of one-way functions."

**Opened: Sahai, Waters, "How to Use Indistinguishability Obfuscation", ePrint 2013/454 (STOC 2014).** "we show the generality of our punctured programs technique by also constructing a variety of core cryptographic objects from indistinguishability obfuscation and one-way functions (or close variants)."

READING. The literature states iO ⇒ OWF only **conditionally** (Moran-Rosen), and uses iO **plus** OWF for its applications (Sahai-Waters). No opened source proves iO ⇒ OWF unconditionally. The reason is definitional: in the world where P = NP, canonical-form obfuscation is iO and no OWF can exist (Papex: OWF existence would prove P ≠ NP). This is the literature's own reason for the conditional, not a claim about which side holds; I make no such claim.

---

## TRIANGULATE

Figures' verdict first, then the world's relation, per object.

| Object | Tether verdict | World | Triangulation |
|---|---|---|---|
| JLS: assumptions ⇒ iO | import, not mint (Fig 6 :21-23); priced by the weakest atom (Fig 6 :24) | JLS theorem, conditional and conjunctive (opened ePrint 2020/1003) | **Corroborates.** The theorem is exactly an import. |
| The atom list | a settled term can be composed over; settling is not sufficient (Fig 5 :69-72) | LWE/LPN/NC0/DLIN vs LWE/LPN/NC0/SXDH vs LPN/DLIN/NC0 | **Corroborates, and the world is worse than the figure:** the atom list is not stable across versions. |
| LWE ⇒ OWF | `⇒` is production, one direction (Fig 12 :76-79) | LWE ⇒ PKE (Regev 2005) ⇒ OWF (Impagliazzo-Luby 1989) | **Corroborates.** HELD. |
| DLIN ⇒ OWF | same | DLIN ⇒ PKE (BBS 2004) ⇒ OWF | **Corroborates.** HELD. |
| NC0 PRG ⇒ OWF | same | PRG ⇔ OWF (HILL 1999) | **Corroborates**, conditional on the existence of NC0 PRGs. |
| LPN ⇒ OWF | same | opened abstract only shows LPN is conjectured hard; construction not opened | **Silent / OWED.** |
| iO ⇒ OW | mint cannot add an atom (Fig 6 :21); nothing composes over what was never admitted (Fig 12 :106) | conditional only (Moran-Rosen 2013); applications assume iO + OWF (SW14) | **Corroborates the refusal.** The arrow is not proved. |
| OW ⇒ the bottom question | gap (no figure line) | only the incompatibility with P = NP, never the converse | **Gap, kept.** |
| "Only viable path" | exclusion is unavailable to the seat (Fig 11 :61-62); no last route (Fig 13 :90); cannot be proved from inside (Fig 9 :20) | one opened assumption-based route, other routes attacked (prior iO loop) | **Corroborates the refusal of the word "only".** |

Conflicts, kept and not averaged: the user's premise names DLIN, the revision I opened names SXDH, and 2021/1334 drops LWE. These are three different documents, not one disagreement; each is recorded as its own reading.

---

## THE LEGO LIST

Recursively narrowed to the smallest pieces. States: **HELD** (proved or established in an opened source), **OWED** (open, the missing piece named), **UNREACHABLE** (a named reading shows why it cannot be had from inside), **GAP** (no figure line governs it).

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | Assumption set ⇒ iO (JLS theorem) | **HELD**, conditional on every conjunct | Fig 6 :21-24 |
| L2 | LWE ⇒ PKE ⇒ OWF | **HELD** (Regev 2005; Impagliazzo-Luby 1989) | Fig 12 :76-79 |
| L3 | DLIN ⇒ PKE ⇒ OWF | **HELD** (BBS 2004; Impagliazzo-Luby 1989) | Fig 12 :76-79 |
| L4 | NC0 PRG ⇒ PRG ⇒ OWF | **HELD** given an NC0 PRG; NC0 PRG existence **OWED** | Fig 12 :76-79 |
| L5 | LPN ⇒ OWF | **OWED** (standard construction not opened here) | Fig 12 :76-79 |
| L6 | At least one conjunct is actually hard | **OWED** - every assumption is open | Fig 2 :29-33 |
| L7 | All four hold simultaneously | **OWED** - a conjunction of open atoms | Fig 12 :56-59 |
| L8 | The atom list is stable | **OWED** - it changed between versions | Fig 6 :24 |
| L9 | iO ⇒ OWF | **GAP / OWED** - conditional on NP ≠ co-RP (Moran-Rosen); no unconditional theorem | Fig 6 :21; Fig 12 :106 |
| L10 | OWF ⇒ the bottom question | **UNREACHABLE** by the opened record; only the incompatibility with P = NP is classical | Fig 8 :39 |
| L11 | "The JLS path is the only viable path" | **UNREACHABLE** from inside | Fig 9 :20; Fig 11 :61-62; Fig 13 :90 |
| L12 | iO ⇒ SZK-argument for NP | **HELD** from iO alone (prior local loop, KMN+14) | Fig 6 :21 |
| L13 | iO exists | **OWED** | Fig 5 :69-72 |

**One sentence:** the JLS route imports its assumptions, and every opened assumption in it already yields OWF on its own, so it gives OWF *from the assumptions*; the arrow iO -> OW is not delivered by it and is not a theorem in the opened record, which leaves the ladder a diamond with a shared base rather than a chain.

---

## VERDICT

**1. Do the assumptions already imply OWF?** Yes, per object. LWE does (PKE, then OWF), DLIN does (PKE, then OWF), NC0 PRG does (PRG, then OWF). LPN is believed to and is marked OWED because the construction was not opened here. Since JLS assume *all* of them (or, in 2021/1334, LPN + DLIN + NC0), the assumption set implies OWF independently of iO. The user's suspicion is confirmed: this route gives OWF from the assumptions, not from iO.

**2. What does a proof of iO from them deliver to the ladder iO -> OW -> P?=NP?** It banks the top node conditionally and the middle node conditionally, on the *same* base. It closes no edge between iO and OW. The ladder drawn as a chain is not a chain: iO => OW is not proved, is only known under an extra hypothesis (Moran-Rosen: NP ≠ co-RP), and fails in the world where P = NP, where iO exists by canonical form and OWF cannot. So a proof of iO from the assumptions delivers an iO term and an OWF term as siblings, plus the unconditional iO => SZK-argument for NP. It delivers nothing to the bottom question beyond what OWF-from-assumptions already delivers; the converse, from OW to the question, is exactly where the record stops.

**3. Is this the only viable path?** No, and the claim cannot be established from inside any frame. Fig 11 :61-62: introduction is available, exclusion is not. Fig 13 :90: the space has no last route. Fig 9 :20: "it is not in here" cannot be proved from inside. What the opened record supports is narrower: JLS is the only opened route that derives iO from assumptions. The multilinear-map route is a series of mints inside one closure that were attacked (prior local loop); the degenerate canonical-form world gives iO without OW. And the JLS atom list itself drifted (SXDH / DLIN / no-LWE), so even this route's base is not settled.

**The smallest live piece.** Two candidates, kept apart:
- *Smallest proved piece:* any single assumption ⇒ OWF (L2-L4). It is HELD and it is why the ladder's middle is reachable without iO.
- *Smallest live piece that would move the ladder:* the missing bond iO ⇒ OW (L9). It is a GAP, not a search that has failed: it needs an extra hypothesis or a new atom, and it cannot be minted from JLS. The next smallest live piece is one assumption's truth (L6), which is open in every opened source.

**Cost if wrong:** the effort of treating the JLS theorem as an iO -> OW bridge when it is two separate imports. **Undoable:** yes - every piece is conditional and nothing is banked as proved. **Reversed by:** (a) a proof of iO ⇒ OWF, or of Moran-Rosen's hypothesis; (b) a new JLS version with a different atom list (L8 moves again); (c) a break of any conjunct (the route falls, Fig 6 :24); (d) a new iO construction from a different atom, which would end "only opened route" without touching JLS.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :27; Fig 2 :29, :33; Fig 3 :18, :22-23; Fig 4 :22-23, :27, :30-32; Fig 5 :19-26, :33, :41, :43, :69-72; Fig 6 :21-27, :43, :49, :51-52; Fig 8 :39-43, :54; Fig 9 :19-20, :60; Fig 10 :42; Fig 11 :43, :61-62; Fig 12 :42, :44, :46, :56-59, :76-79, :92-94, :99, :104, :106, :125-126, :130; Fig 13 :90, :115.

**World (opened in this loop).**
- Jain, Lin, Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*, ePrint 2020/1003 (revised 2020-11-12) - https://eprint.iacr.org/2020/1003
- Wikipedia, *Learning with errors* (citing Regev, STOC 2005; J. ACM 56(6), 2009) - https://en.wikipedia.org/wiki/Learning_with_errors
- Wikipedia, *Decision Linear assumption* (citing Boneh, Boyen, Shacham, CRYPTO 2004) - https://en.wikipedia.org/wiki/Decision_linear_assumption
- Papex, *Existence of one-way functions* (citing Impagliazzo-Luby, FOCS 1989; Håstad-Impagliazzo-Levin-Luby, SIAM J. Comput. 28(4), 1999) - https://papex.org/problems/one-way-functions
- ECCC TR10-066, Arora and Ge, *Learning Parities with Structured Noise* (abstract) - https://eccc.weizmann.ac.il/report/2010/066/
- Moran, Rosen, *There is no Indistinguishability Obfuscation in Pessiland*, ePrint 2013/643 - https://eprint.iacr.org/2013/643
- Sahai, Waters, *How to Use Indistinguishability Obfuscation: Deniable Encryption, and More*, ePrint 2013/454 (STOC 2014) - https://eprint.iacr.org/2013/454

**World (search excerpts only; the documents were not opened).** STOC'21 JLS text at par.nsf.gov (lists DLIN); ePrint 2021/1334 abstract (LPN + DLIN + NC0, removes LWE); Rosen, *Discrete vs. Continuous Assumptions*, chapter 2 (LPN and one-wayness). These are recorded as excerpts, marked as such, and are not used to overrule any opened source.

**Local prior loop read.** `PvNP-Lean/papers/loop_io_concrete_forms.md` (for the iO-vs-OWF conditional and the iO candidate attacks; a prior reading, not a world source).
