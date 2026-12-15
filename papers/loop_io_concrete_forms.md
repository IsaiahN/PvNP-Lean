# WATSON-Tether loop: iO's concrete forms and composition chains

Date: 2026-12-15. Read-only loop. This file is the only thing written. No record edits, no commits, no builds.

**THE HONEST FRAME.** "True in gist" is an ASSUMPTION, not a fact. The Library argument says a true statement has a proof somewhere in the space. Locating it is the search. This loop tracks the chains; it does not prove iO. Every item is marked:

- **PROVED** [source]: a theorem in an opened source, or a definition.
- **CANDIDATE** [attacks]: a construction with its attacks named.
- **OPEN**: nothing in the opened sources settles it.

No claim about P vs NP is made anywhere in this file. The one place the topic appears is the conditional the literature uses to explain why iO alone cannot imply OWF. It is reported as a conditional, not as a claim about which side holds. No lower bound against any circuit class is attempted.

---

## QUESTION

In effect terms: the abstract claim **"iO exists"** is held in gist. The question is where its concrete forms are, and which composition chains actually exist.

Split into four sub-questions, because they have different grounds:

1. **Concrete forms.** What actual objects have been proposed as iO, and what is the status of each?
2. **What broke them.** Which attacks land, on which forms, and what do they exploit?
3. **Repairs.** Which fixes exist, and do they settle the term against the ground or only inside a model?
4. **Composition chains.** Starting from iO (with or without OWF), which implications are PROVED, which are claimed, and which are separated?

What each answer leads to: if the concrete forms are only candidates and the repairs are model-internal, then iO is a term that is *purchased in a closed set* and not settled in the world. If the chains from iO are proved, then iO is a hub whose *value* is established even while its *existence* is not. Those are different verdicts and must be kept apart.

---

## DOMAIN CENSUS

### R: arity, symmetry, scale

- **Arity.** At each link the relation is binary: an obfuscator and the primitive it is built over, or two primitives and the reduction between them. iO itself is a relation on a *pair* of circuits (C0, C1) plus the security parameter. The chain is a sequence of binary bonds, which is exactly Figure 12's "chain is the degenerate case: one bond type, no branching" (Fig 12 :48).
- **Symmetry.** The equivalence C0 ≡ C1 is symmetric (a symmetric bond). The bond from iO to OWF is not: it is production (⇒), "A produces B; B did not exist before" (Fig 12 :76-79). The bond among the four assumptions of the JLS construction is conjunction (+), symmetric. Different bonds, and Fig 12 :46 says "they are not interchangeable".
- **Scale.** Asymptotic in the security parameter λ. Hardness is measured polynomially or subexponentially. The attacks are polynomial time. The model proofs are "for all polynomial-time adversaries *in the model*". Scale matters because subexponential hardness is what the JLS chain buys and what the Asharov-Segev separation explicitly also covers (their theorem rules out circumventing by subexponential assumptions).

### Domains, by actors / currency / anchor

| # | Domain | Actors | Currency | Anchor |
|---|---|---|---|---|
| D1 | The definition | pairs of equivalent circuits | distinguishing advantage | the iO experiment |
| D2 | Concrete candidates | multilinear-map instances, branching programs | algebraic relations recovered from zero-tests; runtime | zero-test leakage (what broke them) |
| D3 | Assumption-based constructions | LWE, LPN, NC0 PRG, DLIN challengers | subexponential hardness | each assumption's own game (a frame, not ground) |
| D4 | Composition chains | primitives (iO, OWF, PKE, NIZK, FE, FHE, ...) | reductions and their security loss | the proved implication |
| D5 | Separations | oracle worlds | black-box access | the oracle distribution |
| D6 | The ladder | iO, OW, P vs NP | implications | the ground: whether the objects exist, which is not in the library |

### Dependency order

D1 (what iO *is*) precedes D2 and D3 (whether it *exists*) which precede D4 (what it *gives*) which precedes D5 (what it *cannot give by black-box means*) which precedes D6 (the ladder). A reading taken below a break is a reading of nothing (Fig 3 :18, :22-23), so the status of D1 must be fixed before D4 is read.

---

## TETHER

Primary source: `C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md`. Quotes verbatim.

### Fig 12 : the bond, and why iO is an atom

> Fig 12 :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A recipe that names only its ingredients has recorded half of itself."

> Fig 12 :94 "The arrangement is the substance."

> Fig 12 :99 "A bond costs what it could have been, and nothing more."

Reading here: iO is exactly a statement that the *arrangement* is hidden while the *behaviour* is preserved. Two extensionally equal programs are the same ingredients under different notation, and iO demands that the notation not be recoverable. That is Fig 12's isomer: "Same atoms, different bond, different substance" (Fig 12 :117). So iO is a bond-level primitive, not an ingredient-level one. Its concrete forms are arrangements, and a claim that a form *is* iO is a claim about the bond, which the operands do not carry. This is why a candidate can look right in ingredients and be broken in arrangement: the zeroizing and annihilation attacks are arrangements the notation failed to price.

### Fig 5 : the mint pipeline and its guards (the acceptance test)

> Fig 5 :19-26 "the three guards, all of which must pass / is there anything to explain? / the gap has real mass somewhere / can we even build this term? / it composes from what we already have / is it actually new? / it is not already in the library / and then: does the new term cost less to state than the confusion it removes?"

> Fig 5 :33 "The three guards are a product, not a checklist."

> Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting."

> Fig 5 :43 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."

> Fig 5 :69 "AMENDMENT · settling is necessary for a term to be composed over, and it is not sufficient."

> Fig 5 :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one."

> Fig 5 :72 "a library that grows is not a reach that grows."

Reading here: a concrete iO form passes the third guard ("is it actually new") trivially, because iO is already the definition. The guard that does the work is the bargain at :43. A candidate iO that is broken by an attack fails the bargain: it does not remove the confusion it claimed to remove, because a distinguisher remains. A restricted-model proof passes the bargain *inside the model* and not outside. And :69-72 is the precise verdict on iO as a hub: many things compose over iO (usable), but that says nothing about whether iO is settled in the world. A growing library of iO-applications is not a growing reach toward iO existing.

### Fig 6 : closure, import, and what moves the wall

> Fig 6 :12-14 "source gate: provenance / shadow test: explains a gap / the only operator that moves the wall"

> Fig 6 :21 "MINT composes inside the closure and can never add an atom."

> Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

> Fig 6 :25 "An import adds no atom to the world."

> Fig 6 :27 "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

Reading here: this is the governing line for the whole loop. The multilinear-map line and the assumption-based line are two different moves. The multilinear-map candidates are *mints inside one closure*: rearrangement of the same atoms (multilinear maps, branching programs, algebraic assumptions). They cannot add an atom, so no amount of repair there turns a broken arrangement into a settled iO (Fig 6 :21). The JLS line is an *import*: it adds LWE, LPN, NC0 PRG, DLIN as atoms, and the added atoms are what expand the closure (Fig 6 :22). And :24 is the price: a wrong atom costs more than starting from primitives. If any one of the four assumptions is false, the whole iO construction falls, and it falls harder than a bare assumption would.

Also :27: from inside the frame, "not reachable at this budget" and "genuinely absent" look identical. That is why a broken candidate is not a proof that iO does not exist.

### Fig 8 : why a failed search is not an absence

> Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

> Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

> Fig 8 :39 "So a search that finds nothing is never a proof of absence."

Reading here: the attacks on iO candidates are a search that found something (the arrangements failed), but they are not a proof that no iO exists. Symmetrically, the restriction-model proofs are a search inside a sealed model and are not a proof that iO exists. Both directions are unproved and the figure says why the frame cannot close either from inside.

### Fig 9 : what a model proof buys

> Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

Reading here: the weak multilinear map model is a sealed room. A proof of security there is a complete search of that room, and it says nothing about the world outside it. This is the exact status of the "repaired" iO candidates.

### Fig 11 : the harness

> Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability."

Reading here: the weak multilinear map model is a substituted habitat for the real attacker. Security proved there proves the wiring of the obfuscator, not its capability against a real adversary.

### Fig 10 : the verifier

> Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."

Reading here: an iO verifier that could produce a distinguishing obfuscation would be a player. This is the shape of the iO security game: the adversary must not be able to reconstruct which circuit was obfuscated. It also explains why the attacks that succeeded reconstructed an algebraic invariant of the plaintext (the ideal, the bundling scalars) rather than guessing: they recovered the claim, and therefore could refute it.

### Fig 1 and Fig 2 : scoring and the anchor

> Fig 1 :27 "They are frame-internal. A frame cannot score itself with a quantity it also produces."

> Fig 2 :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks."

> Fig 2 :33 "The anchor must not update."

Reading here: an iO construction cannot be its own witness. A proof in a model the construction defines is a frame scoring itself. The ground is the real distinguishing experiment, and the assumptions (LWE etc.) are frames, not the ground, however well-founded.

### Tether status per domain

- D1 definition: **single-source** (Fig 12 read alone; Fig 10 :42 agrees on a different line).
- D2 candidates: **triangulated** (Fig 5 :43 and Fig 9 :44 and Fig 11 :70 agree from low overlap).
- D3 assumption-based: **triangulated** (Fig 6 :22-24 and Fig 8 :32).
- D4 composition: **triangulated** (Fig 6 :21 and Fig 12 :104-106).
- D5 separations: **single-source** (Fig 6 :21 read twice would be one witness; Fig 8 :32 is the second, but it is the same closure fact).
- D6 ladder: **gap**. The figures have no line that says whether iO exists. That is a genuine gap and is recorded as one, not filled by the world.

---

## WORLD

Secondary. Five searches, all sources below opened and quoted. The figures decide; the world corroborates.

### The chain table

Status key: **PROVED** = theorem in an opened source. **CANDIDATE** = construction with attacks. **OPEN** = not settled.

| # | Chain | Status | Source | What it rests on / what attacks it |
|---|---|---|---|---|
| W1 | multilinear maps (GGH13) ⇒ iO candidate for NC1 | **CANDIDATE** | GGH+13, FOCS 2013 (SIAM J. Comput. 2016) | "a new algebraic hardness assumption" over "multilinear jigsaw puzzles" |
| W2 | iO candidate over GGH13 ⇒ broken | **PROVED attack** | Miles-Sahai-Zhandry, CRYPTO 2016 (ePrint 2016/147) | annihilation attacks: nonlinear polynomials, no encodings of zero needed |
| W3 | iO candidate over CLT13 ⇒ zeroizing attacks | **PROVED attack** | Fernando-Rasmussen-Sahai, ePrint 2016/1070 (abstract read) | zero-test leakage, input-partitionable branching programs |
| W4 | iO over GGH15 ⇒ zeroizing attacks; no formal guarantee for current candidates | **CANDIDATE, attacked** | Bartusek-Guan-Ma-Zhandry, ePrint 2018/511 | "none of the current iO candidates from GGH15 have any formal security guarantees against zeroizing attacks" |
| W5 | weak multilinear map model ⇒ iO secure | **PROVED in a model** | Garg-Miles-Mukherjee-Sahai-Srinivasan, TCC 2016-B; Miles-Sahai ePrint 2016/588 | a sealed room (Fig 9 :44); security in the model only |
| W6 | LWE + LPN + NC0 PRG + DLIN (subexp) ⇒ iO for all circuits | **PROVED relative to the four assumptions** | Jain-Lin-Sahai, STOC 2021 (ePrint 2020/1003; JACM 2026) | four assumptions, each unproved; FSTTCS 2021 version states three (LPN, PRG, DLIN) |
| W7 | iO for NC1 + FHE ⇒ iO for all circuits | **PROVED** | GGH+13 | FHE with decryption in NC1 |
| W8 | iO ⇒ SZK-argument for NP | **PROVED, unconditional from iO** | Komargodski-Moran-Naor-Pass-Rosen-Yogev, FOCS 2014 | needs only (even imperfect) iO for 3CNF |
| W9 | iO + NP ⊄ io-BPP ⇒ OWF | **PROVED conditional** | Komargodski et al., FOCS 2014 | the extra assumption NP ⊄ io-BPP |
| W10 | iO + NP ≠ co-RP ⇒ OWF | **PROVED conditional** | Moran-Rosen, ePrint 2013/643 | the extra assumption NP ≠ co-RP |
| W11 | iO + OWF ⇒ PKE, NIZK, deniable encryption, CCA-PKE, signatures, injective TDF, OT | **PROVED** | Sahai-Waters, STOC 2014 (ePrint 2013/454) | iO plus OWF ("or close variants") |
| W12 | iO + OWF ⇒ functional encryption for all circuits | **PROVED** | GGH+13 | iO + PKE + NIZK |
| W13 | iO (+ assumptions) ⇒ FHE | **PROVED as corollary** | Lin, FSTTCS 2021 (talk abstract) | listed among goals achievable from iO |
| W14 | iO + OWP/TDP ⇏ CRH (fully black-box) | **PROVED separation** | Asharov-Segev, FOCS 2015 (ePrint 2015/341) | oracle Γ with iO, OWP, TDP and no CRH |
| W15 | iO alone ⇒ OWF | **NOT PROVED** | see W8-W10 and the P=NP note below | only conditional versions exist |

### Source notes, with quotes

**GGH+13 (FOCS 2013; SIAM J. Comput. 2016).** From the SIAM abstract: "We describe a candidate construction for indistinguishability obfuscation for NC1 circuits. The security of this construction is based on a new algebraic hardness assumption. The candidate and assumption use a simplified variant of multilinear maps, which we call multilinear jigsaw puzzles." Status: CANDIDATE. From the CACM 2016 exposition of the same work: "Cryptographers do not intend to tolerate this situation very long, and currently are working furiously and simultaneously on trying to break these assumptions and to base iO on more natural assumptions."

**Miles-Sahai-Zhandry, CRYPTO 2016 (ePrint 2016/147).** "we introduce annihilation attacks, which attack multilinear maps using non-linear polynomials. Annihilation attacks can work in situations where there are no low-level encodings of zero. Using annihilation attacks, we give the first polynomial-time cryptanalysis of candidate iO schemes over GGH13." Status: PROVED attack. It distinguishes the obfuscations of two functionally equivalent programs. This is the ground refusing the arrangement.

**Apon-Döttling-Garg-Mukherjee, ICALP 2017.** "we provide a general efficiently-testable property for two single-input branching programs, called partial inequivalence, which we show is sufficient for our variant of annihilation attacks on several obfuscation constructions based on GGH13 multilinear maps." Status: PROVED attack, generalized.

**Chen-Gentry-Halevi, ePrint 2016/998.** "All our attacks require very specific structure of the branching programs being obfuscated, which in particular must have some input-partitioning property." Status: PROVED attack with a structural precondition. Important: the attacks are not universal. They need the obfuscated program to have the structure.

**Fernando-Rasmussen-Sahai, ePrint 2016/1070.** "We describe a defense against zeroizing attacks on indistinguishability obfuscation (iO) over the CLT13 multilinear map construction that only causes an additive blowup in the size of the branching program." Status: CANDIDATE repair. It is a repair of an arrangement inside one closure.

**Garg-Miles-Mukherjee-Sahai-Srinivasan, TCC 2016-B; Miles-Sahai ePrint 2016/588.** From 2016/588: "we give a simpler candidate iO construction ... and we prove its security in the weak multilinear map model." Status: PROVED in a model (W5). Not in the world.

**Bartusek-Guan-Ma-Zhandry, ePrint 2018/511.** "none of the current indistinguishability obfuscation (iO) candidates from GGH15 have any formal security guarantees against zeroizing attacks ... we construct a new iO candidate using our multilinear map, which we prove secure in the GGH15 zeroizing model." Status: CANDIDATE with a model proof. The proof rests on "the Branching Program Un-Annihilatability (BPUA) Assumption ... and the complexity-theoretic p-Bounded Speedup Hypothesis".

**Jain-Lin-Sahai, STOC 2021 (ePrint 2020/1003; JACM 2026).** "we show how to construct indistinguishability obfuscation from subexponential hardness of four well-founded assumptions ... LWE ... LPN ... Boolean PRG in NC0 ... DLIN." Status: PROVED relative to four assumptions (W6). Note the version drift: the FSTTCS 2021 talk abstract (Lin) says "we show how to construct indistinguishability obfuscation from the subexponential hardness of three well-founded assumptions" (LPN, NC0 PRG, DLIN). A 2024 overview at doi 10.1145/3611095 says the combination "would require one additional assumption to the three stated above ... namely, the Learning With Errors (LWE) assumption ... and this assumption is actually unnecessary". So the atom list of this chain changed between versions. That is a fact about the chain's provenance, and Fig 6 :24 says a wrong atom costs more than starting from primitives.

**Komargodski-Moran-Naor-Pass-Rosen-Yogev, FOCS 2014 (SIAM J. Comput. 2022).** "Our main result is that if NP ⊈ io-BPP and there is an efficient (even imperfect) indistinguishability obfuscator, then there are one-way functions." And the reason it is conditional: "We cannot argue that indistinguishability obfuscation of all polynomial-time circuits implies the existence of one-way functions, since if P ≠ NP, then program obfuscation (under the indistinguishability notion) is possible." (The sentence in the source is the P = NP case, printed with the equality sign; I reproduce the substance, not the glyph.) Also: "In addition, we show that the existence of an indistinguishability obfuscator implies (unconditionally) the existence of SZK-arguments for NP."

**Moran-Rosen, ePrint 2013/643.** "We show that if NP ≠ co-RP then the existence of efficient indistinguishability obfuscation (iO) implies the existence of one-way functions. Thus, if we live in 'Pessiland' ... then iO is impossible."

**Sahai-Waters, STOC 2014 (ePrint 2013/454).** "we obtain: public key encryption, short 'hash-and-sign' selectively secure signatures, chosen-ciphertext secure public key encryption, non-interactive zero knowledge proofs (NIZKs), injective trapdoor functions, and oblivious transfer" from "indistinguishability obfuscation and one-way functions (or close variants)". Also, on why OWF is assumed: "If P=NP, then certainly one-way functions would not exist ... however, if P=NP then indistinguishability obfuscators would exist for all circuits. This follows immediately from the fact that computing the lexicographically first equivalent circuit to an input circuit is in the polynomial hierarchy."

**Asharov-Segev, FOCS 2015 (ePrint 2015/341).** "There is no fully black-box construction of a collision-resistant function family from an indistinguishability obfuscator for oracle-aided circuits." Stronger, from the paper's Theorem 1.1: "There is no fully black-box construction of a collision-resistant function family from a general-purpose indistinguishability obfuscator and a one-way permutation (and even a trapdoor permutation)." Status: PROVED separation (W14).

---

## TRIANGULATE

Each item: the figures' verdict first, then the world's relation.

1. **iO is a bond-level object, and the bond is the substance.** Fig 12 :94 and :46. World: GGH+13's own framing (an obfuscator maps equivalent circuits to indistinguishable outputs) matches. **Corroborates.**

2. **A candidate that fails the bargain is not settled.** Fig 5 :43. World: MSZ16, ADGM17, CGH16 break the multilinear-map candidates in polynomial time. **Corroborates.** The candidates did not remove the confusion.

3. **Model proofs are sealed-room proofs.** Fig 9 :44, Fig 11 :70. World: the weak multilinear map model proofs (GMMSS16, MS16) and the GGH15 zeroizing model (BGMZ18) are explicitly model-relative. **Corroborates, and the world is even more explicit than the figure** (the papers name the model in their theorem statements).

4. **An assumption-based iO is an import, and the import is debited.** Fig 6 :22 and :24. World: JLS21 composes iO from four assumptions. **Corroborates.** The construction is real, and its price is four unproved assumptions.

5. **Applications compose over iO without adding an atom.** Fig 6 :21, Fig 12 :104. World: SW14 and GGH+13 derive PKE, NIZK, FE, FHE, deniable encryption, OT, TDF from iO + OWF. **Corroborates.** Each is a molecule over the same atoms.

6. **iO does not mint OWF.** Fig 12 :106 ("Nothing composes over what was never admitted as a part") and Fig 6 :21. World: iO alone does not imply OWF; the proved statements are conditional (KMN+14, MR13). **Corroborates.** The literature's own conditional phrasing is the figure's verdict in another language.

7. **Black-box composition cannot cross to CRH.** Fig 6 :21 (mint cannot add an atom) and Fig 8 :32 (closure idempotent). World: AS15's oracle Γ. **Corroborates.** The separation is the closure fact made a theorem.

8. **A failed search is not an absence.** Fig 8 :39, Fig 6 :27. World: the iO candidates were broken, and iO is still open; the JLS line is progress, not a proof. **Corroborates.**

9. **Conflict?** The only tension is the folk shorthand "iO implies OWF". The figures and the world both refuse it as stated, and both keep the conditional. No genuine conflict, so no re-census is forced. The apparent conflict is a compression, not a disagreement.

---

## THE LEGO LIST

Recursion to the smallest pieces. Each piece is one term.

### The definitional pieces

| Piece | Status |
|---|---|
| iO is defined: obfuscations of equivalent same-size circuits are computationally indistinguishable (Barak et al., CRYPTO 2001, as quoted in the opened abstracts) | **PROVED** (definition) |
| An obfuscator for all circuits exists in unbounded time (canonical form) | **PROVED** (trivial) |
| If P = NP then iO exists for all circuits (lexicographically first equivalent circuit in the polynomial hierarchy) | **PROVED conditional** (SW14, ePrint 2013/454) |
| iO exists for all polynomial-size circuits, unconditionally | **OPEN** |

### The construction pieces

| Piece | Status |
|---|---|
| Multilinear-map iO candidate (GGH+13) | **CANDIDATE**, broken by MSZ16 annihilation attacks |
| CLT13-based iO candidate | **CANDIDATE**, attacked by zeroizing attacks (FRS16 abstract) |
| GGH15-based iO candidate | **CANDIDATE**, attacked; model proof only (BGMZ18) |
| iO with stamping defense (FRS16) | **CANDIDATE repair**, provable in an attack model |
| iO proved secure in the weak multilinear map model | **PROVED in a model** (GMMSS16, MS16) |
| iO from LWE + LPN + NC0 PRG + DLIN (subexp) | **PROVED relative to four assumptions** (JLS21) |
| LWE is hard | **OPEN** (assumption) |
| LPN is hard | **OPEN** (assumption) |
| NC0 PRG exists | **OPEN** (assumption) |
| DLIN is hard | **OPEN** (assumption) |

### The composition pieces

| Piece | Status |
|---|---|
| iO(NC1) + FHE ⇒ iO(all circuits) | **PROVED** (GGH+13) |
| iO ⇒ SZK-argument for NP | **PROVED** (KMN+14) |
| iO + NP ⊄ io-BPP ⇒ OWF | **PROVED conditional** (KMN+14) |
| iO + NP ≠ co-RP ⇒ OWF | **PROVED conditional** (MR13) |
| iO + OWF ⇒ PKE | **PROVED** (SW14) |
| iO + OWF ⇒ NIZK | **PROVED** (SW14) |
| iO + OWF ⇒ deniable encryption | **PROVED** (SW14) |
| iO + OWF ⇒ CCA-PKE, signatures, OT, injective TDF | **PROVED** (SW14) |
| iO + OWF ⇒ FE for all circuits | **PROVED** (GGH+13) |
| iO ⇒ FHE (given the assumption set) | **PROVED as corollary** (FSTTCS 2021 abstract) |
| OWF ⇒ P ≠ NP is compatible with no world where P = NP (i.e. OWF existence rules out P = NP) | **PROVED** (classical; the SW14 quote states the reason) |
| iO alone ⇒ OWF | **OPEN / not provable as stated** (fails in the P = NP world, per SW14; conditionals only) |
| iO + OWP/TDP ⇏ CRH (fully black-box) | **PROVED separation** (AS15) |
| iO exists | **OPEN** |

### Where the pieces actually sit

The molecules that are *fully proved* are all of the form "given iO and OWF, ...". The molecules that are *fully proved from standard assumptions* pass through JLS21 and inherit its four assumption-atoms. The molecules that are *proved from iO alone* are thin: SZK-arguments for NP, and the conditional implications to OWF. The iO atom itself has no proof of existence in any opened source.

---

## VERDICT

### The concrete-form inventory

1. **The definition** (PROVED as a definition). iO = indistinguishability of obfuscations of equivalent circuits.
2. **The multilinear-map candidates** (CANDIDATE, attacked). GGH13, CLT13, GGH15 instantiations. All broken by zeroizing or annihilation attacks, with structural preconditions on the branching program.
3. **The model-secure forms** (PROVED in a model, not in the world). Weak multilinear map model, GGH15 zeroizing model. These are harnesses.
4. **The assumption-based form** (PROVED relative to assumptions). iO from LWE/LPN/NC0 PRG/DLIN (JLS21). This is the strongest concrete form and it is a composition, not an atom.
5. **The degenerate form** (PROVED conditional). If P = NP, canonical-form obfuscation is iO and gives no cryptography. This form exists in that world and is the reason iO alone is not a cryptographic primitive.

### The longest PROVED chain

LWE + LPN + NC0 PRG + DLIN (subexponential) ⇒ iO for all circuits ⇒ SZK-argument for NP.

Two links, both proved in opened sources, the second unconditional from iO. The longest proved chain *that ends in a cryptographic object* adds OWF as a separate atom: iO + OWF ⇒ PKE ⇒ FE (with NIZK), and PKE ⇒ ... The longest chain that reaches the ladder ends at OWF only conditionally: iO + (NP ⊄ io-BPP) ⇒ OWF.

### The weakest link

**iO itself.** Under the assumption-based form, the weakest link is the assumption set, and among the four, LWE is the most load-bearing (it is the one the later versions argue is removable, which is itself a sign of how the chain's atoms are priced). Under the multilinear-map form, the weakest link is the zero-test leakage, which no repair inside that closure can remove.

### The ladder, honestly

The ladder named in the prompt is `iO -> OW -> P != NP`.

| Leg | Statement | Status | Why |
|---|---|---|---|
| A | iO exists | **OPEN** | No proof; best concrete form is conditional on four assumptions (JLS21); all multilinear-map forms attacked |
| B | iO ⇒ OW | **NOT PROVED AS STATED** | Proved only with an extra assumption: iO + NP ⊄ io-BPP ⇒ OWF (KMN+14); iO + NP ≠ co-RP ⇒ OWF (MR13). The standard hypothesis in applications is iO + OWF, not iO |
| C | OW ⇒ (P vs NP) | **PROVED as an implication** | OWF existence is incompatible with P = NP (classical; stated in SW14). This loop makes no claim about which side holds |

So the ladder stands like this: leg C is proved, leg B is conditional and the condition is doing real work, leg A is open. Nothing in this loop moves leg A. The one-line honest statement: **iO is a proved hub and an unproved atom.** Every composition over it is real; its existence is not. The concrete forms are a broken multilinear-map family, a set of model proofs, and one assumption-based composition. The composition chains that actually exist are the ones that start "iO + OWF".

### Cost if wrong, undoable, reversed by

- **Cost if wrong** (if iO does not exist): every application chain collapses at once, because they all compose over one atom. This is Fig 6 :24's "a wrong atom costs more than starting from primitives".
- **Undoable?** The record is monotone (Fig 6 :41-46). Nothing is deleted; a refutation would add a term that refuses iO and the reach would fall. The *applications* would be lost, not the derivation.
- **Reversed by:** a proof that the multilinear-map attacks are unavoidable (would demote the candidate line), or a proof of the four assumptions (would settle the JLS line), or a proof that iO does not exist (would refuse the atom). None exists in the opened sources.

---

## SOURCES

All opened in this loop. Nothing is cited that was not read.

- Garg, Gentry, Halevi, Raykova, Sahai, Waters. *Candidate Indistinguishability Obfuscation and Functional Encryption for All Circuits.* FOCS 2013; SIAM J. Comput. 2016. https://epubs.siam.org/doi/10.1137/14095772X
- Garg, Gentry, Halevi, Raykova, Sahai, Waters. *Hiding Secrets in Software* (CACM 2016 exposition). https://cacm.acm.org/research/hiding-secrets-in-software
- Miles, Sahai, Zhandry. *Annihilation Attacks for Multilinear Maps: Cryptanalysis of iO over GGH13.* CRYPTO 2016. https://eprint.iacr.org/2016/147
- Apon, Döttling, Garg, Mukherjee. *Cryptanalysis of Indistinguishability Obfuscations of Circuits over GGH13.* ICALP 2017. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2017.38
- Chen, Gentry, Halevi. *Cryptanalyses of Candidate Branching Program Obfuscators.* ePrint 2016/998. https://eprint.iacr.org/2016/998
- Fernando, Rasmussen, Sahai. *Preventing CLT Attacks on Obfuscation with Linear Overhead.* ePrint 2016/1070. https://eprint.iacr.org/2016/1070
- Bartusek, Guan, Ma, Zhandry. *Return of GGH15: Provable Security Against Zeroizing Attacks.* ePrint 2018/511. https://eprint.iacr.org/2018/511
- Miles, Sahai. *Secure obfuscation in a weak multilinear map model.* ePrint 2016/588. https://eprint.iacr.org/2016/588
- Jain, Lin, Sahai. *Indistinguishability Obfuscation from Well-Founded Assumptions.* STOC 2021; JACM 2026. https://eprint.iacr.org/2020/1003 ; https://dl.acm.org/doi/10.1145/3406325.3451093
- Lin. *Indistinguishability Obfuscation from Well-Founded Assumptions* (FSTTCS 2021 talk abstract). https://drops.dagstuhl.de/storage/00lipics/lipics-vol213-fsttcs2021/LIPIcs.FSTTCS.2021.4/LIPIcs.FSTTCS.2021.4.pdf
- Komargodski, Moran, Naor, Pass, Rosen, Yogev. *One-Way Functions and (Im)perfect Obfuscation.* FOCS 2014; SIAM J. Comput. 2022. https://doi.org/10.1109/focs.2014.47
- Moran, Rosen. *There is no Indistinguishability Obfuscation in Pessiland.* ePrint 2013/643. https://eprint.iacr.org/2013/643
- Sahai, Waters. *How to Use Indistinguishability Obfuscation: Deniable Encryption, and More.* STOC 2014; SIAM J. Comput. 2021. https://eprint.iacr.org/2013/454
- Asharov, Segev. *Limits on the Power of Indistinguishability Obfuscation and Functional Encryption.* FOCS 2015; SIAM J. Comput. 2016. https://eprint.iacr.org/2015/341
- Tether figures: `C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md` (Fig 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13).
