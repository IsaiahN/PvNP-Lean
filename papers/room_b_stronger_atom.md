# ROOM B — an atom strictly stronger than OWF at a non-relative grade

Document-only pass (no builds). WATSON: Tether primary, world corroborating. Each object read separately, never averaged. This file is the only thing written; no record edits, no commits.

```
DECIDES: if some atom is strictly stronger than OWF at a non-oracle-relative grade AND exhibits a violator usable for slot (ii) -> register it as the separator candidate and price its formalization; if all strictness is oracle-relative or conditional -> close as PRICED, keep the gap named. A = B -> do not run it.
HOURS: one document pass; no builds.
PRIOR CASE: Run 1432 (primitive ladder: Minicrypt is an equivalence, no unconditional strict rung), Runs 1434-1440 (non-black-box CRH, OWPF, injective sharp XOR, 1/p slack), Runs 1455/1460 (iO conditional; iO and OWF are siblings), Run 1462 (hard-family spec: all candidates fail the same three unreadable rows).
ANALOGUE: the primitive ladder is a dependency chain (Fig 3); actors / currency / anchor = primitives / reductions / the equivalence class.
LIMIT: black-box and oracle-relative strictness is not real-world strictness; never average the two readings.
```

---

## QUESTION

The answer-shape bound (Run 1494) has seven of eight slots constrained and exactly one unfilled: slot (ii), THE UNIVERSAL PROOF — a predicate `Q` of algorithms, proved for every algorithm in the class — with (iii) its witness-side twin (a fixed `f` that violates `Q`). Room B asks whether the missing premise can be supplied by an atom strictly stronger than OWF **at a non-oracle-relative grade**, and whether that atom supplies the violator.

Sub-questions, each its own object:

1. Is any rung of the Minicrypt equivalence class strictly stronger than OWF?
2. Is any rung above Minicrypt (OWP, UOWHF, CRH, TDP, PKE) *proven* strictly stronger than OWF unconditionally?
3. Does a non-black-box import — OWPF, injective sharp t=2 XOR, CRH, or an iO-derived atom — give strict strength *without* a relative qualifier?
4. Does any such atom exhibit a violator usable for slot (ii)?
5. What is the price of the would-be formalization, and what would reverse the verdict?

**A ≠ B, so the room runs.** Room A searches the closure of *proof techniques* against the four barrier coordinates; Room B searches the closure of *primitives and their strictness grade*. Different object, different closure, different file. The DECISION is applied literally: register a separator candidate only if **both** conditions hold (non-relative strict strength **and** a slot-(ii) violator); otherwise close as PRICED with the gap named.

---

## DOMAIN CENSUS

**R: the residual at the grade.** The gap between what the reduction class establishes about strictness and what the real-world grade would require.

- **arity 3**: (primitive P, primitive Q, reduction class R). Every strictness claim is relative to a class of reductions; "P strictly stronger than Q" abbreviates "P ⇒ Q in R, and Q ⇏ P in R". A fourth slot — the **grade** (unconditional / oracle-relative / conditional) — is what this room turns on; it is not interchangeable with R. A fifth — the **witness** (a fixed `f` violating `Q`) — is what slot (ii) demands.
- **symmetry**: the implication bond is asymmetric — `→` (sequence) is not symmetric: "swap them. Does it become a different thing? Yes." (Fig 12 :74). Inside Minicrypt the bond is `≡` (identity, symmetric): "two names, one referent ... Is anything lost? No." (Fig 12 :65-66). So the equivalence class collapses the order, while every rung above it restores it. The two are different substances under the same atoms (Fig 12 :94).
- **scale**: one reading per (family, reduction class, grade, witness). A primitive is a family, not a scheme; a rung is a class, not an instance. Per object, never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor** (one line each, then ordered by dependency):

| # | domain | actors | currency | anchor |
|---|---|---|---|---|
| D1 | the Minicrypt class | OWF, PRG, PRF, PRP, MAC, SIG, COM, ZK | equivalence proofs (bits of the reduction) | the proven iff |
| D2 | the rungs above | OWP, UOWHF, CRH, TDP, PKE | one-way implications and their security loss | the proved implication |
| D3 | the separation | oracle worlds, black-box vs code-using reductions | black-box queries / code bits read | the ground (does the image exist in the real world?) |
| D4 | the non-black-box imports | OWPF, injective sharp t=2 XOR, CRH-from-OWPF, iO-derived atoms (incl. PPH 2026) | independence, action/size loss, additive slack | the theorem stated without a relative qualifier |
| D5 | the grade | formal (fixed family, proven average-case hardness) vs protocol (manufactured candidates) | one universal proof over all PPT adversaries | the ground, which does not update |
| D6 | the slot | the predicate `Q`, the violator `f`, the verifier | violation witness vs universal proof | Fig 5 :65-66's ordinary term, bound and ranged |

**Partition or union?** The decision condition is a **union of two conditions held as a conjunction** — (a) non-relative strict strength and (b) a slot-(ii) violator. It must be unbundled before it is searched: a case in both conditions is not a harder case of either, it is a specific compound (Fig 9 :54-58). "Strictly stronger" and "exhibits a violator" are searched as separate domains (D2–D4 vs D6) and combined only at the VERDICT.

**Order by dependency** (Fig 3 :20-23): D1 (what the class *is*) → D2 (what lies above) → D3 (what the separation proves) → D4 (what an import can carry) → D5 (the grade the claim lives at) → D6 (the slot to be filled). A reading taken below a break is a reading of nothing, so D1's equivalence must be fixed before D2's strictness is read.

---

## TETHER (primary)

The quantities to be decided are: *strictness as a bond*, *what a closure can add*, *the grade a theorem lives at*, and *whether the sought shape is bindable*. Quotes precede conclusions; each domain is marked; the strain test is applied explicitly.

### D1 — the Minicrypt class: the equivalence is a closure, not a ladder

> Fig 12 :48 "A molecule is a bonded arrangement. A chain is the degenerate case: one bond type, no branching. Nothing about a chain is a different kind of object."

> Fig 12 :65-66 (identity `≡`) "two names, one referent" ... "substitute one for the other. Is anything lost? No."

> Fig 12 :94 "The arrangement is the substance."

READING: `OWF = PRG = PRF = PRP = MAC = SIG = COM = ZK` is the degenerate chain — one bond type, eight names, one substance. The branch title's "OWF < PRF" is the flat-formula error: it charges a sequence where the bond is identity. Strictness cannot be minted inside this closure. **Strain test**: Fig 12 :48 governs the bookkeeping of arrangements, not the cryptographic definitions; the definition-grade claim ("these are equivalent") is world-supplied. Supported on the *shape*, not decisive on the *theorem*. **Mark: triangulated** (Fig 12 on the bond, Fig 6 :21 on the closure, Fig 2 :50-51 on convergence — three low-overlap lines agree that the class is one frame).

### D2 — the rungs: strictness is a bond, and it is level-relative

> Fig 12 :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A recipe that names only its ingredients has recorded half of itself."

> Fig 12 :74 "swap them. Does it become a different thing? Yes."

> Fig 12 :104 "A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world, and there is no bottom for the same reason Figure 4 says there is no top: the transform between levels is lossy, and the level a composition lands on remakes it."

> Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."

> Fig 4 :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

READING: "strictly stronger" is not a property of a rung; it is the bond between two atoms (Fig 12 :46), measured as the round-trip gap (Fig 4 :30-32). Knowing OWF and CRH separately does not recover the bond. And "irreducible is a fact about a level and never about the world" (Fig 12 :104) means a strictness claim stated at the reduction level cannot be promoted to the world level by more of the same composition. **Strain test**: Fig 4 :30-32 governs a *method's* loss across scales, not the truth of an unconditional integer inequality; using it as the measurement of strictness is a supported analogy, not a proof. Supported, not decisive. **Mark: triangulated** (Fig 12 bond, Fig 4 round trip, Fig 3 :20-23 dependency ordering).

### D3 — the separation: an oracle is a frame whose closure differs, and it is a filter not a witness

> Fig 6 :21 "MINT composes inside the closure and can never add an atom."

> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :25 "An import adds no atom to the world."

> Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

> Fig 8 :40-43 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed, and Figure 6 prices a wrong atom above starting from primitives."

> Fig 9 :16 "the edge can only be named from beyond it"; :19 "the witness is always imported"; :20 "→ \"it is not in here\" cannot be proved from inside".

> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

READING: every black-box separation is an *underivable* statement — go outside — and **not** a proof that the atom is impossible in the real world (Fig 8 :40-43). The oracle is the differing frame (Fig 6 :23); it bounds the reduction class (a filter for the budget) and never hands the verdict on whether the primitive exists (Fig 9 :60). Therefore "OWF ⇏ CRH relative to an oracle" cannot be read as "CRH is strictly stronger than OWF at the real-world grade" without committing the category move the figures forbid. **Strain test applied and satisfied by the census**: D3 governs the *reduction class* slot, while the decision asks about the *grade* slot. Reading D3 as if it governed existence would strain the line; the census puts grade in D5 to prevent it. **Mark: triangulated** (Fig 6, Fig 8, Fig 9 — three independent figures on the same closure fact).

### D4 — the imports: an import is debited, and an import adds no atom to the world

> Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

> Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

> Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

> Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

> Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool ... efficient for a convention: agreement about a shared meaning is the product, not a corruption of it"

READING: OWPF, injective sharp t=2 XOR, CRH and the iO-derived atoms are all imports — code/code-reading reductions, stronger security notions, added structure atoms. Each expands the *frame's* closure, not the world's (Fig 6 :25). Each is debited against the source's independence (Fig 6 :24): OWPF-from-OWF borrows multi-instance hardness; HL18's CRH borrows a strengthened exponentially secure OWF; the 2026 PPH (below) borrows iO *plus* rerandomizable commitments. None of these borrowings is a proof that OWF alone reaches the rung. Independence is the parameter (Fig 2 :31), not the product law: two maximally independent instances do not *must* multiply their success — that is the theorem still owed. **Strain test**: Fig 2 :31 governs whether two frames are really two; it does not govern the arithmetic of a product bound. Supported on the precondition, not decisive on the inequality. **Mark: triangulated** (Fig 6 import, Fig 14 self-certification, Fig 2 independence).

### D5 — the grade: usable is not settled, and the two grades do not add

> Fig 5 :69 "AMENDMENT · settling is necessary for a term to be composed over, and it is not sufficient."

> Fig 5 :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one."

> Fig 5 :72 "a library that grows is not a reach that grows."

> Fig 12 :125 "A composition costs in two currencies, and they do not add."

> Fig 12 :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

> Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

READING: a conditional construction (iO + OWF ⇒ PKE; iO + rerandomizable OWF ⇒ CRH) is **usable** — things compose over it — but not **settled**, because the ground has not paid for the added atoms (Fig 5 :69-72). The formal grade (a fixed family with *proven* average-case hardness) and the protocol grade (manufactured candidates with per-instance certificates) are two readings whose prices are in different currencies; summing them (treating a conditional construction as a strictness proof) is exactly the error Fig 12 :130 names. **Strain test**: Fig 5 :69-72 governs settling vs composing; it does not say whether a specific family is hard. Supported on the grade distinction. **Mark: triangulated** (Fig 5, Fig 12 two currencies, Fig 1 :27 self-scoring).

### D6 — the slot: make the sought shape an ordinary term and range it

> Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

> Fig 1 :19 "The residual is indexed by object slot, not aggregated."

> Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

> Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."

> Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."

READING: the answer-shape bound (Run 1494) is exactly this discipline applied: `SHAPE(Q, f)` bound with eight slots and ranged against every banked verdict. Its residual is concentrated — slot (ii) the universal proof is unfilled, (iii) its witness twin owed. A verifier that could produce `Q` could not check it (Fig 10 :42), which is why slot (viii) is structural and (ii) is the load-bearing hole. Fig 1 :19/:22 forbids reading an average over instances as the universal quantifier over all algorithms — the quantifier is per object, per slot. **Strain test**: Fig 5 :65-66 is a *discipline*, not a branch; it licenses binding the term and ranging it, not filling it. It cannot itself supply the proof — that would be the frame certifying its own limit (Fig 14 :152). **Mark: single-source** for the remedy itself (Fig 5 :65-66), **triangulated** for the slot result (Fig 1 per-slot, Fig 10 verifier, Run 1494's ranging).

### Tether status

- D1 **triangulated**; D2 **triangulated**; D3 **triangulated**; D4 **triangulated**; D5 **triangulated**; D6 **single-source** on the remedy, **triangulated** on the ranging.
- **What the figures decide:** strictness is a bond, level-relative; closure is idempotent; oracle separations are underivable statements, not impossibility proofs; imports add no atom to the world; usable ≠ settled; the two grades' costs do not add; the sought shape is bindable and its residual is one slot.
- **What the figures do not decide (GAP, never filled by the world):** whether any atom is *unconditionally* strictly stronger than OWF at the real-world grade, and whether a violator `f` for slot (ii) exists. Fig 8 :40-43 and Fig 14 :152 are explicit that this cannot be certified from inside.

---

## WORLD (secondary, opened sources only)

Every source below was opened in this pass (directly or as returned document text via the search integration) and is quoted verbatim with author, venue and year. Nothing is cited that was not read. Sources not opened are marked ATTRIBUTED-ONLY or NOT SEARCHED — never ABSENT.

### 1. The equivalence class and the black-box order

- **Fischlin**, *Black-Box Reductions and Separations in Cryptography*, TU Darmstadt, 2012 (opened). "One-Way Functions are Sufficient for Minicrypt ... one-way functions imply pseudorandom generators [HILL99], that such pseudorandom generators imply pseudorandom functions [GGM86], and that such pseudorandom functions imply pseudorandom permutations [LR88] ... All these constructions and reductions are of the fully black-box type." And: "Impagliazzo [Imp95] calls the world in which we have cryptographic one-way functions, but no public-key cryptography, 'Minicrypt'".
- **Reingold, Trevisan, Vadhan**, *Notions of Reducibility between Cryptographic Primitives*, TCC 2004 (opened in the prior loop `loop_nonblackbox_crh.md`, not re-opened here). "Some cryptographic primitives, however, such as public-key encryption, key agreement, oblivious transfer, collision-resistant hash functions, and non-interactive zero knowledge, are not known to be equivalent to the existence of one-way functions."

PREDICTS: D1 is one equivalence class; the rungs above are not equivalent. **Corroborates** Fig 12 :48 and Fig 6 :21.

### 2. Every CRH separation is black-box / oracle-relative

- **Asharov, Segev**, *Limits on the Power of Indistinguishability Obfuscation and Functional Encryption*, FOCS 2015; SIAM J. Comput. 2016, DOI 10.1137/15M1034064 (opened: abstract + full text, ePrint 2015/341). "There is no fully black-box construction of a collision-resistant function family from an indistinguishability obfuscator for oracle-aided circuits." Informal Theorem 1.1: "There is no fully black-box construction of a collision-resistant function family from a general-purpose indistinguishability obfuscator and a one-way permutation (and even a trapdoor permutation)." And: "any such potential constructions must suffer from an exponential security loss, and thus our results cannot be circumvented using subexponential security assumptions." The oracle Γ is described in the paper itself: "relative to Γ there exist a one-way permutation and an indistinguishability obfuscator ... but any collision-resistant function family ... can be easily broken."
- **Bitansky, Degwekar**, *On the Complexity of Collision Resistant Hash Functions: New and Old Black-Box Separations*, ePrint 2019/686 (opened). "We show new proofs for the results of Simon, ruling out black-box reductions of collision-resistant hashing to one-way permutations, and of Asharov and Segev, ruling out black-box reductions to indistinguishability obfuscation. The new proofs are quite different from the previous ones and are based on simple coupling arguments." And Theorem 1.1: "There are no fully black-box reductions of any (even worst-case) hard problem in SZK to CRHFs."
- **Mahmoody, Pass**, *The Curious Case of Non-Interactive Commitments*, CRYPTO 2012, ePrint 2012/523 (opened). "There is no black-box construction of non-interactive commitments from one-way functions." And, the sharp non-black-box datum: "Perhaps surprisingly, Barak, Ong, and Vadhan (Siam JoC '07) showed that there does exist a non-black-box construction of non-interactive commitments from hitting one-way functions. As far as we know, this is the first result to establish a 'separation' between the power of black-box and non-black-box use of a primitive to implement a natural cryptographic task."

PREDICTS: every strictness datum in the CRH/commitment family is relative to a *reduction class* (black-box vs code-using) or to an *added assumption* (hitting OWF), never an unconditional real-world strictness. **Corroborates** Fig 8 :40-43 and Fig 9 :60 exactly. The Mahmoody-Pass result is the one place a non-black-box separation is proved — and it is a separation of *technique classes*, not a proof that hitting-OWFs exist or that they are strictly stronger in the real world.

### 3. The positive routes are conditional on a strengthened premise

- **Holmgren, Lombardi**, *Cryptographic Hashing From Strong One-Way Functions (Or: One-Way Product Functions and Their Applications)*, FOCS 2018, ePrint 2018/385 (opened: abstract + PDF text). "Constructing collision-resistant hash families (CRHFs) from one-way functions is a long-standing open problem and source of frustration in theoretical cryptography. In fact, there are strong negative results: black-box separations from one-way functions that are $2^{-(1-o(1))n}$-secure against polynomial time adversaries (Simon, EUROCRYPT '98) and even from indistinguishability obfuscation (Asharov and Segev, FOCS '15)." Theorem 1.5: "Suppose that there exist symmetric injective 2-OWPFs with security $2^{-n-\omega(\log n)}$. Then, there exists a collision-resistant hash family." And: "proving (with necessarily non-black-box techniques) that parallel repetition amplifies the hardness of specific one-way functions -- for example, all one-way permutations -- suffices to directly bypass Simon's impossibility result." Theorem 1.7 strengthens AS15: "There is no black-box construction of CRHFs from sub-exponentially secure IO, sub-exponentially secure OWPs, and OWPs that ppt algorithms A can invert with probability at most ... $2^{-n}$ ..."

PREDICTS: the strongest opened positive is CRH from a *stronger* primitive (OWPF), explicitly non-black-box. It does not give CRH from OWF. **Corroborates** Fig 6 :22-24 (import, debited) and Fig 14 :152 (the witness is imported).

### 4. The new 2026 atom: strictly stronger than CRH, but conditional and itself separated

- **Shafik Nassar**, UT Austin, *The Power of Rerandomization in Obfustopia: Collision-Resistant Hash, Somewhere-Extractable BARGs, and More*, IACR ePrint 2026/1785 (opened: full text). Abstract: "this combination faces a known black-box barrier established by Asharov and Segev (FOCS '15), which proves the impossibility of constructing collision-resistant hash (CRH) functions ... Using the same approach, we additionally construct a strictly stronger primitive than CRH, which we call perfectly partitionable hash (PPH), from iO and rerandomizable commitments." Theorem 1.1 (informal): "If sub-exponentially secure indistinguishability obfuscation, sub-exponentially secure OWFs, and polynomially secure rerandomizable OWFs exist, then collision-resistant hash functions exist." Theorem 1.2 (informal): "If sub-exponentially secure indistinguishability obfuscation, sub-exponentially secure OWFs, and polynomially secure rerandomizable perfectly binding commitments exist, then perfectly partitionable hash functions exist." The paper's own grade: "It is easy to see that all of our constructions are black-box in the Asharov-Segev sense [AS16], and thus can be used to separate iO and OWFs from any of the rerandomizable primitives we used to get CRH." And the stated goal: "finding a simple construction of CRHFs from iO and rerandomizable primitives serves multiple goals ... we may eventually learn how to 'mimic' them using plain OWFs, in order to construct CRHFs from iO and OWFs."

PREDICTS: the newest "strictly stronger" atom in the literature is **PPH > CRH**, obtained only from iO + OWF + an *added structure atom* (rerandomizable commitments), and is itself black-box separated from iO + OWF. This is precisely the DECISION's "conditional" horn: strictness is bought by importing a new assumption, not by proving an unconditional edge over OWF. It is the strongest 2026 datum and it does **not** register a separator candidate. **Corroborates** Fig 6 :22-25 and Fig 5 :69-72 — a library of iO applications grows; the reach toward an unconditional OWF→CRH edge does not.

### 5. The oracle-world research is still an oracle-world research

- **Re-visiting Simon's separation between one-way permutations and collision-resistant Hash functions**, Aalto University dissertation, published 2026-02-02 (abstract read via search result; direct page NOT SEARCHED — Anubis challenge blocked the fetch). Abstract: "Simon [Sim98] provides evidence for this belief by constructing an oracle world with a permutation oracle and collision finder oracle CF in which one-way permutations exist relative to [it], CF, but collision-resistant hash functions do not." And the discipline note, verbatim: "a separation from one primitive to another, say from OWFs to CRHFs, does not show that CRHFs cannot be built from OWFs at all; it only shows that there is no blackbox construction of CRHFs from OWFs, accompanied by a black-box reduction. In particular, it does not rule out the logical implication OWF ⇒ CRHF as clearly, this implication is true if both primitives exist."

PREDICTS: even the 2026 re-proof of Simon is an *oracle world* and a *black-box* statement. **Corroborates** Fig 8 :40-43. Marked: abstract read; direct document NOT SEARCHED (not ABSENT).

- **On the Cryptographic Futility of Non-collapsing Measurements**, Springer LNCS, 2026 (abstract read via search result). "there is a classical oracle O relative to which (sub-exponentially secure) indistinguishability obfuscation and one-way permutations exist even against adversaries that make quantum queries to a non-collapsing measurement oracle Q^O ... This rules out fully black-box quantum constructions of Y from X ..." — again an oracle-relative, black-box separation.

### 6. Sources opened earlier but not re-opened in this pass (no new verdict drawn from them)

`loop_primitive_ladder.md`, `loop_nonblackbox_crh.md`, `loop_owpf.md`, `loop_owpf_owp.md`, `loop_two_instance.md`, `loop_sharp_xor.md`, `loop_xor_slack.md`, `loop_io_concrete_forms.md`, `loop_lattice_io.md`, `loop_hard_family_spec.md`, `papers/the_answer_shape_bound.md` — all read in full for this pass. **Simon (EUROCRYPT '98) and Impagliazzo-Rudich (STOC '89) are ATTRIBUTED-ONLY** through HL18, BD19 and AS15; not opened in this pass. **Jain-Lin-Sahai**, **Moran-Rosen**, **Sahai-Waters**, **Dodis-Jain-Moran-Wichs**, **Dviolà/Viola 2026** are quoted here only as attributed through the opened prior loops and the opened 2026/1785 text, not re-opened. No verdict rests on an unread source.

### WORLD conflict check

No opened source contradicts a figure. The one apparent tension — "PPH is strictly stronger than CRH" (Nassar 2026) against "no unconditional strict rung" — dissolves on the grade slot: PPH is strictly stronger *under a conditional import* and is itself black-box separated from iO+OWF. Agreement between the 2015, 2019, 2026 separation papers is **one evidence pool** (Fig 2 :40-41; Fig 8 :50-51), not three independent witnesses for impossibility.

---

## VERDICT (per object, never averaged)

Status marks: **must-remain-true**, **possibly-true**, **excluded**. Nothing here is a P=NP or P≠NP claim; every "cannot" is a figure line or a named reading, and every absence is "not found in the sources searched", not "does not exist".

### Q1 — Is any rung of the Minicrypt class strictly stronger than OWF?

**EXCLUDED.** OWF ⇔ PRG ⇔ PRF ⇔ PRP ⇔ MAC ⇔ SIG ⇔ COM ⇔ ZK are proven both ways (HILL 1999; GGM 1986; Luby-Rackoff 1988; Rompel 1990; Naor 1991; GMW 1987; Fischlin 2012). The bond is identity (Fig 12 :65-66); the ladder is a degenerate chain (Fig 12 :48). **What would reverse it:** a proof separating any of these from OWF — none exists in any opened source.

### Q2 — Is any rung above Minicrypt proven strictly stronger than OWF unconditionally?

**EXCLUDED as a held fact.** The implications run one way only (OWP ⇒ OWF, CRH ⇒ UOWHF ⇒ OWF, TDP ⇒ PKE ⇒ OWF); no reverse is proven. Every separation is relative to a reduction class or an oracle (Simon '98; IR89; AS15 2015; BD19 2019; Aalto 2026; the 2026 quantum oracle result). Fig 8 :40-43 forbids reading these as real-world impossibility. **What would reverse it:** an exhibited CRH (or PKE) in the real world would instantiate the strict rung — but that instantiates a conditional premise, it does not prove OWF ⇒ CRH; a black-box-free proof of a reverse implication would reverse the reading outright.

### Q3 — Does a non-black-box import give strict strength without a relative qualifier?

**MUST-REMAIN-TRUE that no such unconditional strictness is held.** The four hoped-for atoms:

- **OWPF**: OWPF-from-OWF refuted for general f (DJMW 2012, per `loop_owpf.md`); black-box version bounded (LTW 2005); injective/permutation case OWED (`loop_owpf_owp.md`, `loop_two_instance.md`).
- **Injective sharp t=2 XOR**: no-slack form refuted for general f (Viola 2026, ECCC TR26-033) and barred by black-box reductions (GSV18 via Shaltiel); open for injective one-way f (`loop_sharp_xor.md`, `loop_xor_slack.md`).
- **CRH**: AS15 black-box separation from iO + OWP/TDP; HL18's positive is CRH from a *strengthened* OWF; the 2026 PPH is strictly stronger than CRH but only from iO + OWF + rerandomizable commitments and is itself black-box separated from iO+OWF (Nassar 2026/1785).
- **iO-derived atom**: iO is a proved hub and an unproved atom; iO alone does not give OWF (only conditionally: NP ≠ co-RP, NP ⊄ io-BPP); the JLS assumptions already imply OWF, so iO and OWF are siblings on one imported base, not a chain — a diamond, not a ladder (`loop_io_concrete_forms.md`, `loop_lattice_io.md`).

**What would reverse it:** a non-black-box construction of CRH from OWF; a proof of OWPF from OWF or from OWP; the injective one-way sharp t=2 XOR (remove the 1/p at fixed polynomial size); or a proof that some iO-derived atom is unconditionally strictly stronger than OWF.

### Q4 — Does any such atom exhibit a violator usable for slot (ii)?

**EXCLUDED for every held atom.** Slot (ii) requires a predicate `Q` of algorithms, *proved for every algorithm in the class*, that a fixed `f` violates. The answer-shape bound (Run 1494) ranged this against every banked verdict: seven slots constrained, exactly (ii) unfilled, (iii) owed as its witness twin. The hard-family spec (Run 1462) is the same result from the candidate side: K^t, CMMSA/GapLearn, AES/SHA-256, lattices and the manufactured witness-forward candidate all pass the six testable rows and all fail the same three unreadable rows — (2) proven average-case hardness, (5) all algorithms, (7) non-relativizing/non-natural. No candidate exhibits the premise; each converts it into another unproven statement. **What would reverse it:** exhibit a fixed poly-time family with *proven* average-case hardness, non-natural, non-relativizing, priced in actions, checked by a verifier that cannot produce `Q`. That single object would fill (ii) and (iii) at once.

### Q5 — Price of the would-be formalization (unpriced, with what would price it)

**UNPRICED** — the object to be formalized is not exhibited, so no honest price can be quoted (failure #4: a price needs unit, count, source of each factor, arithmetic). What would price it, in the two currencies held apart (Fig 12 :125-130; never summed):

| currency | unit | count | source of each factor |
|---|---|---|---|
| bits (statement) | one predicate `Q` statable without naming the poly-time class | 1 per candidate | slot (i), `the_answer_shape_bound.md` |
| bits (description) | one fixed family with a stated distribution | 1 per candidate | hard-family spec row 1 (Liu-Pass uniform; SIS/LWE stated distributions) |
| actions (proof) | one universal proof over all PPT adversaries | 1 (the unfilled slot) | slot (ii); hard-family spec rows 5, 7 |
| actions (verification) | one verifier unable to produce `Q` | 1 | slot (viii); Fig 10 :42 |
| witness side | one fixed `f` violating `Q` | 1 (owed twin) | slot (iii); Fig 9 :19 |

Arithmetic: 1 + 1 bits for the statement, 1 + 1 actions for the proof/verification, 1 witness — **two columns, no total**. The 2026 PPH does not reduce any entry: it buys a conditional construction, not the universal proof. **What would reverse it:** any source that supplies the universal proof would convert "unpriced" into a quoted price with the same five factors.

### Room verdict

**CLOSE AS PRICED; keep the gap named. Do not register a separator candidate.** The DECISION's first horn is not met: no atom is both (a) strictly stronger than OWF at a non-oracle-relative grade and (b) in possession of a violator for slot (ii). Every strictness datum in the opened record is either (a) oracle/black-box-relative (Simon, IR89, AS15, BD19, Mahmoody-Pass, Aalto 2026, the quantum-oracle result), or (b) conditional on a strengthened or added atom (HL18's OWPF, the 2026 PPH's rerandomizable commitments, iO's extra hypotheses). The named gap is **slot (ii) — the universal proof — with (iii) its witness twin**: an invariant of the algorithm class, proved, that a fixed `f` violates. It remains open. No formalization of a separator candidate is priced because there is no candidate to price; the price of the *would-be* formalization is given above as UNPRICED with its five factors.

---

## The six-question between-loop audit

1. **Where did you start, and how far have you come?** Started with "no non-relative strict atom is held" (inherited from Run 1432 and the non-black-box chain). Narrowed it: the only *new* "strictly stronger" atom found in a fresh world sweep (PPH > CRH, Nassar 2026/1785) is conditional on iO + OWF + rerandomizable commitments and is itself black-box separated from iO + OWF. Core residual **unchanged**: slot (ii) still unfilled. The sweep distributed the search over six new/ freshly opened sources; it did not find the atom.

2. **What traction has been found?** Settled and held: Minicrypt equivalence; one-way implications above it; every CRH/commitment separation black-box/oracle-relative; AS15's exponential-loss bound; HL18's CRH-from-strengthened-OWF; DJMW/LTW/GSV18/Viola refutations and barriers; iO as hub-and-unproved-atom with iO/OWF siblings; the 2026 PPH conditional separation. Refused terms, with what refused them: "OWF < PRF" (proven equivalence, Fig 12 :48/:65-66); "oracle separation = real-world strictness" (Fig 8 :40-43); "iO ⇒ OWF" (conditional only, and fails in the literature's P = NP world — reported as a conditional, not a claim about which side holds); "PPH is an unconditional strict atom" (conditional on added structure + self-separated, 2026/1785).

3. **What is still open, and what would close it?** Slot (ii) universal proof + (iii) violator. Closing rows: exhibit a fixed family with proven average-case hardness (hard-family spec rows 2/5/7); or prove OWPF-from-OWP / injective sharp t=2 XOR at fixed polynomial size; or give a non-black-box construction of CRH from OWF. Each is a separate row, never merged.

4. **What did the aggregate surface?** Unbundled, one per line: (a) Minicrypt = one equivalence class; (b) rungs above have one-way implications only; (c) all separations are black-box/oracle-relative; (d) non-black-box is a change of admissible reading, not a new atom; (e) OWPF general amplification refuted, permutation case open; (f) sharp XOR no-slack refuted in general, injective case open; (g) iO hub unproved, iO/OWF siblings (diamond, not chain); (h) PPH (2026) strictly stronger than CRH but conditional and self-separated; (i) slot (ii) unfilled, (iii) owed; (j) two grades and two currencies held apart; (k) this closure searched twice with no non-relative strictness.

5. **What is each one's status?** (a) must-remain-true; (b) must-remain-true; (c) must-remain-true of the *reduction-class* grade, not of existence; (d) must-remain-true; (e) excluded in general / possibly-true injectively; (f) excluded in general / possibly-true injectively; (g) must-remain-true of the conditional reading; (h) must-remain-true as a conditional datum, excluded as an unconditional one; (i) must-remain-true that it is unfilled; (j) must-remain-true (discipline); (k) must-remain-true — the room is spent on this closure.

6. **Which of them is a room?** Every question neither forced nor excluded: **R1** the injective one-way sharp t=2 XOR atom (remove the 1/p at fixed polynomial size) — OWED, not refuted; **R2** OWPF-from-OWP's super-polynomial gain (X8/T7) — OWED, the smallest sufficient piece for the CRH rung; **R3** the universal-proof slot (ii) itself — GAP/OWED, the standing premise. Forced ones are done; excluded ones are closed. R1 and R2 are OUTWARD imports (different closure: injective/permutation structure + code-aware reductions); R3 is the root premise and is not a technique room.

---

## The five-named-failures check

1. **Rooms that rename a closure.** Closure searched, named: the Minicrypt equivalence class and the rungs above it. Atom hoped for, named: a non-black-box import (OWPF, injective sharp t=2 XOR, CRH, or an iO-derived atom) strictly stronger without a relative qualifier. This closure was searched at Run 1432 and again here, with nothing new on the non-relative grade → **the room is spent; move to import**. The move is recorded (runs 1434-1440, 1455/1460; world 2026/1785), and this room is closed as PRICED rather than counted as reach.

2. **The anchor read too narrowly.** The claim "strictly stronger" is formal/mathematical, so the anchor is a proof in an opened source plus a figure line — not an experiment, not a cryptanalytic attack count. No formal term was demanded where the claim was not formal; no citation was accepted as a proof of existence. Simon '98 and IR89 are ATTRIBUTED-ONLY; the Aalto 2026 abstract is marked read-through-search with the direct page NOT SEARCHED; neither was used as a formal impossibility proof.

3. **Inert vocabulary.** Each framework term used, with the figure and the step it decides: *bond* (Fig 12 :46 — decides where strictness is carried); *closure/import* (Fig 6 :21-25 — decides what can move the wall); *round-trip gap* (Fig 4 :30-32 — the measurement of strictness); *underivable vs unreachable* (Fig 8 :40-43 — decides the instruction: go outside vs search more); *independence* (Fig 2 :31 — the parameter, not the product law); *two currencies* (Fig 12 :125-130 — keeps the grades from being summed); *ordinary term* (Fig 5 :65-66 — licenses binding the shape). Delete any of these and a step loses its anchor; none is decorative.

4. **Pricing that is descriptive.** The would-be formalization is marked **UNPRICED** with unit, count, source of each factor and the arithmetic in two columns, and the two currencies are never summed (Q5 table). A conditional construction is not reported as a price for the universal proof.

5. **Repetition as traction.** One loop per distinct question: this is Room B (atom grade), not Room A (proof-technique closure). Re-deriving the primitive ladder here is banked as **one** result from Run 1432, not counted as new reach. The only genuinely new traction is the world datum PPH (2026/1785), and it is a *conditional atom*, recorded as such — not counted as progress toward an unconditional separator.

---

## The next piece

**R1 — the injective one-way sharp t=2 XOR atom: remove the additive $1/p$ at fixed polynomial size for injective one-way $f$** (`loop_xor_slack.md` Q4/S10; `loop_sharp_xor.md` X7/X10). It is the smallest atom that is (a) not refuted in general — Viola 2026 refutes the dream form only for general/efficiently-invertible $f$, and DreamXOR's counterexample stops at injectivity by its own account — and (b) not oracle-relative by its statement, though any proof must be non-black-box (GSV18). With Goldreich-Levin and HL18 it yields the two-instance inequality and the CRH rung; it is therefore the cheapest contact with slot (ii) that remains open. Parallel narrower sufficient piece: **R2**, the super-polynomial gain $\alpha_2 \le \alpha_1 \cdot 2^{-\omega(\log n)}$ for a $2^{-n}$-hard permutation (X8/T7). **R3** — the universal proof itself — is the standing premise, not a technique room: exhibit one fixed family with proven average-case hardness and a `Q` it violates; no opened source supplies it. Both grades stay open and unclaimed; no lower bound against any circuit class is attempted or banked.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
