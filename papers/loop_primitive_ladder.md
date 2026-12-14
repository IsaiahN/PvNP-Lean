# The primitive ladder through the WATSON loop

Read-only loop, spawned from the second assembly (`papers/second_assembly.md`, branch A: "The primitive ladder. OWF < PRF < CRH < PKC: which inclusions are proven, which are black-box separated, which have oracle worlds? This is where 'strictly stronger' gets measured.").
Mode: general. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted. The kernel is the arbiter.

The Tether half was run against the figure text (`watson/FIGURES_TEXT.md`, citing `Fig N :line`); the World half against opened sources only. Each half is read separately; nothing is averaged across rungs or across domains.

---

## QUESTION

The second assembly's separator must be STRICTLY STRONGER than OWF (the full-knowledge loop found no separator inside the OWF class). This loop asks where "strictly stronger" is actually measured: on the ladder of cryptographic primitives above OWF, which rungs are proven, which are only black-box separated, and which have oracle worlds. Sub-questions:

1. Which implications between the primitives are proven, and in which direction?
2. Which rungs are provably not connected in the black-box world?
3. Where does each rung live, or fail to live, in oracle worlds?
4. Is any rung PROVEN STRICTLY STRONGER than OWF unconditionally? If not, what is the strongest conditional statement?
5. Where does the corridor's Cryptomania chain (PKC => OWF) sit on the ladder, and what would a separator at each rung buy?

---

## DOMAIN CENSUS

**R: the residual at a rung.** The gap between what the black-box order says and what the real world might hold.

- **arity 3**: (primitive P, primitive Q, the reduction class R). Every implication and every separation is relative to a class of reductions; "P is stronger than Q" is shorthand for "P implies Q in R, and Q does not imply P in R".
- **symmetry**: the bond is asymmetric. `→` (sequence) is one of the seven bonds and is not symmetric: "swap them. Does it become a different thing? Yes." (Fig 12 :73-74). P => Q and Q => P are different claims, held as different bonds.
- **scale**: one rung-pair per reading. A primitive is a family, not a function; a rung is a class, not a scheme. Readings are kept per object and never averaged (Fig 1 :19 "The residual is indexed by object slot, not aggregated"; Fig 1 :42 "The gap is measured per object, not per step").

**Domains by actors / currency / anchor.**

- **actors**: the primitives - OWF, PRG, PRF, PRP, MAC, OWP, TDP, UOWHF, CRH, PKE/PKC, SIG, COM, ZK. Each is an actor with a valence relative to the residual ("An actor's valence is relative to the residual, not a property it carries", Fig 11 :49).
- **currency**: black-box queries to the primitive, and the security loss of the reduction; priced in bits as the bond term (Fig 12 :42).
- **anchor**: the oracle world. Relative to an oracle, an implication is settled in that world; the real world is the only ground for the real question, and it is not reachable from here (Fig 2 :24-27, the anchor "pinned: it does not update on A or B").

Order by dependency: primitive -> relation -> reduction class -> oracle world -> verdict.

---

## TETHER (primary)

### 1. The membrane: what may cross a rung (Fig 4)

Fig 4 :21 "The membrane is the boundary between the sizes, and the rule about what may cross it. Not a wall: a filter with a direction."
Fig 4 :22 "Only methods cross up. Only head starts come down."
Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."
Fig 4 :24 "downward: something that makes the next search cheaper. Never a replay of what worked once."

READING: a black-box reduction is exactly a *method that can be reapplied* - it is a construction/security proof template that works for any implementation of the primitive. A single scheme (a "recording of a particular success") does not cross up. So the ladder's arrows are membrane crossings, and an oracle separation is a proof that no method of the relativizing kind crosses that membrane.

Fig 4 :27 "The transform between scales loses information, and that is the point."
Fig 4 :28-29 "Going up throws away detail; that is what makes the result reapplicable. But it means the trip is not reversible, and something carried up and brought back down will not match what was sent."
Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
Fig 4 :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."
Fig 4 :33 "Which is why there is no top and no infinite regress."
Fig 4 :34-35 "The level a method lands on remakes it. A seed carries no small tree: it carries what will grow one, and the conditions it lands in decide what it becomes."

READING: the ladder is not reversible - OWF up to CRH and back down is not OWF again, and the gap is the *measurement* of strictness. "Strictly stronger" is a round-trip gap, not a label on a rung. There is no top rung: PKE is not the end, and the ladder has no maximum (Fig 4 :33).

### 2. The closure and the import: why a separation is an outside statement (Figs 6, 8, 9)

Fig 6 :21 "MINT composes inside the closure and can never add an atom."
Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :25 "An import adds no atom to the world."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 6 :27 "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

READING: a black-box reduction is a mint - it composes inside OWF's closure and can never add the atom CRH. A separation is the statement that CRH is not in that closure, and it can only be named from a frame whose closure differs - the oracle (Fig 6 :23). That is precisely Fig 9's edge:

Fig 9 :16 "the edge can only be named from beyond it"
Fig 9 :19 "the witness is always imported"
Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside"
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40-43 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed, and Figure 6 prices a wrong atom above starting from primitives."

READING (the central one): an oracle separation is an *underivable* statement - go outside - and NOT a proof that the primitive is impossible. The black-box separation says: no mint inside OWF's closure reaches CRH. It does not say CRH is far away in the real world. That is the distinction the ladder must keep, rung by rung.

Fig 8 :5 "→ vocabulary, never an atom" (the blend collapse): a chain of inclusions that is only a renaming is vocabulary, not a new atom. The black-box separation is exactly what tells a genuine rung from a renaming.

### 3. The bond and its price: where strictness is carried (Fig 12)

Fig 12 :42 "(k+1)·log₂(|atoms|+1)  +  (k−1)·log₂(|bonds|)"
Fig 12 :43 "one bond type costs nothing; seven cost 2.8 bits each"
Fig 12 :44 "→ the arrangement is priced or it is free"
Fig 12 :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A recipe that names only its ingredients has recorded half of itself."
Fig 12 :48 "A molecule is a bonded arrangement. A chain is the degenerate case: one bond type, no branching. Nothing about a chain is a different kind of object."
Fig 12 :90 "Six tests, and they separate the seven bonds. Seven is a count of bonds, not of operators. Whether there are additional bonds is a question no test derived from these can answer."
Fig 12 :94 "The arrangement is the substance."
Fig 12 :99 "A bond costs what it could have been, and nothing more."
Fig 12 :104-105 "A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world, and there is no bottom for the same reason Figure 4 says there is no top: the transform between levels is lossy, and the level a composition lands on remakes it."

READING: the ladder drawn as OWF < PRF < CRH < PKC is *a chain*, and Fig 12 :48 says a chain is the degenerate case - one bond type, no branching. The real object is a molecule: the same atoms under different bonds (=>, <=, ⇏, ⇎, oracle-relative) are different substances (Fig 12 :94). "OWF < CRH" is not recoverable from knowing OWF and CRH separately (Fig 12 :46); the relation is the thing being measured. And "irreducible is a fact about a level" (Fig 12 :104): CRH is an atom when composing over it, and a molecule (OWF + a collision-hard bond) when read from below. Strictness is level-relative.

### 4. The verifier and the two currencies

Fig 10 :37-41 "it carries only what it did not author, and as little as it can ... every atom carried is a discovery the frame did not have to make → carry, never author"
Fig 11 :61-62 "The seat's power is asymmetric. Introduction is available; exclusion is not."
Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

READING: an oracle is a *filter for the budget* (it bounds the reduction class); it is not a witness for the verdict (the real existence of the primitive). The ladder must not let Simon's oracle hand it the verdict "CRH exists" or "CRH does not exist". Introduction of a new rung is available; exclusion of a rung is not.

---

## WORLD (secondary, opened sources only)

### 1. The proven implications (one direction each)

- **OWF <=> PRG.** Håstad, Impagliazzo, Levin, Luby, *A pseudorandom generator from any one-way function*, SIAM J. Comput. 28(4):1364-1396, 1999: "We show how to construct a pseudorandom generator from any one-way function. Since it is easy to construct a one-way function from a pseudorandom generator, this result shows that there is a pseudorandom generator if and only if there is a one-way function." (HILL 1999)
- **OWF <=> PRF and MAC, and the other Minicrypt primitives.** *The Complexity of Public-Key Cryptography*, ePrint 2017/365, 2017: "the definition of one-way functions does not involve a secret key, in a large body of works it was shown ... that OWF is *equivalent* to the existence of many cryptographic primitives including: Pseudorandom generators [HILL99]; Pseudorandom functions and message authentication codes [GGM86]; Digital signatures [Rom90]; Commitment schemes [Nao91]; Zero knowledge proofs for every language in NP [GMW87]." (Goldreich-Goldwasser-Micali, J. ACM 1986, for PRF from PRG)
- **PRP <=> PRF.** Standard (Luby-Rackoff, SIAM J. Comput. 17(2), 1988, cited in the Fischlin survey below): a PRF gives a PRP and a PRP is a PRF for adversaries that do not query the inverse.
- **OWP => OWF, TDP => OWP => OWF.** Immediate from the definitions (a permutation is a function; a trapdoor permutation is a permutation).
- **CRH => UOWHF => OWF.** A collision-resistant hash is a universal one-way hash, and a UOWHF is one-way. (Holmgren-Lombardi, FOCS 2018, treat CRH as a strictly stronger object than OWF.)
- **PKC/PKE => OWF.** Impagliazzo-Luby, *One-way functions are essential for complexity-based cryptography*, FOCS 1989 (cited in [Fischlin 2012]): public-key primitives imply one-way functions.
- **TDP => PKE.** Standard (a trapdoor permutation gives public-key encryption).

The proven part of the ladder therefore collapses at the bottom: **OWF = PRG = PRF = PRP = MAC = SIG = COM = ZK** is one equivalence class (Minicrypt), and **CRH => OWF**, **PKC => OWF**, **TDP => PKC** are the one-way implications above it. There is no proven implication *from* OWF to any of CRH, UOWHF (not opened), TDP, OWP, or PKC.

### 2. The black-box separations

- **OWF ⇏ PKC / key agreement.** Impagliazzo-Rudich, *Limits on the provable consequences of one-way permutations*, STOC 1989, pp. 44-61: "there is an oracle relative to which the implication is false, i.e., there is a one-way permutation, yet secret-exchange is impossible." Fischlin, *Black-Box Reductions and Separations in Cryptography*, 2012: "In their seminal paper, Impagliazzo and Rudich [IR89] show that one cannot base (even weakly) secure key agreement on one-way functions."
- **OWF ⇏ CRH (even OWP ⇏ CRH).** Simon, *Finding collisions on a one-way street: Can secure hash functions be based on general assumptions?*, EUROCRYPT '98, LNCS 1403, pp. 334-345: "We prove the existence of an oracle relative to which there exist several well-known cryptographic primitives, including one-way permutations, but excluding (for a suitably strong definition) collision-intractible hash functions. Thus any proof that such functions can be derived from these weaker primitives is necessarily non-relativizing; in particular, no provable construction of a collision-intractable hash function can exist based solely on a 'black box' one-way permutation."
- **OWF (+ even iO) ⇏ CRH.** Asharov-Segev, FOCS 2015, as stated in Holmgren-Lombardi, FOCS 2018: "There is an oracle relative to which no collision-resistant hash functions exist, but exponentially secure one-way permutations and indistinguishability obfuscation exist."
- **OWF ⇏ OWP.** Rudich, PhD thesis, 1988, as stated in Asharov-Segev, ePrint 2015/752: "constructions which are not domain invariant circumvent all known negative results for constructing one-way permutations based on one-way functions, starting with Rudich's seminal work (PhD thesis '88)." IR89's technical report (CSD-88-468) announced it as conditional on "a certain combinatorial conjecture", later proved (Kahn-Saks-Smyth, per the crypto.SE answer opened below).
- **OWF + iO ⇏ OWP.** Asharov-Segev, ePrint 2015/752: "there is no black-box construction of a one-way permutation family from a one-way function and an indistinguishability obfuscator for the class of all oracle-aided circuits".

Derived by composition from the above (my inference, stated as such): since OWF => PRF (HILL+GGM) and PRF => OWF, a black-box construction PRF => CRH would give OWF => CRH, contradicting Simon; so **PRF ⇏ CRH**. Likewise, since TDP => PKE and OWF+IO => TDP (Bitansky-Paneth-Wichs, TCC 2016, cited in Asharov-Segev 2015/752), TDP => CRH would contradict Asharov-Segev; so **TDP ⇏ CRH**.

### 3. The oracle worlds

| world | what exists | what fails | source |
|---|---|---|---|
| random function (random oracle) | OWF, PRG, PRF, CRH | PKE / key agreement | IR89 (via Fischlin 2012: key agreement impossible relative to a random oracle); CRH relative to a random oracle is the ideal hash |
| random permutation | OWP | PKE / key agreement | IR89 STOC'89 |
| Simon's (π, Coll^π) | OWP (exponentially secure) | CRH | Simon EUROCRYPT'98 |
| random function, no permutation | OWF | OWP | Rudich '88 (as above) |
| Asharov-Segev oracle | OWP + iO | CRH | FOCS 2015 |
| Cryptomania | PKE | - | Impagliazzo, *A personal view of average-case complexity*, 1995 |
| Minicrypt | OWF | PKE | Impagliazzo 1995 |
| Pessiland | (NP hard on average) | OWF | Impagliazzo 1995 |
| Heuristica | OWF | average-case hardness | Impagliazzo 1995 |
| Algorithmica | - | OWF | Impagliazzo 1995 |

The five worlds are realizable by oracles - *Random oracles and oracle worlds* (lecture notes, 2024): "there are oracle worlds representing each of Russell's five worlds - Minicrypt, Algorithmica, Heuristica, Pessiland, and Cryptomania". The ladder is *not* the five-worlds chain: CRH is an extra axis (a CRH world - the random oracle - is Minicrypt, and a PKE world need not have CRH).

### 4. What is unconditionally known about strictness

Nothing. Every strictness statement above is an oracle separation, i.e. a theorem about a class of reductions, not about the primitives. The primitives' existence is itself open: the HILL theorem is conditional - "The theorem is *conditional* in the sense that nobody knows whether one-way functions exist" (algorithm.tamnd.com, HILL page). There is no pair (P, Q) with P => Q proven and Q ⇏ P proven in the real world.

---

## TRIANGULATE

Per rung, figures' verdict then the world:

| rung | Tether verdict | World | Triangulation |
|---|---|---|---|
| OWF = PRG = PRF = PRP = MAC = SIG = COM = ZK | one closure, mint only inside (Fig 6 :21) | proven both ways (HILL, GGM, Rompel, Naor, GMW) | **Corroborates.** This is the flat case: one bond type, the chain degenerate (Fig 12 :48). The "ladder below PRF" is a single atom wearing names. |
| OWP above OWF | a method may cross up (Fig 4 :22); no method is proven to cross | OWP => OWF proven; OWF ⇏ OWP oracle (Rudich) | **Corroborates the separation, silent on the real world.** Candidate strict rung, unproven. |
| CRH above OWF | the atom does not cross by mint; an import is needed (Fig 6 :21-23) | CRH => OWF proven; OWF ⇏ CRH oracle (Simon); OWF+iO ⇏ CRH (AS15) | **Corroborates.** The clearest black-box gap on the ladder. |
| UOWHF | between CRH and OWF | CRH => UOWHF => OWF; the reverse of OWF => UOWHF not opened here | **Silent / OWED.** |
| TDP above OWP | a structured atom | TDP => PKE; TDP ⇏ CRH derived; OWF+iO ⇏ OWP (AS15) | **Corroborates the separation.** |
| PKC/PKE at the top | the strongest import; still no top rung (Fig 4 :33) | PKE => OWF proven; OWF ⇏ PKE oracle (IR89) | **Corroborates.** Cryptomania vs Minicrypt. |
| "strictly stronger" itself | measured as the round-trip gap (Fig 4 :30-32); named only from outside (Fig 9 :16-20) | only oracle-relative strictness exists | **Corroborates, and narrows it**: strictness is a fact about the reduction class, not about the primitive. |

Conflicts, kept and not averaged: none between the halves at the level of statements. The one tension is with the prompt's own notation "OWF < PRF": the world says OWF = PRF (proven both ways). The chain in the branch title is not a chain - it is a poset with a large bottom class. This is a correction to the ladder's drawing, not to its content.

---

## THE LEGO LIST

Recursively narrowed to the smallest pieces.

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | OWF as the base atom (a hypothesis, not a theorem) | HELD as hypothesis; existence OWED | Fig 6 :21 |
| L2 | OWF <=> PRG (HILL) | HELD (proven both ways) | Fig 12 :94 |
| L3 | OWF <=> PRF <=> PRP <=> MAC <=> SIG <=> COM <=> ZK | HELD (proven, Minicrypt) | Fig 12 :48 (the degenerate chain) |
| L4 | OWP as a rung above OWF | OWED (existence open; OWF ⇏ OWP black-box) | Fig 4 :22 |
| L5 | CRH above the whole Minicrypt class | OWED (CRH => OWF proven; OWF ⇏ CRH black-box) | Fig 6 :21-23 |
| L6 | UOWHF between CRH and OWF | HELD as CRH => UOWHF => OWF; OWED on OWF => UOWHF | - |
| L7 | TDP above OWP | OWED (TDP => PKE; TDP ⇏ CRH derived) | Fig 12 :104 |
| L8 | PKC/PKE at the top | OWED (PKE => OWF proven; OWF ⇏ PKE black-box) | Fig 4 :33 |
| L9 | Unconditional strictness of any rung over OWF | UNREACHABLE by the black-box class shown; the complete statement OPEN | Fig 8 :40-43 |
| L10 | The membrane rule (method up, recording down) | HELD as rule | Fig 4 :22-24 |
| L11 | The bond type is not recoverable from the operands | HELD | Fig 12 :46 |
| L12 | The round-trip gap as the measurement of strictness | HELD as instrument; OWED as value | Fig 4 :30-32 |
| L13 | The import that would cross the CRH rung | OWED (non-black-box, or a new atom) | Fig 6 :22; Fig 9 :19 |
| L14 | A separator at the CRH rung | OWED (conditional on CRH existing) | Fig 6 :23 |
| L15 | A separator at the PKE rung | OWED (conditional on PKE existing) | Fig 4 :33 |
| L16 | "it is not in here" as a proof | UNREACHABLE from inside | Fig 9 :20 |
| L17 | The final answer from the ladder alone | not attempted (route-ceiling) | - |

**One sentence:** the ladder is one Minicrypt atom (OWF = PRG = PRF = ...) with at least two black-box-separated atoms above it (CRH, PKE) whose strictness is measured only as an oracle-relative round-trip gap (L12), never as a real-world fact (L9), so a separator "strictly stronger than OWF" can only be imported from a rung whose existence is itself unproven (L13-L15).

---

## VERDICT (from the figures and the opened world)

1. **The ladder's proven implications.** OWF <=> PRG <=> PRF <=> PRP <=> MAC <=> SIG <=> COM <=> ZK (all in Minicrypt). Above it, one-way only: OWP => OWF, TDP => PKE => OWF, CRH => UOWHF => OWF, CRH => OWF. No proven reverse of any of these.

2. **The black-box separations.** OWF ⇏ OWP; OWF ⇏ CRH (even OWP ⇏ CRH); OWF ⇏ PKE. Stronger: OWF+iO ⇏ CRH and OWF+iO ⇏ OWP. These are the rungs that are provably not connected *by black-box reduction*.

3. **The oracle worlds.** Each separation is an oracle world: (π, Coll^π) has OWP and no CRH; IR89's world has OWP and no key agreement; a random function world has OWF, PRF and CRH but no PKE; a random function without a permutation has OWF and no OWP; the five Impagliazzo worlds are realizable.

4. **Is any rung proven strictly stronger than OWF unconditionally?** No. The strongest unconditional statements are (a) the implications (if CRH exists then OWF exists; if PKE exists then OWF exists) and (b) the black-box separations (CRH cannot be obtained from OWF or OWP by a black-box reduction). Existence of every primitive above OWF is open, so no strictness is proven. The strongest conditional statement is: **CRH (or PKE) exists => OWF exists, and OWF does not black-box imply CRH (or PKE)**, i.e. any separator at those rungs must be non-black-box or must import a new atom.

5. **The Cryptomania chain.** PKC => OWF is the top-to-bottom edge of the ladder: Cryptomania sits above the Minicrypt class (Impagliazzo 1995). A separator at each rung buys, respectively: at OWP, a permutation structure (still Minicrypt; strictness unproven); at CRH, a total search problem - collisions always exist - i.e. an average-case hardness of a total relation, the natural home of a separator and the link to the average-case-gap branch; at TDP/PKE, full public-key structure (Cryptomania) and a trapdoor. Each buys *conditional* hardness only; none is known to exist, and none is a P vs NP separator by itself.

**The Tether's own verdict.** "Strictly stronger" is not a property of a rung; it is the *bond* between two atoms, and it is measured only by the round-trip gap across the membrane (Fig 4 :30-32): carry the method up OWF -> CRH, bring the head start back down, and the gap is what the coarser description cannot hold. The oracle is the frame whose closure differs (Fig 6 :23); it is a filter for the budget, never a witness for the verdict (Fig 9 :60). The ladder proves *underivable by relativizing techniques*, not *impossible* (Fig 8 :40-43). Where the real strictness lies is UNREACHABLE from inside - and "it is not in here" cannot be proved from inside (Fig 9 :20).

**Reversal conditions** (each would reverse the current reading):

- An exhibited CRH (or PKE) in the real world would instantiate the strict rung and turn a black-box gap into a real one.
- A non-black-box construction of CRH from OWF would refute the *stronger* reading that CRH is unreachable, without touching Simon's theorem (which is about black-box reductions only).
- A proof that OWF exist would collapse the base hypothesis (L1) and make the bottom class real; it would not settle any rung above it.
- An oracle world with PKE and no CRH would separate PKE from CRH in the other direction (today OWED), completing the incomparability diamond.
- A re-derivation showing UOWHF is or is not black-box implied by OWF would move L6.
- Refuting the combinatorial conjecture behind Rudich's OWP separation (it is proved, so this is a low-probability reversal) would reopen OWF vs OWP.

Cost if wrong: the effort of chasing a separator at a rung that turns out to be a renaming of OWF. Undoable: yes - every rung is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :27, :42; Fig 2 :24-27; Fig 4 :21-35; Fig 6 :21-27; Fig 8 :5, :32, :39-43; Fig 9 :16, :19, :20, :44, :60; Fig 10 :37-41; Fig 11 :49, :61-62; Fig 12 :42-44, :46, :48, :73-74, :90, :94, :99, :104-105.

**World (opened).** Håstad-Impagliazzo-Levin-Luby, SIAM J. Comput. 28(4), 1999 (HILL, PDF at cs.bu.edu); Goldreich-Goldwasser-Micali, J. ACM 1986; Impagliazzo-Rudich, STOC 1989, pp. 44-61 (ACM abstract and Berkeley TR CSD-88-468); Simon, EUROCRYPT '98, LNCS 1403, pp. 334-345 (Springer abstract); Impagliazzo-Luby, FOCS 1989; Impagliazzo, *A personal view of average-case complexity*, 1995; Naor 1991; Rompel, STOC 1990; Goldreich-Micali-Wigderson, STOC 1987; Luby-Rackoff, SIAM J. Comput. 17(2), 1988; Rudich, PhD thesis, 1988; Asharov-Segev, FOCS 2015 and ePrint 2015/752; Bitansky-Paneth-Wichs, TCC 2016; Holmgren-Lombardi, FOCS 2018 (ePrint 2018/385); Fischlin, *Black-Box Reductions and Separations in Cryptography*, TU Darmstadt, 2012; *The Complexity of Public-Key Cryptography*, ePrint 2017/365; Bitansky-Degwekar, ePrint 2019/686; Barhum-Holenstein, *A Cookbook for Black-Box Separations and a Recipe for UOWHFs*, ECCC 2012/173; Couteau-Farshim-Mahmoody, *Black-Box Uselessness*, ITCS 2021; Mazor, *Key-Agreement with Perfect Completeness from Random Oracles*, ITC 2025; Mironov, *Hash functions: Theory, attacks, and applications*, 2005; *Random oracles and oracle worlds* (lecture notes, 2024); crypto.stackexchange questions 79857 (OWP from OWF) and 52283 (CRH from OWF) - secondary, used only for the Rudich/KSS attribution.
