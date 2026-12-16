# ROOM L — the quantum lift (Room I's named piece)

```
DECIDES: if a theorem or a named route exists that lifts a quantum one-way
object (OWSG, PRS, EFI, one-way puzzle) to the CLASSICAL fixed family with
complexity implications (i.e., derives classical one-wayness or P!=NP-grade
separation) -> register the route and price the formalization; if the lift is
provably not known in either direction and no route is named -> close as
NO-LIFT-ROUTE, keep OWED. A = B -> do not run it.
HOURS: one document pass; no builds.
PRIOR CASE: Run 1508 (Room I: OWSG existence has NO complexity implications;
PRS exist at oracles with BQP=QMA; the lift named, not run), Run 1432
(Minicrypt equivalence), Run 1462 (the exhibit must imply the separation -
most one-way-looking things do not).
ANALOGUE: a lift is a one-way implication crossing the quantum/classical
boundary of the premise (actors / currency / anchor = quantum primitive /
implication theorem / the classical family).
LIMIT: quantum-to-quantum implications are not lifts; oracle-relative results
are not lifts; state which direction each opened theorem proves.
```

Scope line: NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class
attempted or banked (the route-ceiling clause); the two grades (formal /
protocol) never merged; every conditional premise stays formally open; the
kernel is the arbiter. This file writes only its own artifact; it does not
append to the record and does not commit.

## 1. QUESTION

Does any theorem or named route lift a quantum one-way object — OWSG, PRS,
EFI, one-way puzzles — to the CLASSICAL fixed family with complexity
implications (classical one-wayness, or a P!=NP-grade separation)?
Unbundled: (Q1) OWSG → classical; (Q2) PRS → classical; (Q3) EFI → classical;
(Q4) one-way puzzles → classical; (Q5) direction bookkeeping — which
direction does each opened theorem actually prove. A != B was checked: Room I
hunted whether the objects EXHIBIT the premise; Room J counted
phenomenon-crypto SEATS; this room hunts the IMPLICATION ROUTE across the
quantum/classical boundary — a distinct closure, not a rename.

## 2. DOMAIN CENSUS (Fig 1 :19/:22 — per object, never averaged)

**R by arity · symmetry · scale.** Arity 2: (quantum primitive, implication
theorem) with the lift as the bond — a one-way implication that must CROSS a
frame boundary. Symmetry: the classical direction (OWF → quantum) is proved
trivially; the quantum direction is where the asymmetry lives, so the lift is
a NON-SYMMETRIC bond (Fig 12 :70-73: swap the operands and it becomes a
different thing). Scale: one primitive per row, one oracle world per test,
one target family — never averaged.

| # | domain | actors | currency | anchor |
|---|--------|--------|----------|--------|
| D1 | the OWSG row | Samp/Ver, the key-finding adversary | copy count, inversion advantage | the primitive's definition (MY22) |
| D2 | the PRS row | the keyed state family, the distinguisher | copies, trace-distance advantage | the primitive's definition (JLS18) |
| D3 | the EFI row | the two samplers, the distinguisher | statistical vs computational gap | the primitive's definition (BCQ23) |
| D4 | the OWPuzz row | Samp/Ver over (k,s), the key-finder | sampling ease, solving hardness | the primitive's definition (KT24) |
| D5 | the oracle worlds | the oracle, the relativized adversary | relativized class inclusions | the oracle model |
| D6 | the lift target | the classical fixed family, its inverter | proven average-case hardness | the premise R3 / slot (ii) |

D1–D4 are a PARTITION by object (never averaged — each row's verdict is its
own). D5 is the UNION'S test bench: the same lift claim relativized at each
oracle world. D6 is the single target the four rows are asked to reach.
Dependency order: D1–D4 (the objects) → D5 (the relativizing tests) → D6
(the target the premise actually needs).

## 3. TETHER (primary — verbatim, opened this session, BEFORE concluding)

> Fig 13 :36 "cannot: adjacency is not duration, an ordering is not a pathway, a pathway is not a direction. If two members drew on the same underlying fact,"
> Fig 13 :37 "their agreement would carry no information, and one of them would be redundant rather than minimal."
> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."
> Fig 9 :19 "the witness is always imported"
> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
> Fig 8 :39 "So a search that finds nothing is never a proof of absence."
> Fig 2 :20-21 "so the agreement is the pool talking, / not two frames confirming each other"
> Fig 12 :125 "A composition costs in two currencies, and they do not add."
> Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

READING per domain, with the strain test:

- **D6 (the target) is governed by Fig 13 :36.** "adjacency is not duration,
  an ordering is not a pathway" — a quantum one-way object and a classical
  one-way function are different READINGS; the lift claim is exactly that one
  reading implies the other, and Fig 13 :37 says what agreement among the
  quantum objects is worth: "their agreement would carry no information" —
  one evidence pool (Fig 2 :20-21). **Mark: the governing line for the
  verdict.**
- **D1–D4 are governed by Fig 1 :22** (per object, never averaged) — four
  separate rows, four separate verdicts.
- **D5 is governed by Fig 9 :60.** Oracle separations are FILTERS for the
  budget: they rule out relativizing routes and narrow the search, and Fig 9
  :60 forbids letting a filter hand the verdict — an oracle world does not
  prove the lift impossible, it proves the lift not relativizing.
- **The failed route search is governed by Fig 8 :39.** "a search that finds
  nothing is never a proof of absence" — NO-LIFT-ROUTE is a statement about
  what the literature holds today, not about what cannot exist.
- **A found lift would be governed by Fig 9 :19 + Fig 6 :24** — a witness
  imported from the quantum frame, debited against that frame's
  independence, and priced in two currencies (Fig 12 :125).

**Strain test (per common rule 2):** Fig 4's membrane ("Only methods cross
up. Only head starts come down.", :22) governs SCALES, not the
quantum/classical frame boundary — a lift is a cross-FRAME implication, so
Fig 4 is cited here only as the one-way-crossing analogy and the governing
lines are Fig 13 :36 (different readings), Fig 6 :23 (differing closure),
Fig 9 :60 (filter vs verdict). Re-census would move the domain; none needed.

## 4. WORLD (secondary — sources opened this pass, each with its DIRECTION)

- **Kretschmer, "Quantum Pseudorandomness and Classical Complexity", TQC 2021, LIPIcs 197, 2:1–2:20, arXiv:2103.09320** (opened at full abstract/text level). "We construct a quantum oracle relative to which BQP = QMA but cryptographic pseudorandom quantum states and pseudorandom unitary transformations exist" and "our construction is a black-box separation between PRUs and all quantum-secure classical cryptography – a relativized world in which any computationally-secure cryptography must use quantum communication." Also "pseudorandom states do not exist if BQP = PP." **DIRECTION: an oracle world — PRS/PRUs WITHOUT any classical cryptography (hence without classical OWFs). It is a FILTER against a relativizing lift (D2 → D6), never a verdict on existence.** Re-cited from Run 1508's Room I, not re-derived.
- **Brakerski, Canetti, Qian, "On the Computational Hardness Needed for Quantum Cryptography", ITCS 2023, LIPIcs 251, 24:1–24:21; ePrint 2022/1181** (opened, full text via ePrint/abs pages). "Clearly, any quantum-hard EFID pair is also an EFI pair. On the other hand, it is unknown whether existence of EFI pairs implies the existence of (classical) pseudorandom generators or one-way functions. Indeed, via existing works (for example, [Kre21] combined with [AQY21, Theorem 4.1]), such an implication is false in the relativizing setting." And: "Furthermore, all these equivalences relativize. Thus, Kretschmer's oracle separation [Kre21] immediately generalizes to show that none of the objects constructible from EFI pairs (or pseudorandom states) imply the existence of one-way functions (post-quantum or not) in a relativizing way." **DIRECTION: the open question Q3 IS NAMED (EFI → classical PRG/OWF) and its known status is stated — false relativizing; no route given. This is the room's central document: the question is named, the route is not.**
- **Kretschmer, Qian, Tal, "Quantum-Computable One-Way Functions without One-Way Functions", STOC 2025, pp. 189–200, arXiv:2411.02554** (opened, full abstract + main-result section). "We construct a classical oracle relative to which P = NP but quantum-computable quantum-secure trapdoor one-way functions exist. This is a substantial strengthening of the result of Kretschmer, Qian, Sinha, and Tal (STOC 2023), which only achieved single-copy pseudorandom quantum states relative to an oracle that collapses NP to P. For example, our result implies multi-copy pseudorandom states and pseudorandom unitaries, but also classical-communication public-key encryption, signatures, and oblivious transfer schemes relative to an oracle on which P = NP. Hence, in our new relativized world, classical computers live in 'Algorithmica' whereas quantum computers live in 'Cryptomania'". And: "As a corollary, all of these cryptographic schemes are separated from P != NP (thus OWFs) as well." **DIRECTION: the STRONGEST no-lift datum — at a CLASSICAL oracle with P = NP, quantum one-wayness in its strongest known forms (quantum-computable trapdoor OWFs, multi-copy PRS, PRUs, QCCC PKE) coexists with P = NP, so no object of this class lifts to the classical fixed family or to a P != NP-grade separation in a relativizing way. Filter, not verdict (Fig 9 :60).**
- **Khurana, Tomer, "Commitments from Quantum One-Wayness", STOC 2024; arXiv:2310.11526; DOI 10.1145/3618260.3649654** (opened, full abstract + the classical remark). Theorem 1.1: "One-way state generators with pure state outputs imply quantum bit commitments." Theorem 1.2: "One-way state generators with pure state outputs imply one-way puzzles." The classical comparison, quoted: "In a classical world, this generalization is unnecessary: one-way puzzles are equivalent to one-way functions. One direction ... is straightforward ... In the other direction, a one-way function can be obtained from a classical one-way puzzle by 'pulling out' the (uniform) randomness r used by Samp ... However, the conversion above is no longer applicable when Samp is quantum, because there may be no equivalent deterministic, efficient function that on input uniform randomness, outputs (k,s) distributed according to the output of Samp." Open question 4: "Is there a quantum analogue to the classical implication from one-way puzzles to one-way functions? In other words, does the existence of one-way puzzles with hardness over arbitrary distributions imply one-way primitives with hardness over uniform inputs?" Also: "if verification were efficient, then a QMA oracle would be capable of breaking one-way puzzles, but such an oracle is unlikely to break OWSG [Kre21]." **DIRECTION: quantum → quantum (OWSG → commitments, OWSG → puzzles). The one NAMED ROUTE adjacent to the lift — the classical randomness-pulling mechanism — is LOCATED and FAILS at a stated step (no equivalent deterministic efficient sampler), and the named open question targets uniform-input QUANTUM primitives, not the classical family. No classical route.**
- **Batra, Jain, "Exponential Quantum One-Wayness and EFI Pairs", FOCS 2024; arXiv:2404.13699** (opened, abstract). "(mixed) OWSGs ⟹ (mixed) IV-OWSGs ≡_exp EFI pairs, where ≡_exp denotes equivalence up to exponential security." **DIRECTION: quantum → quantum (OWSG → EFI, with an exponential loss via the inefficient-verifier variant).**
- **Cavalar, Goldin, Gray, Hall, Liu, Pelecanos, "On the Computational Hardness of Quantum One-Wayness", Quantum 9, 1679 (2025), arXiv:2312.08363** (opened at the journal page, abstract + full author list). "Unlike in the classical setting, it is not known whether either primitive can be built from the other. ... to the best of our knowledge, the existence of one-way state generators has no known implications in complexity theory." And in the same abstract: "We also show that any one-way state generator can be broken by a quantum algorithm with classical access to a PP oracle." And: "We also outline a new route towards a black-box separation between one-way state generators and quantum bit commitments." **DIRECTION: the two sentences are kept SIDE BY SIDE (common rule 6): the "no known implications" claim reads on P != NP-grade/classical implications, while the PP-oracle break in the same paper yields OWSG ⟹ BQP != PP — a quantum-frame implication, which under this room's LIMIT is NOT a lift.**
- **Behera, Malavolta, Morimae, Mour, Yamakawa, "A New World in the Depths of Microcrypt: Separating OWSGs and Quantum Money from QEFID", EUROCRYPT 2025, LNCS 15607, pp. 23–52; arXiv:2410.03453; ePrint 2024/1567** (opened, abstract + theorem statements). "There exists a unitary oracle relative to which exponentially-hard QEFID pairs exist but OWSGs do not" (Cor 1.2: EFI vs OWSG); Cor 1.4: "There exists a unitary oracle relative to which OWPuzzs exist, but OWSGs do not"; "we show that a variant of OWSG that allows verification to be inefficient is, in fact, equivalent to quantum commitments [BJ24]". **DIRECTION: quantum → quantum SEPARATIONS (EFI ↛ OWSG; OWPuzz ↛ OWSG) — the quantum web itself is not a chain; a fortiori no classical route through it.**
- **Bostanci, Chen, Nehoran, "Oracle Separation Between Quantum Commitments and Quantum One-wayness", arXiv:2410.03358; ePrint 2024/1568** (opened, abstract). "We show that there exists a unitary quantum oracle relative to which quantum commitments exist but no (efficiently verifiable) one-way state generators exist. ... Our results rule out any black-box construction." **DIRECTION: quantum → quantum black-box separation (commitments ↛ OWSG).**
- **Mantri, "EFI Pairs Without One-Way Puzzles: Oracle Separations from Communication Complexity", arXiv:2609.11901 (2026)** (opened, abstract). "One-way puzzles imply EFI pairs, and whether the converse holds is open. We construct a single classical oracle relative to which one-way puzzles do not exist, even with an unbounded verifier, while an EFI pair survives ... **DIRECTION: quantum → quantum separation at a CLASSICAL oracle (EFI ↛ OWPuzz); again intra-frame.**
- **Batra, "EFI ⟺ 1PRS", arXiv:2610.18799 (2026, v2 2026-11-24)** (opened, abstract page with author list). "We remove the non-uniformity in their construction and prove that EFI pairs are equivalent to expanding 1PRS. ... Together with the equivalence of statistically verifiable one-way state generators and commitments proved by Batra and Jain [BJ24], this gives a quantum analogue of the classical equivalence between one-way functions, commitments, and pseudorandom generators." It also reports that Cavalar et al. [CCC+26] "obtained a non-uniform meta-complexity characterization of EFI pairs". **DIRECTION: quantum → quantum EQUIVALENCE — the quantum Minicrypt web completes (EFI ⟺ 1PRS ⟺ svOWSG/commitments). One frame's internal web buys no independence (Fig 2 :20-21) and no lift.**
- **Morimae, Yamakawa, "One-Wayness in Quantum Cryptography", TQC 2024, LIPIcs 310, 4:1–4:21; arXiv:2210.03394** (opened, full text). "We introduce an incomparable variant of OWSGs, which we call secretly-verifiable and statistically-invertible OWSGs, and show that they are equivalent to EFI pairs." Open questions: "OWSGs = EFI? Or at least can we show OWSGs → EFI ... or EFI → OWSGs?"; "What are the classical complexity assumptions necessary for the existences of other primitives, such as OWSGs, private-key quantum money schemes, and EFI pairs?" **DIRECTION: the classical-implication question is NAMED AS OPEN (open problem 7) — again the question, not a route.**
- **Nikolopoulos, "Quantum one-way functions and related cryptographic primitives", New Journal of Physics 28, 081202 (2026)** (opened at abstract/fragment level). "The precise relationship between EFI pairs and OWSGs remains an active topic of investigation. One reason is that one-wayness alone does not, in general, imply indistinguishability." **DIRECTION: status statement only; corroborates the open web.**
- **Barhoush, Nishimaki, Yamakawa et al., "From Worst-Case Hardness of NP to Quantum Cryptography via Quantum Indistinguishability Obfuscation", ICALP 2026** (opened, abstract). "(C, C, C)-iO implies IND-CPA secure PKE and (post-quantum) OWFs"; under NP not subset of i.o.BQP, quantum iO variants "imply OWSGs and EFI pairs". **DIRECTION: classical premise → both classical OWFs and quantum primitives. NOT a lift — the direction runs FROM the classical hardness premise; recorded to keep the direction bookkeeping complete.**

**NOT SEARCHED this pass (never ABSENT):** Cavalar, Goldin, Gray, Hall, "A
Meta-Complexity Characterization of Quantum Cryptography", arXiv:2410.04984
(only the mention inside 2610.18799's abstract was read); Gulati, Khurana,
Tomer, "How Not to Build Microcrypt", arXiv:2609.30253 (2026) — title
suggests impossibility results for building Microcrypt, unopened; Khurana,
Tomer, "Founding Quantum Cryptography on Quantum Advantage, or, Towards
Cryptography from #P-Hardness", arXiv:2409.15248 (title-level only); the
full texts of Behera et al. and Mantri beyond their abstracts and theorem
statements; Chung, Goldin, Gray Crypto'24 (2402.17715) beyond its citation
line. Goldin-Morimae-Mutreja-Yamakawa, "CountCrypt", arXiv:2410.14792
(one-way puzzles cannot exist if BQP = PP) was opened in Run 1508's Room I
and is re-cited, not re-derived.

**Conflict check:** no opened source contradicts a figure. The one
intra-source tension — Cavalar et al. 2025's "no known implications in
complexity theory" beside its own PP-oracle break — is kept side by side and
resolved by the room's discipline: the PP break is quantum-frame, so it is
not a lift and not a classical complexity implication.

## 5. VERDICT (per object, never averaged)

- **Q1: OWSG → classical fixed family?** NO ROUTE. No opened source states a theorem or a construction route; Cavalar et al. 2025 state verbatim that OWSG existence "has no known implications in complexity theory" (read at the classical grade); the nearest implication in the same paper is OWSG ⟹ BQP != PP via the PP-oracle break — quantum-frame, not a lift. Relativizing status: quantum-computable trapdoor OWFs (which give OWSGs) exist at the STOC 2025 classical oracle WITH P = NP, so the lift is FALSE relativizing even against the strongest collapse. **Status: the route EXCLUDED at this pass (NO-LIFT-ROUTE); the unrelativizing lift POSSIBLY TRUE (Fig 8 :39 — a search finding nothing proves nothing). Reverser:** a non-relativizing theorem deriving a classical OWF (or any classical one-way object) from an OWSG.
- **Q2: PRS → classical?** NO ROUTE. Kre21's quantum oracle holds PRS/PRUs with NO classical cryptography ("a black-box separation between PRUs and all quantum-secure classical cryptography"); KQST+ STOC 2025 hold multi-copy PRS at a classical oracle with P = NP. **Status: route EXCLUDED; relativizing lift EXCLUDED at both a quantum and a classical oracle; unrelativizing lift POSSIBLY TRUE. Reverser:** a theorem deriving classical pseudorandomness (PRG/OWF) from PRS of any copy-count regime.
- **Q3: EFI → classical?** NO ROUTE, and the QUESTION IS NAMED by BCQ23 verbatim ("it is unknown whether existence of EFI pairs implies the existence of (classical) pseudorandom generators or one-way functions") with its known status stated ("such an implication is false in the relativizing setting"; "none of the objects constructible from EFI pairs ... imply the existence of one-way functions ... in a relativizing way"). **Status: route EXCLUDED at this pass; relativizing lift EXCLUDED (BCQ23's own boundary); unrelativizing lift POSSIBLY TRUE — the field's own named open question. Reverser:** a non-relativizing construction of classical PRGs (hence OWFs, by the classical web) from EFI pairs.
- **Q4: one-way puzzles → classical?** NO ROUTE. The one adjacent named mechanism — the classical puzzle → OWF conversion by pulling out the uniform randomness of Samp — is LOCATED in KT24 and its transfer FAILS at a stated step ("there may be no equivalent deterministic, efficient function that on input uniform randomness, outputs (k,s)"). The named open question (KT24 q4) targets uniform-input QUANTUM primitives. CountCrypt (Run 1508): puzzles cannot exist if BQP = PP, so OWPuzz ⟹ BQP != PP — quantum-frame. Mantri 2026: EFI ↛ OWPuzz even at a classical oracle. **Status: route EXCLUDED at this pass; unrelativizing lift POSSIBLY TRUE. Reverser:** a quantum analogue of the randomness-pulling conversion that lands on a CLASSICAL function.
- **Q5: direction bookkeeping (the LIMIT clause, stated per theorem).** Classical → quantum: OWF ⟹ EFI (a quantum-hard EFID is an EFI, BCQ23) and OWF ⟹ OWSG/PRS — PROVED, trivial. Quantum → quantum (proved implications): OWSG_pure ⟹ commitments and OWPuzz (KT24); (mixed) OWSG ⟹ IV-OWSG ≡_exp EFI (BJ24); EFI ⟺ commitments/OT/MPC/QZK (BCQ23); EFI ⟺ svOWSG (BJ24, as reported in 2410.03453); EFI ⟺ 1PRS (Batra 2026); QEFID ⟹ OWPuzz and EV-OWPuzz ⟹ OWSG (CGG24 via Behera et al.); UCSG ⟹ pure OWSG (Behera et al. Thm 1.6). Quantum → quantum (proved separations): EFI ↛ OWSG (Behera et al., unitary oracle); commitments ↛ OWSG (Bostanci-Chen-Nehoran); EFI ↛ OWPuzz (Mantri, classical oracle); EV one-wayness ↛ IV one-wayness (both 2024/1568 and 2410.03453). Quantum → classical: NOT KNOWN, false relativizing (Kre21; KQST+ STOC 2025; BCQ23's statement). Complexity implications actually held by the quantum objects: BQP != PP (from PRS, Kre21; from OWSG, Cavalar et al. 2025; from OWPuzz, CountCrypt) — quantum-frame, NEVER the P != NP grade; and a meta-complexity characterization of EFI (Cavalar et al. 2410.04984 — NOT OPENED this pass). The nearest classical-adjacent object found is the quantum-iO line (ICALP 2026), whose direction runs FROM a classical hardness premise and therefore proves nothing about a lift.
- **The premise's shape, checked:** the corridor's separator must be strictly stronger than OWF and yield the classical fixed family (Run 1430; Run 1462: "the exhibit must imply the separation"). Every quantum object sits BELOW the classical family in the only proved direction (classical → quantum is trivial; quantum → classical is open and false relativizing), so a quantum exhibit could not discharge the premise even if it existed — the quantum route is DIVERGENT (Room I's banked constraint, re-confirmed here at the route level, banked as ONE reading, not new reach).

**ROOM VERDICT: NO-LIFT-ROUTE; the premise stays OWED.** No opened source
holds a theorem or names a route lifting any of the four quantum one-way
objects to the classical fixed family with complexity implications. The
classical direction is proved trivially, the quantum direction is the
field's own named open question with an explicitly stated relativizing
falsity, every named route in the literature is intra-quantum, and three
independent oracle worlds (a quantum oracle with BQP = QMA, a classical
oracle with P = NP, a unitary oracle with EFI and no OWSG) fence the lift
into the non-relativizing grade — the same grade the corridor already
requires of any separator (Run 1434's non-black-box reading). No route is
registered and no formalization is priced: there is nothing to formalize at
this pass, and the price is UNPRICED with its pricing condition named — a
non-relativizing construction route would be a molecule of (quantum
primitive → classical sampler/decision procedure) bonds, priced in both
currencies (Fig 12 :125) once one exists.

## 6. The six-question between-loop audit

1. **Start → now:** started at Room I's named row ("whether a quantum object
   lifts to the classical fixed family ... not known in either direction that
   would matter"); the residual is UNCHANGED at the slot (no lift route
   exists) and NARROWED on the route space: the lift is now fenced to the
   non-relativizing grade by three oracle worlds, the direction bookkeeping
   is complete for every opened theorem, and the field's own open questions
   are located (BCQ23; MY22 q2/q7; KT24 q4).
2. **Traction held:** BCQ23's named open question + relativizing falsity;
   KQST+ STOC 2025's classical-oracle Algorithmica/Cryptomania split (NEW
   this pass); Kre21's PRS-vs-all-classical-crypto oracle separation
   (re-cited); KT24's located failure of the classical randomness-pulling
   mechanism (NEW as a located step); the completed quantum equivalence web
   EFI ⟺ 1PRS ⟺ svOWSG (Batra 2026, NEW); the intra-quantum separations
   (Behera et al.; Bostanci-Chen-Nehoran; Mantri — NEW); OWSG ⟹ BQP != PP
   (Cavalar et al., kept side by side with "no known implications").
   Refused terms: "OWSG → EFI is a lift" (quantum-to-quantum, the LIMIT
   clause); "the oracle worlds prove no lift exists" (Fig 9 :60 — filters,
   never the verdict); "no known implications" read as including the PP break
   (side by side, not averaged); "classical → quantum unknown" (it is proved
   trivially; the asymmetry is one-way).
3. **Still open, what closes it:** the unrelativizing quantum → classical
   lift. It closes with a NON-RELATIVIZING construction or impossibility —
   operands (which quantum object), bond (the conversion step), and the
   classical object it lands on, priced in both currencies. The
   meta-complexity characterization of EFI (2410.04984, NOT OPENED) is the
   nearest object that could re-describe the lift in effect terms.
4. **Aggregate (unbundled):** (a) OWSG no classical route, false relativizing
   at P = NP; (b) PRS no route, fenced at two oracle kinds; (c) EFI question
   named, route absent, false relativizing; (d) puzzle randomness-pulling
   located and failing; (e) OWSG/PRS/OWPuzz ⟹ BQP != PP (quantum-frame);
   (f) quantum equivalence web complete, one pool; (g) intra-quantum
   separations rule out routing through the web; (h) direction asymmetry
   one-way; (i) meta-complexity characterization NOT OPENED; (j) #P-hardness
   founding route NOT SEARCHED; (k) premise OWED.
5. **Statuses:** (a)-(h) MUST-REMAIN-TRUE as read from the opened sources;
   the unrelativizing lift rows (a)-(d) POSSIBLY TRUE (nothing excludes a
   non-relativizing theorem; the questions are the field's own); (i)-(j) NOT
   SEARCHED, never ABSENT; (k) MUST-REMAIN-TRUE (the standing premise).
6. **Which is a room?** (a)-(d) are this room's spent closure at this pass —
   NO-LIFT-ROUTE is banked, not re-openable without a new named route. The
   live room is the META-COMPLEXITY CHARACTERIZATION row (i): what
   meta-complexity statement is EFI equivalent to, and is it classical-side
   or quantum-side — the quantum frame's nearest contact with the corridor's
   own average-case frontier (Run 1441). Named below, not run.

## 7. The five-named-failures check

1. **Renaming a closure:** closure named (the quantum → classical lift
   route); atom hoped for (a route with complexity implications). Distinct
   from Room I (the exhibit), Room J (the seats), Run 1432 (the classical
   Minicrypt web) — A != B stated in §1. Not searched before at this
   granularity: Room I's D4 row is here expanded into four per-object rows
   with the direction bookkeeping and three new oracle worlds.
2. **Anchor read too narrowly:** complexity implications are read at the
   premise's classical grade (P != NP-grade / classical one-wayness) because
   that is what the DECIDES clause demands; quantum-frame implications
   (BQP != PP, meta-complexity) are recorded AS quantum-frame and never
   promoted to the classical grade.
3. **Inert vocabulary:** *lift* (the crossing implication — decided by Fig 13
   :36), *direction* (each opened theorem's proved direction — decides every
   verdict row), *relativizing vs non-relativizing* (decides which grade the
   falsity holds at and which grade a route must live at), *one pool*
   (decides the weight of the quantum equivalence web, Fig 2 :20-21).
   Deleting any of these would change a verdict row.
4. **Descriptive pricing:** the formalization is explicitly UNPRICED — no
   route exists to price; the pricing condition is named (a non-relativizing
   construction route as a molecule of operands and typed bonds, priced in
   bits and actions, never summed).
5. **Repetition as traction:** Kre21, CountCrypt, the OWSG no-implication
   and the PRS-at-oracles facts are re-cited from Run 1508 as prior case,
   never counted as reach; the NEW content is the route census, the
   direction bookkeeping, the KQST+ classical-oracle world, the located
   KT24 failure step, and the completed EFI ⟺ 1PRS web — banked as one
   where it overlaps a banked reading.

## 8. The next piece

Named, not run: **THE META-COMPLEXITY CHARACTERIZATION ROOM** — open
Cavalar, Goldin, Gray, Hall, "A Meta-Complexity Characterization of Quantum
Cryptography" (arXiv:2410.04984) and Batra's EFI ⟺ 1PRS (2610.18799): state
exactly which meta-complexity statement EFI is equivalent to, WHICH SIDE its
hardness premise lives on (quantum samplability vs a classical average-case
statement), and whether it contacts the corridor's own frontier (the
average-case gap, Run 1441) or is a quantum-frame restatement. Shadow test:
if the meta-complexity statement is classical-side, the quantum route's
premise and the corridor's premise share an evidence pool and the contact is
real; if quantum-side, the divergence is confirmed at the meta-complexity
level and the row closes as ONE-POOL. Secondary, NOT SEARCHED this pass:
Khurana-Tomer's #P-hardness founding route (arXiv:2409.15248) — #P is a
classical counting class, so its direction is classical → quantum, not a
lift; its interest is whether its hardness premise is classical average-case.
And Gulati-Khurana-Tomer's "How Not to Build Microcrypt" (2609.30253), which
may hold impossibility results bearing on the route census. The standing
premise R3 (the universal proof) and R1/R2 stay OWED, kept distinct from
this room's closure, never averaged.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
