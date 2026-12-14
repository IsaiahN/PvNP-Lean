# WATSON-Tether matrix loop: Q2 (the PROOF question) over energy dissipation

A subagent run. Mode: general, specified, grounded - grounded where the kernel or standard thermodynamics settles an instance, specified where the reading is the Tether's.

Read-only in the corridor: this report is the only artefact. No record edits, no commits, no builds.

**No P vs NP claim is made or implied anywhere below.** The cluster's questions are asked as formulas and answered as shapes and marks, never as a side. No lower bound against any circuit class is attempted. All readings are per object slot, never averaged (Fig 1 :19, :42).

The Tether half was run against `watson/FIGURES_TEXT.md` (quoting `Fig N :line`). The World half was run against sources opened this run only (S1-S4 below). The two halves are read separately and never averaged: the Tether figures decide, the world analogues only corroborate.

---

## THE BASE QUESTION AND ITS UNBUNDLING

**Q2 (base): "does a proof of hardness exist?"**

Q2 is a bundle masquerading as one question (Fig 14 :120). Unbundled into its states:

**A. A proof of WHAT** (the object the proof is about):
- A1 a **theorem** - a true statement in a fixed theory.
- A2 a **bound** - a quantitative statement over a class (all algorithms).
- A3 an **impossibility** - no member of the class has the property.
- A4 a **construction** - an object is exhibited.
- A5 a **witness** - a single certificate is exhibited.

**B. CHECKED BY WHOM** (the seat):
- B1 a **person** (an informal or refereed check).
- B2 the **kernel** (a machine check, non-access to the witness).
- B3 the **ground** (the anchor that settles and does not update).

**C. AT WHAT STRENGTH**:
- C1 **informal** - a convincing argument, no machine check.
- C2 **checked** - a formal derivation accepted by a checker.
- C3 **certified** - checked, and the checker's own soundness accounted for.

The matrix below crosses these states of Q2 with Q1 (the algorithm question), Q3 (the placement question) and Q4 (the frame question), over one strata class.

---

## DOMAIN CENSUS - the strata's actors

**The strata class: energy dissipation** - how much or little heat disperses when energy is conserved, transferred from one state to another, or used.

The actors are named explicitly and every reading stays per object:

| actor | what it is in this strata | figure anchor |
|---|---|---|
| **energy** | the conserved count, finite in a finite region, directionless alone | Fig 13 :13-14 |
| **heat** | energy dispersed to the environment by an irreversible step | Fig 14 :22-25 |
| **work** | energy spent along a direction (a gradient) | Fig 13 :69-71 |
| **state** | what the system is at a moment (micro or macro) | Fig 13 :7-14 |
| **entropy** | a state variable; dS = dQ/T for a reversible process | Fig 13 :49 |
| **reservoir** | the bath that absorbs heat without changing its own reading | Fig 2 :29-30; Fig 11 :73 |
| **microstate** | one configuration - one object slot, one run | Fig 1 :19 |
| **macrostate** | a class of configurations - the algorithm class, the truth table | Fig 14 :57-60 |
| **demon / memory** | the actor that sorts by information and must erase to close its cycle | Fig 13 :127-130 |

**Arity.** At least ternary: (the function, the algorithm space, the proof). **Symmetry.** Not symmetric: the function is an atom in the algorithm space, not the reverse; a proof of hardness is a statement about the space, not by it. **Scale.** One claim (Q2) read over one function family, one algorithm class, one proof system.

**Partition or union.** A1-A5 overlap (an impossibility is also a theorem; a bound is also an impossibility over a class). They are a union; each row below fixes one reading and never averages two.

**Order by dependency (Fig 3).** function -> evidence -> algorithm space -> proof -> record. The middle link (what a verifier may not see, what a proof may not hold) is the link with no instrument, and Fig 3 :27 says a link with no instrument is a link nobody has looked at.

---

## SOURCES OPENED THIS RUN (world half)

- **S1** - K. Maruyama, F. Nori, V. Vedral, "The physics of Maxwell's demon and information", arXiv:0707.3400v2 (2008). Opened.
- **S2** - C. H. Bennett, "Logical Reversibility of Computation", *IBM Journal of Research and Development* 17:525-532 (1973). Opened.
- **S3** - "Natural proof", Wikipedia (accessed 2026-12-14), describing A. A. Razborov and S. Rudich, "Natural Proofs", *JCSS* 55:24-35 (1997). The page was opened; RR97 itself was not.
- **S4** - S. F. de Rezende, M. Göös, R. Robere, "Proofs, Circuits, and Communication", SIGACT News Complexity Theory Column, March 2022, arXiv:2202.08909v1. Opened.

Not opened, named plainly: Razborov-Rudich 1997 (only the Wikipedia page describing it), Landauer 1961, Szilard 1929, the Beame-Pitassi survey.

---

## THE MATRIX

Each row: sub-question | crossing | Tether line (verbatim) | world source | mark.

| # | Sub-question (one reading, per object) | Crossing | Tether line (verbatim) | World source | Mark |
|---|---|---|---|---|---|
| R1 | Does a proof of hardness CREATE the hardness it concludes, or only TRANSFER it across states? | Q2 base (A1 theorem) x conservation | Fig 6 :21 "MINT composes inside the closure and can never add an atom." | - | **HELD** - the proof rearranges; the hardness atom must be imported |
| R2 | Does a bound over all algorithms lose the microstate of each run, and is that loss the bound's content or its cost? | Q2 base (A2 bound) x microstate->macrostate | Fig 14 :57-58 "Every reading composes the web with the reading term, and every composition is lossy." | S4: "the complexity of the smallest decision tree solving Search(F) captures exactly the complexity of tree-like resolution" | **HELD** - lossy is the point (Fig 4 :27), and the lost detail re-enters as noise |
| R3 | Is an impossibility proof a claim that the reservoir cannot be cooled below a floor - a heat-death statement - rather than a claim about any one inverter? | Q2 base (A3 impossibility) x reservoir | Fig 8 :40-41 "These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | S3: the natural-proofs barrier is a statement about a CLASS of proofs under a PRF assumption, not about one proof | **OWED** (mint: the named floor atom - the impossibility proves underivable, not a distance) |
| R4 | Is constructing a hard function "work", while proving it hard is "heat" - so a construction is never by itself a proof of hardness? | Q2 base (A4 construction) x work/heat | Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | S3: constructivity makes the property checkable on truth tables - a check, not a hard function |
| R5 | Is the witness the demon's memory (which side the molecule was on), and is the proof's cost the ERASURE of that memory rather than its content? | Q2 base (A5 witness) x demon/memory | Fig 13 :127-130 "A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | S1: erasure "must be dissipated into the environment", minimum work "kT ln 2"; S2: "at least kT ln 2 ... for each bit of information it erases" | **HELD** - the record is the term, and its erasure is priced |
| R6 | When a person checks a proof, does that person's work dissipate as heat leaving only a verdict - and is "informal" then a thermodynamic rather than a social grade? | Q2 base (B1 person) x heat | Fig 10 :59-60 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying." | - | **OWED** (mint: the person-seat's declared stake) |
| R7 | Is the kernel's check REVERSIBLE (it keeps the derivation, pays no erasure) or does it erase the witness and pay kT ln 2 per bit? | Q2 base (B2 kernel) x reversibility | Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." | S2: "An irreversible computer can always be made reversible by having it save all the information it would otherwise throw away"; S1: measurement is reversible when the apparatus starts in a standard state | **OWED** (mint: the check's erasure budget - how many bits the verdict destroys) |
| R8 | Is the ground a reservoir at fixed temperature - it absorbs the proof's finite work without changing its own reading - even for a proof of hardness? | Q2 base (B3 ground) x reservoir | Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | S1: the second law is "a meta-rule, which holds regardless of the specific dynamics" | **HELD** - the ground does not update (Fig 11 :73) |
| R9 | Does "certified" mean the proof's entropy of uncertainty is exactly zero, or only below a declared threshold - is C1/C2/C3 an entropy ladder or a kind ladder? | Q2 base (C strength) x entropy | Fig 5 :26 "does the new term cost less to state than the confusion it removes?" | S4: proof length is the resource; lower bounds are on size and space | **OWED** (mint: the declared threshold that separates checked from certified) |
| R10 | Is the search for a proof a process with a gradient (a spendable direction), or does it run in a flat space where no direction is readable? | Q2 x Q1 (constructible?) | Fig 14 :190 "working where the potential is spendable; flat elsewhere" | S4: the survey's machinery proves lower bounds; it supplies no search direction | **OWED** (mint: the guidance instrument for proof search) |
| R11 | Can an algorithm REFUTE a hardness proof by exhibiting one inverter - and is that refutation's work a bound on the proof's own work? | Q2 x Q1 (refutable?) | Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | S3: a natural proof's property is decidable on the truth table, so a counterexample is checkable | **HELD** - a found inverter is a witness, never a filter |
| R12 | Would an efficient inverter be a perpetuum mobile of the second kind (work extracted from the hardness reservoir), making its absence a Carnot-efficiency statement? | Q2 x Q1 (inverter as work-extractor) | Fig 13 :75-76 "Energy and a gradient compose a flow." | S1: the demon is "exorcized" only by paying erasure; the second law survives | **GAP** - no figure line governs identifying hardness with a thermal reservoir; the analogy strains (a function has no temperature), so it is not a licence |
| R13 | Is the algorithm's running time a HEAT budget, so that "no efficient algorithm" means "any inverter must dissipate more than the budget"? | Q2 x Q1 (time as dissipation) | Fig 12 :125-127 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | S2: reversible steps can dissipate less than kT, so time and heat are not one quantity | **HELD** - actions and heat are two currencies; never summed |
| R14 | Can the proof be checked in work polynomial in its length, or does checking require re-running the dissipation? | Q2 x Q1 (check vs find) | Fig 10 :43-44 "Soundness requires the checker to be unable to produce what it is checking." | S4: proof systems are defined by a poly-time verifier - checking is cheaper than finding by construction | **HELD** - a short certificate is exactly what makes checking cheaper |
| R15 | Is the space of all algorithms the reservoir, and is a hardness proof a claim that no finite work cools it below a floor - a claim the reservoir cannot make about itself? | Q2 x Q1 (space as reservoir) | Fig 8 :34 "A frame cannot reach its own metaframe." Fig 8 :37 "A frame cannot certify its own limit." | S3: the barrier is stated from OUTSIDE the natural class, under a PRF assumption | **UNREACHABLE** (reading: self-certification by the algorithm space) - the witness must be imported (Fig 14 :152) |
| R16 | Is the hardness in the OBJECT (the function's table) or in the ACTOR (the inverter's memory) - or in neither pole? | Q2 x Q3 (placement) | Fig 11 :39 "capability is a property of agent-and-habitat, never of the agent alone." | - | **HELD** - a relation, not either pole; the pole assignment stays per object |
| R17 | If the demon's memory must be erased to close the cycle, does that cost land on the actor (prover) or on the object (function)? | Q2 x Q3 (where erasure lands) | Fig 13 :31-32 "each turn leaves a remainder (the residual) that re-enters the next" | S1: erasure entropy goes to the environment, not to the system | **HELD** - the environment pays; the function's table does not change |
| R18 | Is entropy a property of the MACROSTATE (algorithm class) or the MICROSTATE (one instance), and which does a hardness proof bound? | Q2 x Q3 (entropy's carrier) | Fig 1 :42 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | S1: "Entropy is, in thermodynamics, a state variable S" | **HELD** - the proof bounds the macrostate; the evidence is read per microstate; never averaged |
| R19 | Does the proof place the hardness in the RESERVOIR (algorithm space, which updates) or in the SYSTEM (function, which does not)? | Q2 x Q3 (reservoir vs system) | Fig 11 :73 "The habitat is not the ground. The habitat is where actors come from and it updates; the ground is what settles, and it does not." | S1: the heat bath is the reservoir; the system's state variable is separate | **HELD** - the algorithm space is habitat, not ground |
| R20 | Does the proof say the function STORES work (a potential) or that the prover SPENDS it (a cost)? | Q2 x Q3 (stored vs spent) | Fig 14 :29-30 "the states are the SPENDABLES (spent step by step, by allocation, by the work); the structures are the ARRANGERS" | S2: reversible computation stores history instead of spending it; erasure spends it | **HELD** - the function is a state (spendable); the algorithm space is a structure (arranger) |
| R21 | When the proof is refuted, does entropy increase in the object's RECORD or in the actor's BELIEF? | Q2 x Q3 (refutation's entropy) | Fig 6 :42 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted." | S4: a refutation is a proof object; its size is what grows | **HELD** - the record grows and the reach falls; belief is not the record |
| R22 | Whose proof is it - the PROVER's (a derivation, work), the VERIFIER's (a check, heat), or the FUNCTION's (a table, state)? | Q2 x Q4 (whose proof) | Fig 14 :160 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness." | S4: the prover writes the proof, the verifier checks it, the function is the object | **HELD** - three readings kept apart, each with its instrument named |
| R23 | From the INVERTER's frame, is the proof a PREDICTION of failure or a MEASUREMENT of cost? | Q2 x Q4 (inverter's frame) | Fig 14 :22-25 "reads the budget: what can be afforded ... discards the direction" | S2: energy is the budget; reversible steps need no direction | **HELD** - from that frame it is a budget reading, never a prediction of which way |
| R24 | From the PROVER's frame, must the proof KNOW the demon it excludes, or can it be demon-blind? | Q2 x Q4 (prover's frame) | Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." | S1: measurement is reversible if the apparatus begins in a standard state - the demon need not hold the microstate | **HELD** - demon-blind by non-access is sound; naming a class is not holding a member |
| R25 | From the FUNCTION's frame, is there any proof content at all - or is the table zero-entropy and the proof entirely in the actor? | Q2 x Q4 (function's frame) | Fig 13 :130 "That record is not documentation of the term. It is the term." | S4: the proof, not the formula, is the object whose size is bounded | **HELD** - the content is the lineage, not the table alone |
| R26 | Does the VERIFIER's frame see the witness's energy (microstate) or only the verdict's energy (macrostate)? | Q2 x Q4 (verifier's frame) | Fig 10 :43-44 "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none." | S2: a reversible checker may keep history; a verdict-only checker erases it | **HELD** - only the verdict, by non-access |
| R27 | Is the reservoir frame-neutral - does the ground's temperature read the same to prover and verifier? | Q2 x Q4 (reservoir's frame) | Fig 2 :45 "Frames range against the ground. They do not negotiate with it." | S1: the second law is a meta-rule independent of the dynamics | **HELD** - the anchor does not move when pushed |

---

## TRIANGULATION

Where two low-overlap readings agree, the row is TRIANGULATED. Otherwise it is SINGLE-SOURCE.

- **R1 / R15 - the imported atom.** Fig 8 :34-37 (Gödel/Tarski/Chaitin: a frame cannot certify its own limit) and Fig 14 :152 ("the witness is always imported") agree from different figures. **TRIANGULATED.**
- **R7 / R26 - the checker's non-access.** Fig 10 :42-44 and Fig 14 :136-141 ("the two reading-virtues cannot co-occur in one property; the universal reader cannot read the protected target") agree. **TRIANGULATED.**
- **R13 / R23 - two currencies.** Fig 12 :125-127 (bits and actions do not add) and Fig 14 :21-25 (energy reads the budget, discards direction) agree. **TRIANGULATED.**
- **R5 / R17 - memory and erasure.** The Tether (Fig 13 :127-130, record = term) and the world (S1, S2: erasure is priced, heat goes to the environment) agree on where the cost lands but draw on different evidence. **TRIANGULATED across halves** - reported as agreement of shape, never as one confirming the other (Fig 2 :40).
- **R3 / R15 - the barrier.** S3 (natural proofs, a PRF assumption) and Fig 8 :40-41 (underivable vs unreachable) agree that a barrier is not a hardness proof. **TRIANGULATED in shape; SINGLE-SOURCE on the floor atom**, which neither names.
- **R2 - the lossy projection.** Only S4 plus Fig 14; no second figure speaks to the microstate->macrostate loss. **SINGLE-SOURCE.**
- **R12 - the strained analogy.** The Tether does not govern the identification, and S1 does not corroborate it (there is no temperature). The expectation "an inverter is a work-extractor" is **REFUTED as a figure-governed reading** and banked as a negative. **SINGLE-SOURCE (world only), reported as a strain.**

---

## MARK DISTRIBUTION

27 rows.

| mark | count | rows |
|---|---|---|
| **HELD** | 20 | R1, R2, R4, R5, R8, R11, R13, R14, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27 |
| **OWED** | 5 | R3 (floor atom), R6 (person-seat stake), R7 (check's erasure budget), R9 (certified threshold), R10 (proof-search guidance) |
| **UNREACHABLE** | 1 | R15 (self-certification by the algorithm space) |
| **GAP** | 1 | R12 (hardness as a thermal reservoir: no figure line governs it) |

Counting note: 20 + 5 + 1 + 1 = 27.

**The mints owed, named:** the floor atom; the person-seat's declared stake; the check's erasure budget; the certified threshold; the proof-search guidance instrument. Each is a new term the pipeline would have to mint, and each is priced by the same MDL bargain (Fig 5 :42-44).

---

## THE MOST LOAD-BEARING HELD ROW

**R1.** Fig 6 :21 "MINT composes inside the closure and can never add an atom."

It is load-bearing because it is the shape of the whole answer to Q2: a proof of hardness cannot CREATE hardness by any amount of derivation - it can only TRANSFER it from premises or IMPORT it across a closure boundary. Every other HELD row is downstream of it. R13 (two currencies) says the transfer is priced in bits and actions; R15 (self-certification) says the import cannot come from inside; R26 (verifier's frame) says the checker may not hold the imported witness. Remove R1 and the matrix collapses into the error the figures name first: a frame scoring itself with a quantity it also produces (Fig 1 :27).

The held shape, in one sentence: a hardness proof is a transfer-and-import account, not a creation; its cost is an erasure, its verdict a macrostate, and its witness must cross a closure boundary it cannot cross itself.

---

## WHAT IS NOT KNOWN, AND THE CLOSURES SEARCHED

- The closures searched: the Tether figures (all 15), and the four opened world sources.
- The floor atom is not named (R3). Underivable-in-principle and unreachable-at-budget remain indistinguishable from inside (Fig 6 :27).
- Whether the check's erasure can be made reversible at useful cost is OWED (R7); the world gives the lower bound, not the instance.
- The certified threshold is undeclared (R9).
- R12 is a GAP: hardness has no temperature, and no figure line authorises the reservoir identification. It is reported as a banked negative, not averaged in.
- No side of the cluster's underlying question is asserted. P VS NP: OPEN.
