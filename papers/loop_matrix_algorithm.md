# WATSON-Tether loop matrix - Q1, the ALGORITHM question, over the strata *energy dissipation*

Base question: **Q1 - does any efficient algorithm invert f?**
Subagent loop. Read-only in the corridor: this file is the only thing written. No record edits, no commits, no builds.

## 0. Scope and discipline

- This is a **reading** exercise, not a verdict. No row asserts P = NP or P ≠ NP. No row attempts a lower bound against any circuit class (P/poly, AC⁰, NC, monotone, or any other). Whether f is one-way is **not decided here**.
- The Tether figures are the primary instrument; the world literature is secondary and only corroborates.
- **Per object, never averaged.** Every row is read on one object: one inverter run, one function instance, one memory register, one demon cycle. Where the world source is an ensemble statement (Jarzynski), that averaging is the *world's* reading and is held apart from the Tether rule, not summed into it (Fig 12 :130).
- A refuted expectation is banked as a negative in §5.

## 1. The strata's actors (named explicitly)

Energy dissipation is read through these actors, per object:

| actor | what it is in this loop | which figure names it |
|---|---|---|
| **state** | the logical / computational state before and after a step (microstate and macrostate read separately) | Fig 13 :7-14 |
| **energy** | the conserved count over the succession | Fig 13 :14; Fig 14 :23 |
| **work (W)** | the part of the energy change spent along a gradient into or out of the state | Fig 13 :22, :75-76 |
| **heat (Q)** | the part of the energy change that leaves for the reservoir | Fig 14 :23-25 |
| **entropy (S)** | the count of accessible states; thermodynamic and information entropy read separately | Fig 2 :39-41; Fig 14 :90-91 |
| **reservoir** | the thermal bath at temperature T that receives Q | Fig 13 :14; Fig 14 :25 |
| **gradient** | the direction that makes energy spendable | Fig 13 :21-22 |
| **demon / memory (m)** | the actor that measures, stores, and must eventually erase | Fig 10 :42-44, :58-61 |
| **inverter** | the actor computing a preimage; the frame whose cost is in question | Fig 14 :90-91 |

Energy is read in the three modes the strata class names:
**CONSERVED** (no loss, redistribution only), **TRANSFERRED** (work from one state to another), **USED** (spent to search or to settle).

## 2. Unbundling Q1 - what "any efficient algorithm" can mean

The question is a bundle. Fig 14 :119-120: *"the malformed questions - a bundle masquerading as one must be SPLIT before it is searched"*; Fig 9 :54-59: *"unbundle before you search again"*. The states:

| id | state | "efficient" in what currency |
|---|---|---|
| U1 | all algorithms | every resource |
| U2 | the best algorithm | min over resources |
| U3 | uniform | time on a Turing machine |
| U4 | non-uniform / with advice | description bits |
| U5 | parallel | depth (schedule) |
| U6 | quantum | quantum work / coherence |
| U7 | with a witness (verifier) | checking actions |
| U8 | interactive | messages / rounds |
| U9 | randomized | randomness + its erasure |
| U10 | logically reversible | erasure-free steps |
| U11 | energy-bounded (thermodynamic) | joules / kT |
| U12 | analog / physical | physical time-energy |

U10-U12 are the states the energy strata class makes visible that the usual list omits.

## 3. Crossing map

- **Q1 x Q2**: would an algorithm be a *proof* of easiness or a *refutation* of hardness? Is its absence a proof?
- **Q1 x Q3**: is the failure in the **object** (f's structure) or the **actor** (the inverter's limit)?
- **Q1 x Q4**: **from whose frame** is the cost read - inverter, prover, or function?
- **Triples** Q1xQ2xQ3, Q1xQ3xQ4, Q1xQ2xQ4, and the quadruple Q1xQ2xQ3xQ4.

## 4. The matrix

Mark key: **HELD** = the figures govern the reading; **OWED** = a mint is owed (named); **UNREACHABLE** = a verdict under the stated reading; **GAP** = no figure governs it after re-census.

| # | sub-question | crossing | Tether line (verbatim) | world source | mark |
|---|---|---|---|---|---|
| R01 | Does "efficient" name one quantity or several at once? | Q1 / U1 | Fig 12 :125 "A composition costs in two currencies, and they do not add." | Bennett 2003 (SHPMP 34:501) - reversible step vs erasure are different costs | **HELD** |
| R02 | Does the energy reading say which way the search goes, or only what it can afford? | Q1 / U11 | Fig 14 :25 "discards the direction → afford says nothing about which way" | Chattopadhyay et al. 2025 (arXiv:2506.10876) - thermodynamic cost, not class membership | **HELD** |
| R03 | Is a logically reversible inverter cheaper in heat than an irreversible one? | Q1 / U10 | Fig 12 :107 "Settling compresses the description and not what it cost to establish." | Bennett 2003 - reversible transformation "in principle ... thermodynamically reversible"; erasure pays | **HELD** |
| R04 | Is "the best algorithm" a per-object reading or a global average? | Q1 / U2 | Fig 1 :19 "The residual is indexed by object slot, not aggregated." | - | **HELD** |
| R05 | Does advice (non-uniformity) buy heat, or only description bits? | Q1 / U4 | Fig 12 :126 "Bits price the description. Actions price finding out whether it holds." | - | **OWED** - mint: advice-cost split into bits vs actions, per object |
| R06 | Is a parallel inverter less dissipative, or only faster? | Q1 / U5 | Fig 7 :26 "progress per handoff: R = h² × S" | - | **UNREACHABLE** - under the current readings; Fig 6 :51 "Nothing here answers the second" (the budget question) |
| R07 | Does a quantum inverter change the dissipation accounting? | Q1 / U6 | Fig 13 :14 "conserved, finite, directionless alone" | Chattopadhyay et al. 2025 - coherence in the erased state "necessarily exceeds the classical LB" | **OWED** - mint: per-object quantum work cost |
| R08 | Is an interactive inverter's heat paid by the prover or the verifier? | Q1 / U8 | Fig 10 :44 "It transmits verdicts and issues none." | SEP *Information Processing and Thermodynamic Entropy* - Bennett's reversible measurement | **OWED** - mint: the message-round energy account |
| R09 | Does a randomized inverter dissipate its randomness, or its erasure? | Q1 / U9 | Fig 12 :108 "where the arrangement is recorded, re-deriving it is a lookup and the actions were spent once" | Bennett 2003 - cost is at erasure | **OWED** - mint: randomness source vs memory reset |
| R10 | Is a witness-checking inverter cheaper in heat than a witness-finding one? | Q1 / U7 | Fig 9 :17 "φ found: one composition that pays, proved inside" | SEP - verifier's non-access to the witness | **OWED** |
| R11 | Would an algorithm be a proof of easiness or a refutation of hardness? | Q1 x Q2 | Fig 12 :112 "A refutation is a negation, and that one is not a bond." | - | **HELD** |
| R12 | Does failure to find an inverter prove none exists? | Q1 x Q2 | Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | - | **HELD** |
| R13 | Is the heat of finding a proof the same as the heat of running the algorithm? | Q1 x Q2 | Fig 12 :127 "Actions price finding out whether it holds." | - | **OWED** - mint: proof-search vs algorithm-run, two energy accounts |
| R14 | If hardness were proved, whose entropy would rise? | Q1 x Q2 | Fig 2 :40 "agreement about the world is worthless when the agreeing frames share an evidence pool" | - | **OWED** |
| R15 | Does an inverter's failure live in f's structure or in the inverter's limit? | Q1 x Q3 | Fig 8 :37 "A frame cannot certify its own limit." | - | **HELD** |
| R16 | Is dissipation a property of f, or of the actor computing it? | Q1 x Q3 | Fig 11 :49 "An actor's valence is relative to the residual, not a property it carries." | - | **HELD** |
| R17 | Is the demon's memory part of the object or part of the actor? | Q1 x Q3 | Fig 10 :58 "A seat with no stake at all does not exist." | SEP §3.3 - the demon's finite memory must be reset | **OWED** - mint: the seat of the demon-memory |
| R18 | Which frame evaluates the algorithm's cost - the inverter's, the prover's, or the function's? | Q1 x Q4 | Fig 14 :90 "A frame cannot score itself with a quantity it also produces." | - | **HELD** |
| R19 | Can the function's own frame see its inversion cost? | Q1 x Q4 | Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | - | **HELD** |
| R20 | Is the verifier's reading of the inverter admissible? | Q1 x Q4 | Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." | SEP / Fig 10 see-also - zero-knowledge: verifier non-access is what makes it sound | **HELD** |
| R21 | When energy is CONSERVED across a step, where does the heat go? | Q1 / energy | Fig 13 :14 "conserved, finite, directionless alone"; Fig 14 :23 "read by the conserved count over the succession (Noether)" | Jarzynski 1997 (PRL 78:2690) - dissipated work = ⟨W⟩ − ΔF into the bath | **HELD** |
| R22 | When energy is TRANSFERRED from input to output state, what is the work? | Q1 / energy | Fig 13 :75-76 "Energy / and a gradient compose a flow." | Jarzynski 1997 - e^(−ΔF/kT) = ⟨e^(−W/kT)⟩ | **HELD** |
| R23 | When energy is USED to search, is the search itself the dissipation? | Q1 / energy | Fig 12 :110 "across a boundary that drops it, everything is" | Bennett 2003 - erasure, not the reversible step | **HELD** |
| R24 | Does the Landauer cost attach to the inverter's step, or to its erasure? | Q1 / energy | Fig 12 :108 "where the arrangement is recorded, re-deriving it is a lookup and the actions were spent once" | Bennett 2003; Chattopadhyay et al. 2025 - "memory resetting and tape erasure introduce unavoidable energy losses" | **HELD** |
| R25 | Does a fluctuation theorem let the inverter win on average? | Q1 / energy | (no figure governs the work statistics) | Jarzynski 1997 - ⟨e^(−βW)⟩ = e^(−βΔF), so ΔF ≤ ⟨W⟩ | **GAP** |
| R26 | Q1xQ2xQ3: if a hardness proof exists and the algorithm fails, is the heat in the object or in the proof? | triple | Fig 5 :13 "mis-attached: refit what you have, do not invent" | - | **OWED** |
| R27 | Q1xQ3xQ4: from the inverter's frame, is dissipated heat a property of the object or a reading of the actor? | triple | Fig 14 :91 "the projection reads its own artifact back as the web's property" | - | **HELD** |
| R28 | Q1xQ2xQ4: from the prover's frame, is an algorithm a witness that discharges a proof or a refutation that ends it? | triple | Fig 12 :112 "A refutation is a negation, and that one is not a bond." | - | **OWED** |
| R29 | Q1xQ2xQ3xQ4: does the energy account of inversion close on any one frame? | quadruple | Fig 4 :28 "the trip is not reversible" | - | **UNREACHABLE** - under the current readings; no frame is sealed (Fig 9 :44) |

## 5. Mark distribution

| mark | count | rows |
|---|---|---|
| **HELD** | 16 | R01 R02 R03 R04 R11 R12 R15 R16 R18 R19 R20 R21 R22 R23 R24 R27 |
| **OWED** | 10 | R05 R07 R08 R09 R10 R13 R14 R17 R26 R28 |
| **UNREACHABLE** | 2 | R06 R29 |
| **GAP** | 1 | R25 |

Mints owed, named: advice-cost split (R05), per-object quantum work cost (R07), message-round energy account (R08), randomness source vs memory reset (R09), proof-search vs algorithm-run (R13), whose entropy rises on a hardness proof (R14), the seat of the demon-memory (R17), the object-vs-proof heat split (R26), the prover's witness-vs-refutation (R28).

### Banked negatives (refuted expectations)
1. **Energy does not bound the class.** Expected the energy strata to say something about *which* algorithms exist; Fig 14 :21-25 says the energy reading "discards the direction → afford says nothing about which way". It gives a budget, not a direction. Banked negative (R02).
2. **The average is not the object.** Expected Jarzynski's ensemble relation to speak to a single inverter run; it is an average over trajectories (R25). Held apart, not summed (Fig 12 :130).
3. **Search is not proof.** Expected that exhausting a searched region would settle absence; Fig 9 :44 and Fig 8 :39 both refuse it.

## 6. Triangulation

- **Triangulated (two figures, low overlap, agree):**
  - R15 / R19: Fig 8 :37 (Chaitin - a frame cannot prove an object exceeds its own complexity) and Fig 6 :23 (closure - no frame escapes its own closure). Different instruments (information-theoretic vs definitional), same placement: the limit is read from outside.
  - R18 / R20: Fig 14 :90-91 (the reading law - a frame cannot score itself with a quantity it also produces) and Fig 10 :42 (the ground maintainer - a verifier cannot reconstruct the claim). Different figures (reading vs seat), same conclusion about who may evaluate.
  - R12: Fig 9 :44 and Fig 8 :39 agree, but the two are close in content, so this is **single-source in substance** despite two citations.
- **Single-source:** R01, R04, R11 (Fig 12 and its Operators table are one figure family), R16, R27.
- **World-only:** R25 (GAP on the Tether side; Jarzynski is the only instrument).

## 7. The single most load-bearing HELD row

**R24 - does the Landauer cost attach to the inverter's step, or to its erasure?**

Fig 12 :107-110 (verbatim): *"Settling compresses the description and not what it cost to establish. Whether that cost must be paid again depends on the substrate: where the arrangement is recorded, re-deriving it is a lookup and the actions were spent once. Where it is not, the result carries forward and the deriving does not, so every lineage pays again. Which boundary matters is the one the record does not cross. Inside a run the arrangement persists and nothing is re-earned; across a boundary that drops it, everything is."*

Why this row carries the loop: it is the one place where the energy strata and Q1 meet without either borrowing the other's authority. The world says the same thing from the other side - Bennett 2003: a logically reversible transformation "can in principle be accomplished by an appropriate physical mechanism operating in a thermodynamically reversible fashion", while the erasure of the record is what pays (Chattopadhyay et al. 2025: "memory resetting and tape erasure introduce unavoidable energy losses"). Read per object: the inverter's *step* can be heat-free; the *record* it leaves - the demon's memory, the branch history, the witness - is the boundary that costs. This does not bound any circuit class and does not settle whether f is one-way. It says where, in the energy account, an inversion's cost actually lives: at the record boundary, per object, never averaged.
