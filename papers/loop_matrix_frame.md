# WATSON-Tether matrix loop: Q4, THE FRAME QUESTION

**Base question:** from whose frame - the inverter's, the prover's, the function's?
**Cluster crossed against:** Q1 the ALGORITHM question; Q2 the PROOF question; Q3 the PLACEMENT question.
**Strata class:** energy dissipation - how much or little heat disperses when energy is conserved, transferred, or used.
**Mode:** subagent, read-only in the corridor. This file is the only artefact: no record edits, no commits, no builds.

**No P vs NP claim is made or implied anywhere below. No lower bound against any circuit class is attempted.** The cluster's questions are read as structural questions about frames and readings. The kernel is the ground; this loop returns a shape and a status, never a side. Every reading is per object (Fig 1 :19), never averaged.

The Tether half was run against `watson/FIGURES_TEXT.md` (cited as `Fig N :line`); the World half against sources opened this run only. The two halves are read separately and never averaged.

---

## 0. The strata's actors, named explicitly

Per object, every reading below is indexed by one of these actors:

| actor | what it is | where it reads |
|---|---|---|
| **heat** (Q) | the transfer that changes entropy | reservoir boundary, macrostate |
| **work** (W) | the transfer that keeps entropy intact | external drive, demon's trapdoor |
| **state** | the microstate ρ (complete) and the macrostate M (partial) | the object |
| **entropy** (S) | S_mic (fine), S_mac (coarse), S_obs (partition-indexed) | each reading separately |
| **reservoir** (B) | the bath at inverse temperature β | boundary frame |
| **microstate** | one point of phase space; reversible under Hamiltonian flow | object frame |
| **macrostate** | a cell of phase space; dissipative under coarse-graining | observer frame |
| **demon / memory** (D) | an actor that records; its record is physical and must be reset | actor frame |

The nine frames the base question names are: the **inverter's**, the **prover's**, the **function's**, the **observer's**, the **demon's**, the **microstate's**, the **macro-observer's**, the **verifier's**, the **kernel's**; the **reservoir's** is added because the strata cannot be read without it.

---

## 1. Unbundling Q4

Q4 is not one question. It asks which frame a reading belongs to, and it hides two different things: a **list** (which frames exist) and a **relation** (how they bear on each other). Both must be settled before any crossing with Q1-Q3 is well-formed.

### 1.1 The frames

- **F_inv** the inverter: the actor that searches for a preimage. Its currency is actions.
- **F_prv** the prover: the actor that would establish a hardness claim. Its currency is description bits.
- **F_fun** the function: the object f itself. It is not a bounded system with a library; it is an atom of the library.
- **F_obs** the observer: any physical system that interacts and records (not a mind).
- **F_dem** the demon: an observer with a memory and a trapdoor.
- **F_mic** the microstate: the fine reading, reversible.
- **F_mac** the macro-observer: the coarse reading, where dissipation appears.
- **F_res** the reservoir: the bath, an idealised instrument.
- **F_ver** the verifier: a seat that checks and cannot reconstruct.
- **F_ker** the kernel: the ground, which does not update.

### 1.2 The relations between frames

- **R1 same evidence pool** - agreement carries nothing (Fig 2 :40).
- **R2 independent** - agreement is corroboration (Fig 2 :31-32).
- **R3 nested** - one frame's reading is a function of the other's.
- **R4 lossy transform** - the membrane up/down, not reversible (Fig 4 :27-28).
- **R5 relational** - a value exists only relative to another frame.
- **R6 non-access** - verifier to prover, by soundness (Fig 10 :42-44).
- **R7 anchor-frame** - correction without negotiation (Fig 2 :45-46).

The load-bearing observation for this strata: the frame question has a **physical signature**. The work/heat split is frame-dependent (Alipour et al. 2016), the entropy depends on the coarse-graining (Šafránek et al. 2021), and the erasure cost is booked at the memory-reservoir boundary (Lutz & Ciliberto 2015). So Q4 is not merely interpretive: it decides where a physical quantity is counted.

### 1.3 What the base question returns in effect terms

No single frame is privileged by being "the object's". The record keeps both readings, with the instrument named (Fig 14 :161), and each frame is corrected against the ground separately (Fig 2 :46). The object's own frame (microstate) is the one in which nothing dissipates; the dissipation is a fact about the readings that coarse-grain it.

---

## 2. The matrix

Each row is one sub-question, its crossing, a verbatim Tether line, a world source opened this run (or `-`), and the mark. Quotes are fragments of single lines unless a span is given.

| # | sub-question | crossing | Tether line (verbatim) | world source | mark |
|---|---|---|---|---|---|
| I1 | Are the nine named frames genuinely distinct, or one frame under several names? | Q4×Q4 inventory | Fig 8 :49 "Two frames that overlap almost completely are one frame wearing two names." | Rovelli, SEP *Relational Quantum Mechanics* (2025): "any physical system can play the role that the Copenhagen's observer assumes" | **OWED** - mint: a frame-independence ledger for the nine. The criterion holds; the ledger is not built. |
| I2 | Is the macrostate frame a coarse-graining of the microstate frame, or an independent reading? | Q4×Q4 nesting | Fig 4 :27 "The transform between scales loses information, and that is the point." | Šafránek, Aguirre, Schindler, Deutsch, *Found. Phys.* 51, 101 (2021): "observational entropy ... encompasses classical and quantum equilibrium and non-equilibrium coarse-grained entropy" | **OWED** - mint: a partition-indexed entropy term. Nested is not independent; whether the reading survives independence is what is owed. |
| I3 | Does the demon's memory belong to the actor's frame or to the object being read? | Q4×Q4 boundary | Fig 10 :86 "Outside the slice being graded. Whoever is measured by a reading cannot own it." | Lutz & Ciliberto, *Physics Today* 68(9), 30 (2015): "the demon has to memorize the information he acquires about the gas molecules" | **HELD** - the information is relational (about the gas); the record is physical (an object). Two roles, not one frame. |
| I4 | Is the reservoir an anchor or a frame? | Q4×Q4 anchor | Fig 2 :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | Alipour et al., *Sci. Rep.* 6, 35568 (2016): "in a general nonequilibrium system 'temperature' is not a well-defined quantity" | **HELD** - the reservoir is an idealised instrument (a frame with a model); the anchor is the total conserved energy. |
| I5 | Can the observer's frame certify the entropy it also defines? | Q4×Q4 self-certification | Fig 1 :27 "A frame cannot score itself with a quantity it also produces." | - | **UNREACHABLE** - under any frame-internal reading; the witness is imported (Fig 14 :152). |
| I6 | Do the inverter's frame and the function's frame share an evidence pool? | Q4×Q4 type check | Fig 8 :47 "Independence is one quantity read twice." | - | **GAP** - the frame vocabulary ("a bounded system with a library", Symbols table) does not type-check on a function: f is an object of the library, not a frame that holds one. |
| I7 | Is the verifier's frame independent of the prover's by construction? | Q4×Q4 non-access | Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." | - | **HELD** - independence is required, not observed; a verifier sharing the prover's evidence pool is the prover. |
| I8 | Is the frame fixed before the event or selected after it (delayed choice)? | Q4×Q4 selection | Fig 14 :108-109 "not the object changed, but the setup selected a reading, and the paradox was the superposition." | Gaasbeek, arXiv:1007.3977 (2010): "delayed choice experiments ... the counterintuitive laws of quantum mechanics are manifested in a very striking way" | **HELD** - the later choice selects the reading; it does not retro-act on the object. The frame changes, the web does not. |
| II1 | Which frame's coarse-graining defines the entropy - the object's or the actor's? | Q4×Q3 | Fig 14 :7-8 "Each reading is complete for one question and blind to what the other readings hold" | Lutz & Ciliberto (2015): "entropy essentially quantifies the degree of ignorance about the state of the system" | **HELD** - both, separately. Entropy is indexed by the reading's partition; the two are never averaged. |
| II2 | Is dissipation a property of the state or of the reading? | Q4×Q3 | Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect" | Alipour et al. (2016): work "depends on the scalars α_S,B, which is reminiscent to the non-gauge-invariance feature of work" | **OWED** - mint: a gauge-fixing convention for the work/heat split. The total is invariant; the split is a reading. |
| II3 | Does the demon's information live in the demon or in the gas? | Q4×Q3 | Fig 12 :109 "Which boundary matters is the one the record does not cross." | Lutz & Ciliberto (2015): "erasing a bit of information involves mapping two states ... onto one ... That process does not conserve the volume in phase space and is therefore dissipative." | **HELD** - the information is in the relation; the dissipation is at the boundary where the record is dropped (erasure). Neither actor alone. |
| II4 | Is the gas's low entropy an object property or a relation between gas and demon? | Q4×Q3 | Fig 11 :49 "An actor's valence is relative to the residual, not a property it carries." | Rovelli, SEP (2025): "different observers can give different accounts of the same set of events" | **HELD** - relational. The joint state is the object; the low entropy is relative to the demon's record. |
| II5 | Where is entropy minted - at measurement, at partition insertion, or at erasure? | Q4×Q3 | Fig 4 :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold" | Lutz & Ciliberto (2015): "Bennett showed, however, that there is no fundamental energetic limitation on the measurement process." | **OWED** - mint: a frame-to-frame entropy-transfer bond. The account moved from measurement to erasure; no figure holds the transfer. |
| II6 | Does the macrostate entropy count the demon's memory; if not, is the gap reported? | Q4×Q3 bookkeeping | Fig 4 :28 "the trip is not reversible, and something carried up and brought back down will not match what was sent." | Lutz & Ciliberto (2015): "Their formula for the maximum extractable work ... includes an extra term representing the so-called mutual information I." | **HELD** - the omission is the round-trip gap; it is measured and reported, not eliminated. |
| II7 | Is "hardness in the object or actor" answered per object slot or globally? | Q4×Q3 | Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average." | - | **HELD** - per slot. No global answer is legal. |
| III1 | Can a hardness proof be read from the prover's and verifier's frames at once? | Q4×Q2 | Fig 2 :40 "agreement about the world is worthless when the agreeing frames share an evidence pool" | - | **HELD** - only if independent. Two frames reading the same proof are one frame. |
| III2 | Whose evidence pool does a thermodynamic bound draw on - the demon's, the reservoir's, the microstate's? | Q4×Q2 | Fig 2 :46 "Each frame is corrected by it separately, and what makes the correction sound is that neither frame can move it." | Lutz & Ciliberto (2015): "any change in the combined entropies of the system and the reservoir must be positive: ΔS_TOT = ΔS_SYS + ΔS_RES ≥ 0" | **OWED** - mint: an evidence-pool provenance term. The bound is joint; which frame's pool it is evidence for is not recorded. |
| III3 | Is the prover's frame nested in the verifier's, or independent of it? | Q4×Q2 | Fig 10 :43-44 "Soundness requires the checker to be unable to produce what it is checking." | - | **HELD** - independent by soundness; nested would be unsound. |
| III4 | Does a proof of irreversibility need a frame the process cannot reach? | Q4×Q2 metaframe | Fig 8 :34 "A frame cannot reach its own metaframe." | - | **UNREACHABLE** - under a process-internal reading. The microstate dynamics is reversible; the arrow is a metaframe fact. |
| III5 | Can the function's frame certify its own one-wayness? | Q4×Q2 limit | Fig 8 :37 "A frame cannot certify its own limit." | - | **UNREACHABLE** - under a function-only reading. Structural statement only; no hardness claim. |
| III6 | Is a proof of dissipation about the object or about the observer's memory? | Q4×Q2 provenance | Fig 10 :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | Alipour et al. (2016): "In general, there is no model-independent condition that fixes this value" (the α parameter) | **HELD** - the proof is about the joint object (system + memory + reservoir). A proof about memory alone is not a proof of the object's irreversibility. |
| IV1 | Whose cost is the algorithm's time - the inverter's steps, the demon's memory operations, or the reservoir's entropy export? | Q4×Q1 | Fig 14 :91 "The time-instrument reads the web through the sequence it itself produces, and scores the web by the sequence's cost" | Alipour et al. (2016): "heat is the energy flux that may change the entropy whereas work is the part of the energy change that keeps entropy intact" | **HELD** - three costs in two currencies; no scalar. The inverter's is actions, the reservoir's is bits. |
| IV2 | Is the inverter's search cost measured in actions or in bits? | Q4×Q1 currency | Fig 12 :126 "Bits price the description. Actions price finding out whether it holds." | Lutz & Ciliberto (2015): "k_BT ln(2) is the maximum amount of energy that can be obtained from one bit of information" | **HELD** - both readings, separately; the search is actions, the witness is bits. |
| IV3 | If the demon measures for free, where is the payment booked? | Q4×Q1 | Fig 12 :107 "Settling compresses the description and not what it cost to establish." | Lutz & Ciliberto (2015): "Bennett showed, however, that there is no fundamental energetic limitation on the measurement process." | **HELD** - at the erasure boundary, in the reservoir's frame. Measurement can be free; reset is not. |
| IV4 | Is f's evaluation cost a property of f or of the inverter's accounting? | Q4×Q1 attribution | Fig 14 :92 "the projection reads its own artifact back as the web's property." | - | **OWED** - mint: a cost-attribution term separating the object's code from the inverter's ledger. |
| IV5 | Who gets credit for extracted work - the demon or the reservoir? | Q4×Q1 | Fig 11 :50 "The same actor is a benefactor to one residual and a malfactor to another, so mutualism and parasitism are relations rather than kinds." | Alipour et al. (2016): the work absorbed or released by *S* and *B* "depends on the scalars α_S,B" | **HELD** - credit is relational. The total exchange is invariant; the split is not. |
| IV6 | Does the inverter's frame see reversible dynamics where the macrostate frame sees dissipation? | Q4×Q1 | Fig 14 :61 "The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes." | Lutz & Ciliberto (2015): the microstate "contains complete information"; the macrostate "contains only partial information" | **HELD** - one web, two readings; the difference is the instrument, not the object. |

---

## 3. Mark distribution

| mark | rows | count |
|---|---|---|
| **HELD** | I3, I4, I7, I8, II1, II3, II4, II6, II7, III1, III3, III6, IV1, IV2, IV3, IV5, IV6 | **17 / 27** |
| **OWED** | I1, I2, II2, II5, III2, IV4 | **6 / 27** |
| **UNREACHABLE** | I5, III4, III5 | **3 / 27** |
| **GAP** | I6 | **1 / 27** |

The OWED mints, collected: a frame-independence ledger (I1); a partition-indexed entropy term (I2); a gauge-fixing convention for the work/heat split (II2); a frame-to-frame entropy-transfer bond (II5); an evidence-pool provenance term (III2); a cost-attribution term (IV4).

The three UNREACHABLE rows are all self-certification failures, and each names its reading: frame-internal (I5), process-internal (III4), function-only (III5). They are the same wall at three scales, which is a triangulation of Fig 8 :37 and Fig 14 :152 rather than three independent refusals.

---

## 4. Triangulated versus single-source

**Triangulated** (a Tether line and an opened world source, low overlap, agreeing): I1, I2, I3, I4, I8, II1, II2, II3, II4, II5, II6, III2, III6, IV1, IV2, IV3, IV5, IV6 - 18 rows.

**Single-source** (Tether only): I5, I6, I7, II7, III1, III3, III4, III5, IV4 - 9 rows.

No world source was cited that was not opened this run. The five opened sources are Lutz & Ciliberto (2015), Rovelli's SEP entry (2025), Alipour et al. (2016), Šafránek et al. (2021), and Gaasbeek (2010). Five web searches were used, total.

---

## 5. The most load-bearing HELD row

**II3 - Does the demon's information live in the demon or in the gas?**

Tether: Fig 12 :109 "Which boundary matters is the one the record does not cross." World: Lutz & Ciliberto, *Physics Today* 68(9), 30 (2015): "erasing a bit of information involves mapping two states ... onto one ... That process does not conserve the volume in phase space and is therefore dissipative."

This is the row where Q4 stops being interpretive and becomes the strata's actual accounting. The demon's *information* is not a substance in either the demon or the gas: it is the correlation between the memory record and the gas's state, and a correlation is a relation (Fig 11 :49). What is physical is the record, and what is dissipative is the record's **reset**, which happens at the boundary between memory and reservoir. So the answer to "whose frame?" is not one actor: the information belongs to the pair, the entropy cost belongs to the boundary, and the reading belongs to whichever frame names the boundary. Lutz and Ciliberto's account agrees without sharing the Tether's vocabulary - they say the erasure is dissipative because phase-space volume is not conserved, the Tether says the boundary that matters is the one the record does not cross. Two low-overlap descriptions of one fact: a record dropped is a record paid for.

The consequence for the cluster: Q3's "is the hardness in the object or the actor?" is mis-posed at the level of a single location. In this strata the quantity is neither in the microstate nor in the demon; it is in the **relation plus the boundary**, and only a per-slot reading keeps it. That is Fig 1 :19 applied to dissipation, and it is why the row is load-bearing rather than merely held.

---

## 6. Banked negatives

1. **The demon's frame and the macro-observer's frame are not independent witnesses.** They share the joint state as an evidence pool, so their agreement is not corroboration (Fig 2 :40). Expecting a second opinion from them is refuted.
2. **The reservoir is not an anchor.** It is an instrument with a model, and its temperature is not well-defined out of equilibrium (Alipour et al. 2016). The anchor is the conserved total energy.
3. **A later frame does not retro-act on the object.** The delayed choice selects the reading, not the web (Fig 14 :108-109; Gaasbeek 2010). The expectation that a post-event frame could change what happened is refuted.
4. **Measurement is not where the demon's bill is paid.** Bennett showed no fundamental energetic limit on measurement (Lutz & Ciliberto 2015); the bill is at erasure. The expectation that the measurement must save the second law is refuted.

## 7. Open edges

- **I6 (GAP):** no type for a function-as-frame. The frame vocabulary needs an entry for "object read as a frame", or the crossing should be split.
- **II5 / I2 (OWED):** no entropy-transfer bond and no partition-indexed entropy term. These two are the same missing piece seen from the actor's side and the object's side.
- **III2 (OWED):** the joint bound has no recorded provenance of whose evidence pool it draws on.
- **II2 / IV4 (OWED):** the work/heat split and the cost attribution are conventions without a declared gauge.
- **III4 / III5 (UNREACHABLE):** the arrow and the limit are metaframe facts; no process-internal or function-only reading reaches them. This is a shape, not a verdict.

## 8. What this loop does not reach

- It does not decide whether a proof of hardness exists (Q2 as a whole), and it makes no claim about any algorithm's power (Q1 as a whole). It reads only the frame structure of such a proof or algorithm.
- It does not attempt a lower bound, and it does not compare circuit classes.
- It does not average readings across objects, and it does not treat the Tether and World halves as one evidence pool: where they agree, they agree; where only one speaks, the row is single-source.
