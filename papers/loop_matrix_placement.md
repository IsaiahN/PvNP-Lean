# WATSON–Tether matrix loop · base question Q3 (PLACEMENT)

**Base question.** Q3: *is the hardness in the object or in the actor?*
**Strata class.** Energy dissipation: how much or little heat disperses when energy is **conserved**, **transferred** from one state to another, or **used**.
**Actors named per object.** heat · work · state · entropy · reservoir · microstate · macrostate · demon/memory.

**Method.** Tether is primary (quoted verbatim as `Fig N :line` from `watson/FIGURES_TEXT.md`). World is secondary (five searches total; three sources opened in full, one abstract read). Each row is marked **HELD / OWED (mint named) / UNREACHABLE (reading named) / GAP**. Readings are per object, never averaged.

**Tether stance this loop tests (the placement hypothesis).**
The Tether does not place dissipation in one ledger. It holds two currencies apart (`Fig 12 :125–130`), reads per object slot rather than in aggregate (`Fig 1 :19, :42`), keeps the conserved ground non-decaying while the channel decays (`Fig 10 :24`), and treats an actor's valence as relative to the residual (`Fig 11 :49`). The hypothesis under test: *the loss is in the reading, the price is in the object, and the two are never summed.*

---

## Matrix

| # | sub-question | crossing | Tether line (verbatim) | world source (read) | mark |
|---|---|---|---|---|---|
| 1 | Is dissipated heat a property of the microstate trajectory or of the macrostate partition? | Q3 · (microstate/macrostate) | `Fig 1 :19` "The residual is indexed by object slot, not aggregated." + `Fig 10 :24` "the ground does not decay, the channel does" | Teza & Stella 2020, arXiv:2003.08674 | **HELD** — split reading: the trajectory is the object reading; the macrostate entropy production is a channel reading (generically lower, exactly recoverable only for exact decimation). |
| 2 | Is the entropy produced by the gas, the reservoir, or the demon's memory? | Q3 · (system/reservoir/demon) | `Fig 1 :19` "The residual is indexed by object slot, not aggregated." | Dillenschneider & Lutz 2009, arXiv:0811.4351; Bennett 1982 (as cited there) | **HELD** — the average cost is carried by memory erasure and absorbed by the reservoir; per trajectory the gas can end ahead. Not one place. |
| 3 | When energy is conserved, is "dissipation" a loss at all, or only a transfer between ledgers? | Q3 · (state/transfer) | `Fig 12 :125` "A composition costs in two currencies, and they do not add." | Jarzynski 1997, PRL 78:2690 | **HELD** — transfer, not loss: W and Q are one first-law difference; the only "loss" is the irreversible part W − ΔF, and it is a difference between two readings. |
| 4 | Is the arrow of time in the dynamics or in the observer's coarse-graining? | Q3 · (observer) | `Fig 4 :27` "The transform between scales loses information, and that is the point." | Teza & Stella 2020 | **OWED** (mint: *exact coarse-graining* as a bound term) — Tether says the transform is lossy; the world shows one decimation is lossless for entropy production. Which coarse-graining is the reading is not settled. |
| 5 | Does the demon's memory hold the entropy, or does the gas? | Q3 · (demon/memory) | `Fig 5 :67` "a frame cannot certify its own completeness" | Dillenschneider & Lutz 2009 | **HELD** — the memory is the ledger that cannot be internal to the gas; it is the demon's frame, not the gas's. |
| 6 | Does an algorithm's failure measure the object (instance) or the actor (algorithm's limits)? | Q3 × Q1 | `Fig 8 :39` "So a search that finds nothing is never a proof of absence." | — (not opened this pass) | **HELD** — failure is actor-side; it places nothing in the object. |
| 7 | Is a computation's heat charged to the function or to the machine's irreversibility? | Q3 × Q1 | `Fig 12 :126` "Bits price the description. Actions price finding out whether it holds." | Bennett 1973, IBM J. Res. Dev. 17:525 (abstract) | **HELD** — charged to the irreversible map, an operation; the function has no temperature. |
| 8 | When reversible computing saves heat, where does the saving sit? | Q3 × Q1 | `Fig 12 :125` "A composition costs in two currencies, and they do not add." | Bennett 1973 (abstract): reversible at every step, saving intermediate results | **HELD** — saved as heat, paid as memory: a trade, not an elimination. |
| 9 | Is "efficient" an energy statement or a time statement? | Q3 × Q1 · (efficiency) | `Fig 12 :130` "Summing them into one figure is the error this names, not the fix for it." | Jarzynski 1997 | **HELD** — two readings: efficient = actions; dissipated = bits; they do not convert into each other. |
| 10 | Does a per-object residual survive averaging over a trajectory ensemble? | Q3 × Q1 · (per-object) | `Fig 1 :42` "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | Jarzynski 1997: W depends on the initial microstate; only ⟨e^{−βW}⟩ equals e^{−βΔF} | **HELD** — the average is a macrostate fact; a per-trajectory Q is not bounded by it (negative fluctuations exist). |
| 11 | Is the search's irreversibility in the search space or in the search? | Q3 × Q1 | `Fig 6 :21` "MINT composes inside the closure and can never add an atom." | — (not opened this pass) | **HELD** — space = closure = object; mint = actor move. |
| 12 | Does a proof place the hardness, or only describe it? | Q3 × Q2 | `Fig 10 :42` "A verifier that can reconstruct the claim cannot verify it." | — (not opened this pass) | **HELD** — a proof from inside describes; placement needs a differing closure (`Fig 6 :23`). |
| 13 | Is a hardness proof a certificate about the object or about a class of algorithms? | Q3 × Q2 | `Fig 8 :40` "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | — (not opened this pass) | **HELD** — a class statement is actor-indexed; it does not place a per-object cost. |
| 14 | Is a proof a measurement of the object or a statement about the prover's frame? | Q3 × Q2 | `Fig 5 :67` "a frame cannot certify its own completeness" + `Fig 8 :37` "A frame cannot certify its own limit." | — (not opened this pass) | **HELD** — prover's frame; the object is touched only through what the proof states about it. |
| 15 | Does a proof locate irreversibility in the dynamics or in the coarse-graining? | Q3 × Q2 | `Fig 4 :31` "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up." | Teza & Stella 2020: hidden loops / "detectable entropy production is generally expected to lack erased loop contributions and therefore to be lower" | **OWED** (mint: *hidden entropy production* as a bound term) — world can reconstruct it for exact decimation; Tether holds the gap is a reading, not an error. Unreconciled. |
| 16 | Can the prover certify that no inversion exists? | Q3 × Q2 | `Fig 8 :37` "A frame cannot certify its own limit." | — (not opened this pass) | **UNREACHABLE** (under the prover's own frame: no self-certification; `Fig 8 :39`). |
| 17 | Is the Landauer cost a theorem about the erasure map or about the demon's knowledge? | Q3 × Q2 | `Fig 11 :49` "An actor's valence is relative to the residual, not a property it carries." | Dillenschneider & Lutz 2009: the bound "is thus given by the free energy difference of the erasure process" | **HELD** — it is a free-energy difference of the map, read on average; knowledge enters only as the choice of map. |
| 18 | Whose coarse-graining defines the entropy? | Q3 × Q4 | `Fig 4 :27` "The transform between scales loses information, and that is the point." | Teza & Stella 2020 | **HELD** — the observer's partition defines the macrostate entropy; the microstate production is frame-invariant only under exact decimation. |
| 19 | From whose frame is heat read: reservoir, system, or demon? | Q3 × Q4 | `Fig 2 :33` "The anchor must not update." | Jarzynski 1997 (β set by reservoir T of the initial equilibrium) | **HELD** — the reservoir is the anchor; system and demon are frames ranging against it. |
| 20 | Is the demon's information an objective correlation or a frame-relative quantity? | Q3 × Q4 | `Fig 11 :49` "An actor's valence is relative to the residual, not a property it carries." | Dillenschneider & Lutz 2009 | **HELD** — relative: the same bit is negentropy to the gas and cost to the memory. |
| 21 | Is kT ln2 in the eraser's frame or in the erased system's frame? | Q3 × Q4 | `Fig 11 :73` "The habitat is not the ground. The habitat is where actors come from and it updates; the ground is what settles, and it does not." | Dillenschneider & Lutz 2009 | **HELD** — the bound is the erased system's free-energy difference; the eraser is a frame that pays it. |
| 22 | Is the reservoir an anchor in the object, or a frame that updates? | Q3 × Q4 | `Fig 10 :22` "the ground does not update" + `Fig 2 :46` "Frames range against the ground. They do not negotiate with it." | — (not opened this pass) | **HELD** — anchor: it does not update; if it did, the reading would be coherent drift (`Fig 2 :34`). |
| 23 | If system and reservoir frames "agree" about entropy, does the agreement mean anything? | Q3 × Q4 | `Fig 2 :40` "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | — (not opened this pass) | **HELD** — shared pool: the agreement is the pool talking, not two frames confirming each other. |
| 24 | Is inversion hardness a property of the algorithm, the instance, or their pair? | Q3 × Q1 × Q4 | `Fig 11 :39` "capability is a property of agent-and-habitat, never of the agent alone." | — (not opened this pass) | **HELD** — neither pole: the pair. `Fig 11 :40` "An improvement that does not change contact changes nothing." |
| 25 | Does the frame select the residual, and so what counts as dissipated? | Q3 × Q4 × Q2 | `Fig 9 :53` "Nobody chooses. The gap does, and the gap is only as good as its description." | — (not opened this pass) | **HELD** — the residual selects, not the observer; but the description bounds how well it selects. |
| 26 | Is the loss in the reading while the price is in the object? | Q3 × Q4 × Q1 | `Fig 12 :125–126` "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." + `Fig 10 :24` | Jarzynski 1997 | **HELD** — yes: bits are read in the description, actions are paid in contact; the two ledgers never sum. |
| 27 | Does importing a proof from another closure place the hardness, or relocate it? | Q3 × Q2 × Q4 | `Fig 6 :23` "No frame escapes its own closure." + `Fig 9 :19` "the witness is always imported" | — (not opened this pass) | **HELD** — relocates: the witness is imported, so the placement is in the union, not in either frame. |
| 28 | Are underivable-in-principle and unreachable-at-budget the same placement? | Q3 × Q1 × Q2 | `Fig 8 :40` "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | — (not opened this pass) | **HELD** — different: the first is object-side, the second actor-side. |

---

## Mark distribution (28 rows)

| mark | count | rows |
|---|---|---|
| **HELD** | 25 | 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 |
| **OWED** (mint named) | 2 | 4 (*exact coarse-graining*), 15 (*hidden entropy production*) |
| **UNREACHABLE** (reading named) | 1 | 16 (under the prover's own frame) |
| **GAP** | 0 | — |

**Triangulation.** Rows 1, 4, 15, 18 are triangulated (Tether + Teza–Stella, low overlap: one is a framework of frames, the other a stochastic-thermodynamics decimation). Rows 2, 5, 17, 20, 21 triangulate on Dillenschneider–Lutz. Rows 3, 9, 10, 19, 26 triangulate on Jarzynski. Rows 7, 8 on Bennett. All other HELD rows are single-source (Tether only). No reading was averaged across objects.

---

## The most load-bearing HELD row

**Row 26 — "Is the loss in the reading while the price is in the object?" (Q3 × Q4 × Q1).**

This is the row the whole placement loop turns on, because it is the only one that answers Q3 without choosing a pole. Tether: `Fig 12 :125–126` "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." Read against the strata: **heat/entropy is the bits ledger** (a price on the description of a state), and **work/actions is the object-contact ledger** (a price on finding out whether the arrangement holds). The conserved quantity is the ground that "does not decay" (`Fig 10 :24`); the dissipative loss is what the channel fails to carry. So the placement is not "object or actor" but a **split that refuses to sum**: the loss shows up in the reading (macrostate, demon's description, coarse-graining), while the price is paid in contact with the object (the irreversible map, the reservoir, the microstate trajectory). The world corroborates the split without merging it: Jarzynski's dissipated work is exactly `⟨W⟩ − ΔF`, a difference of two readings, while each trajectory's `W` "depends upon the specific initial microstate" (Jarzynski 1997, PRL 78:2690) — per-object, not averaged.

A refuted expectation is banked here as a negative: the natural hope that "dissipation" is one number sitting in one place fails. `Fig 12 :130` names summing the two as "the error ... not the fix for it." The placement question is answered by keeping two ledgers, not by finding the one place.
