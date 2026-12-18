# ROOM DL — candidate 5e: algorithm side 2 — improvement-instrument termini (circuit-LB / sparse-NP forall)

## FIVE-LINE HEADER (verbatim from `room_registrations.md`, ROOM DL)

- DECIDES: WATSON pass on ONE component: 'every improvement instrument lands at a circuit lower bound / sparse-NP forall' (Run 1587). TASK: for each NAMED improvement instrument in the banked rows (hardness magnification: Chen-Jin-Williams FOCS 2019; Hirahara FOCS 2018 / Watanabe 2020; Hirahara-Ogitsuka APPROX/RANDOM 2026; Dumer-Micciancio-Sudan FOCS'99; Moshkovitz ISAAC 2023 - all cited from Run 1431, NOT re-screened as reach), record its TERMINUS and test whether any lands somewhere other than a circuit lower bound / sparse-NP forall. One row per instrument, never averaged. FENCES: a circuit-LB terminus is a route ceiling, not a close; instruments cited not re-run as reach; NOT FOUND never ABSENT, two grades never merged, no P/NP claim, route ceiling, kernel arbiter. HONEST CEILING before search: IMPROVEMENT-INSTRUMENT-TERMINI-ALL-CEILING-IN-OPENED-SOURCES with each instrument's terminus named; no existence/impossibility. A = B -> do not run it.
- HOURS: one document/source pass over banked rows; opened primaries only where a terminus is ambiguous; failures NOT SEARCHED never ABSENT.
- PRIOR CASE: Run 1431 [named improvement instruments + their termini], Run 1587 [every improvement instrument lands at circuit-LB / sparse-NP forall], route ceiling.
- ANALOGUE: several roads all ending at the same closed gate - name each road's end, don't re-walk them [actors / currency / anchor = each instrument / its terminus / the circuit-LB gate].
- LIMIT: no P!=NP claim, no circuit bound, no collapse, two grades never merged; no kernel build; scratch under C:/Users/Admin/Documents/PvNP-thread/ only.

Status: WATSON document pass / REGISTERED / OPEN / UNBANKED. This file writes ONLY its own artifact; it appends nothing to the record, builds nothing and commits nothing. Scratch, if any, is under `C:/Users/Admin/Documents/PvNP-thread/` only. Scope line kept intact: NO P=NP OR P≠NP CLAIM; no lower bound against any circuit class attempted or banked (route ceiling); no collapse proof; the two grades (cited-terminus vs re-run reach; circuit-LB ceiling vs other ceiling types; worst-case vs average-case; toy vs general) are never merged; every conditional premise stays formally open; NOT FOUND is never ABSENT; the kernel is the arbiter.

---

## 0. HONEST CEILING (stated before search, kept for the whole document)

**Said first, as the registration requires:** a circuit-LB terminus is a route ceiling, not a close. These instruments are **cited, not re-run as reach** — each is recorded at the grade the banked rows already stamped, and no instrument is re-screened to see whether it "really" reaches the gap or the atom.

**IMPROVEMENT-INSTRUMENT-TERMINI-ALL-CEILING-IN-OPENED-SOURCES**, with each instrument's terminus named (§6, one row per instrument, never averaged):

| instrument (cited, not re-run) | terminus named up front |
|---|---|
| Chen–Jin–Williams FOCS 2019 (magnification) | circuit lower bounds (NP ⊄ P/poly, NP ⊄ NC¹, EXP ⊄ P/poly) from a sparse-NP antecedent — circuit-LB / sparse-NP ceiling |
| Hirahara FOCS 2018 + Watanabe 2020 (non-black-box WC→AC) | worst-case→average-case NP equivalence / premise-side — ceiling, different kind |
| Hirahara–Ogitsuka APPROX/RANDOM 2026 (one-sided-error parameterized reductions) | constant-factor hardness for the MDP/SVP sibling, derandomization conditional on a nondeterministic-circuit assumption — ceiling, different kind |
| Dumer–Micciancio–Sudan FOCS'99 (MDP, direct product) | NP-hardness of approximation for the MDP sibling with factor amplification — ceiling, different kind |
| Moshkovitz ISAAC 2023 (PCP regularization → CMMSA) | worst-case NP-hardness of CMMSA, coAM-capped (push to O(ℓ) ⇒ NP ⊆ coAM) — ceiling, different kind |
| arXiv:2611.26273 (locally dense codes, deterministic parameterized) | deterministic hardness for the SVP/MDP sibling, not available for MDL/CMMSA — ceiling, different kind |

**No existence claim and no impossibility claim anywhere in this room.** The ceiling is a statement about where banked instruments terminate in opened sources, not a proof that the gap cannot close or that any object does or does not exist. All that is asserted before the search is: every terminus is a CEILING; none is a close of the HN factor gap, none is slot (ii)/(iii), none is an unconditional OWF, none is a circuit lower bound banked here.

**Recorded rows carried, verbatim (not re-derived):**

- **Run 1431 (record :24171)** — named the world sources, including all six instruments above, and banked: "magnification [lands in circuit lower bounds - the route ceiling]"; "UNREACHABLE ... A circuit lower bound via magnification. Magnification is the hardness technique that lands here (Chen-Jin-Williams 2019), and this loop does not attempt circuit lower bounds." Also: "CLOSING IT GIVES ONLY PESSILAND'S EXCLUSION - equivalently a OWF CONDITIONAL on average-case hardness - NOT an unconditional OWF".
- **Run 1587 (record :24437)** — "every improvement instrument lands at a circuit lower bound / sparse-NP forall." Carried with its own scope: in Room BK §6.2 the claim is made of the *algorithm-side* improvement instruments — "magnification, derandomization, the fingerprint" — each landing at "a circuit-lower-bound terminus or a sparse-NP ∀ — wrong grade (Fig 12 :117) and route-ceiling breach." This room applies the test to the six Run-1431-named instruments (§1 scope note); it does not re-run any of them.

---

## 1. QUESTION

One component only: the per-instrument **TERMINI**. For each of the six named improvement instruments, record where it lands and test whether any lands somewhere other than a circuit lower bound / sparse-NP forall. Per object, never averaged (Fig 1 :28, carried from the banked rows).

1. What is each instrument's **terminus** — the proposition/object it produces, at the grade the banked rows stamped?
2. Does that terminus equal a **circuit lower bound** or a **sparse-NP ∀**, or is it a different kind of ceiling?
3. Does any terminus constitute a **close** of the HN ℓ factor gap, a receipt for slot (ii)/(iii), or an unconditional OWF? (Ceiling clause: none may.)
4. What is kept unfilled (OWED / NOT SEARCHED), with NOT FOUND never ABSENT?

**Scope note (provenance):** the registration parenthesizes five instruments; the task's Run-1431 list names six, adding **arXiv:2611.26273**, which appears in Run 1431's opened-sources list and in the artifact's §6. All six are recorded, one row each. No body is re-opened this pass; termini are read off the banked rows, so no fetch failure can here be mistaken for an absence.

**A = B check.** A = Run 1587's universal claim ("every improvement instrument lands at circuit-LB / sparse-NP forall", scoped in its own source to the algorithm-side trio magnification/derandomization/fingerprint). B = the six-cell terminus table in §8. A and B are not the same object: B resolves six differently-scoped Run-1431 instruments per object and finds one literal circuit-LB/sparse-NP terminus and five ceilings of other kinds — so the universal claim is not affirmed *verbatim* over B. Both horns still produce the same ACT (a per-instrument table, no close, no claim, no kernel term), but the recorded cells differ, which is the information the loop is for. **A ≠ B; the recording loop runs.** No instrument is re-walked as reach.

---

## 2. PER-INSTRUMENT CENSUS (actors / currency / anchor, before any verdict)

R, described before the search (Fig 9 :21-22 "arity · symmetry · scale"; Fig 9 :27-28 "describe it before you go looking"): **R = the terminating object of each improvement instrument when aimed at the CMMSA/GapLearn ℓ factor gap** — not the gap itself (banked HN26), not the approximator (Run 1440, OWED), not the atom (Run 1548, OWED). The six roads are a **partition**, not a union: each has one terminus, and the termini are not averaged into a "degree of ceiling."

| # | instrument | actors | currency | anchor (what it lands on) |
|---|---|---|---|---|
| 1 | Chen–Jin–Williams FOCS 2019 | a sparse NP language + a slightly-better-than-best algorithm | circuit size (n^{1+ε} → breakthrough) | the circuit class: NP ⊄ P/poly, NP ⊄ NC¹, EXP ⊄ P/poly |
| 2 | Hirahara FOCS 2018 + Watanabe 2020 | an NP problem outside coNP + a samplable distribution | worst-case vs average-case hardness; black-box vs non-black-box access | a distributional NP problem (the premise-side / slot-(ii) twin) |
| 3 | Hirahara–Ogitsuka APPROX/RANDOM 2026 | a code/lattice instance + a randomized FPT reduction | approximation factor + one-sided error; determinism as a priced extra | MDP/SVP sibling inapproximability |
| 4 | Dumer–Micciancio–Sudan FOCS'99 | a linear code + a reverse-unfaithful random reduction | multiplicative approximation factor (constant → 2^{log^{1−ε} n}) | MDP NP-hardness under RUR (sibling) |
| 5 | Moshkovitz ISAAC 2023 | a low-error PCP + a monotone-formula reduction | PCP degree/error → CMMSA factor | worst-case NP-hardness of CMMSA (coAM-capped) |
| 6 | arXiv:2611.26273 | a locally dense code + a deterministic parameterized reduction | parameterized approximation factor + determinism | deterministic SVP/MDP hardness (sibling) |

Order by dependency: #5/#4/#3/#6 are the PCP/code-side hardness family (they build the hardness endpoint and the sibling); #2 is the worst→average bridge between the two characterization rows; #1 is the multiplier that converts a weak bound into a circuit bound. The census fixes which figure line governs each; no figure line names any of these instruments or their termini (a GAP, stated in §3).

---

## 3. TETHER (primary — quoted VERBATIM BEFORE any verdict in §6)

Required lines, opened and quoted before the terminus table is read:

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."
- **Fig 6 :27** — "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
- **Fig 6 :41-43** — "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that." / "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because" / "something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

**What each says here (per domain, kept separate):**

- **Fig 6 :21** governs mint vs import. These six are methods already in the closure; recording their termini composes inside it and adds no atom. This is the Tether warrant for "cited, not re-run as reach": a terminus table cannot manufacture a new instrument or a gap-close.
- **Fig 6 :27** governs the look of a wall from inside. Every terminus in §8 is a "reachability fails" reading at its own grade; from inside the instrument's frame a depth ceiling and a genuine absence look the same. Hence NOT FOUND is never ABSENT, and no terminus is promoted to a proof that the gap cannot close.
- **Fig 6 :41-43** governs the monotone record vs the fallible reach. The six termini are records (proved hardness facts, proved sibling bounds, proved circuit implications) — monotone; the *algorithm-side* reach at O(ℓ) is what could fall. A recorded terminus is never a reached close: "one monotone, one not."
- **Fig 9 :60** governs filters vs witnesses. A terminus priced at a circuit bound, a sparse-NP ∀, a sibling object or a collapse is a **filter for the budget** — it can rule configurations out; it cannot hand you the **verdict** that the factor gap is closed or that the atom exists. The table in §8 is filter-grade throughout.
- **Fig 8 :39** governs search failure. Bodies were NOT SEARCHED this pass by design (instruments cited, not re-run); that is a NOT SEARCHED / NOT FOUND fact, never an ABSENT verdict.
- **Fig 2 :40** governs the evidence pool — see below.

**Strain tests (a line governing a different quantity sends the domain back to census):**

- Fig 6 :21/:41-43 speak of minting/importing and of closure-vs-reach, not of "terminus identity" directly. Strained against the question? No — the domain is *instrument reach*, and a terminus is exactly where a reach stops. The lines govern the quantity being decided (where the instrument lands), so the domain holds. The mint line does **not** license re-running the instruments (that would be a mint attempt, forbidden by LIMIT).
- Fig 8 :39 speaks of a *search that finds nothing*, while this room performs no search. Strained? No — it governs the epistemic grade of every "no close found" cell: NOT FOUND / NOT SEARCHED, never ABSENT. It is applied as a fence, not as a result.
- Fig 6 :27 speaks of unreachability, not of "different ceiling kinds." Strained? No — it is precisely why a sibling-object terminus and a circuit-LB terminus cannot be averaged into one "the instruments fail" claim; each is read per object, and looking-alike is not identity.

**One evidence pool (Fig 2 :40).** All six rows are read from a **single** banked pool — the Run 1431 artifact (`loop_gap_techniques.md` §§2-8, §§"What techniques exist"/"What was tried"), with the circuit-LB row reinforced by Run 1089/Room BB/Run 1575/Run 1587 in the same corridor lineage. The six termini therefore agree as **one witness that the banked instruments are ceilings**, not as six independent confirmations. From Fig 2 :40, "agreement about the world is worthless when the agreeing frames share an evidence pool": the table is corroboration of the *shape* (several roads, ceiling ends), not an independent verdict that the gap cannot close. No second, low-overlap frame was opened this pass; if one is needed, it is a NEXT PIECE, not a claim here.

GAP (stated, not filled): no figure line names CMMSA, a circuit class, a sparse NP language, MDP/SVP, PCP regularization, or any of the six instruments. The bridge from the figure's "reach stops" to a specific terminus is the banked rows' reading, carried, not derived here.

---

## 4. WORLD (secondary, corroboration only — sources cited, NOT re-opened as reach)

Opened this pass: **none as reach**. The following are banked quotations carried from the named rows (author/venue/year as banked), used only to name each terminus:

- **L. Chen, C. Jin, R. Williams, "Hardness Magnification for all Sparse NP Languages," FOCS 2019 (ECCC TR19-118)** — Run 1431 artifact §8: "minor (n^{1+ε}-style) lower bounds for MCSP[2^{o(m)}] or MKtP[2^{o(m)}] would imply breakthrough circuit lower bounds such as NP is not in P/poly, NP is not in NC^1, or EXP is not in P/poly." Banked reading: "it lands in circuit lower bounds - which this loop does not attempt (route-ceiling). It is reported, not pursued." (Oliveira–Santhanam FOCS 2018 named as the discovery source, **NOT SEARCHED** this pass, never ABSENT — carried from Run 1431.)
- **S. Hirahara, "Non-Black-Box Worst-Case to Average-Case Reductions within NP," FOCS 2018 / SIAM J. Comput. 2023** — Run 1431 artifact §7: "We present the first non-black-box worst-case to average-case reduction from a problem outside coNP ... to a distributional NP problem." **K. Watanabe, APPROX/RANDOM 2020**: cannot be black-box without unproven assumptions (as banked). Banked reading: "the bridge between the two rows of the Hirahara-Nanashima characterization."
- **S. Hirahara, K. Ogitsuka, "One-Sided-Error Parameterized Reductions for the Minimum Distance and Shortest Vector Problems," APPROX/RANDOM 2026 (LIPIcs 392, art. 46)** — Run 1431 artifact §5: deterministic reductions "notoriously difficult"; randomized FPT many-one reductions with one-sided error (NO→NO) at constant factors; derandomized under a nondeterministic-circuit assumption. Banked transfer row (OWED #4): "The MDP sibling has them ... MDL/CMMSA does not yet."
- **I. Dumer, D. Micciancio, M. Sudan, "Hardness of Approximating the Minimum Distance of a Linear Code," FOCS 1999 / IEEE Trans. Inform. Theory 49(1), 2003** — Run 1431 artifact §4: "approximating the minimum distance problem within any constant factor is hard for NP under polynomial reverse unfaithful random reductions (RUR-reductions), and approximating it within 2^{log^{1−ε} n} is hard under quasi-polynomial RUR-reductions"; "... we use direct product constructions to amplify the inapproximability factor ..." Banked reading: MDP is "the closest structural sibling" of the MDL quantity; MDL direct-product analogue OWED (#5).
- **D. Moshkovitz, "Regularization of Low Error PCPs and an Application to MCSP," ISAAC 2023 (LIPIcs 283)** — Run 1431 artifact §3: "regularize and reduce degree of PCPs with a possibly large number of queries and low soundness error. As an application, we prove NP-hardness of an unweighted variant of the collective minimum monotone satisfying assignment problem ... under randomized reductions." Banked reading (§2): PCP/gap-amplification family "is what produced ℓ^{Ω(1)} then ℓ^{1-o(1)}."
- **"Deterministic Parameterized Inapproximability of the Shortest Vector and Minimum Distance Problems," arXiv:2611.26273 (2026)** — Run 1431 artifact §6: "we deterministically construct a locally dense code, the coding analogue of a locally dense lattice." Banked reading: "the strongest form the MDP lineage has, and it is not yet available for the MDL/CMMSA quantity."

**NOT SEARCHED this pass, never ABSENT:** every instrument's full body (cited at Run 1431 grade only); Oliveira–Santhanam FOCS 2018 body; the journals' final versions; Atserias–Müller venue; MZ26 body (also NOT SEARCHED at Runs 1549/1587). No fetch was attempted, so no failure is recorded; per Fig 8 :39 none of these is an absence fact. No world source was read that could flip a Tether verdict, and none is claimed to be independent evidence (Fig 2 :40).

---

## 5. WHAT IS TESTED — the per-object predicate

The census (§2) fixes six distinct objects; the test applied to each is:

- **P1 (literal terminus):** what proposition/object does this instrument produce, at its banked grade?
- **P2 (the Run 1587 predicate):** is that terminus a circuit lower bound or a sparse-NP ∀ — or a different ceiling kind?
- **P3 (the ceiling clause):** is it nonetheless a ceiling (never a close of the factor gap, never slot (ii)/(iii), never an unconditional OWF, never a circuit bound banked here)?

Each predicate is evaluated **per row**; P2 is counted, P3 is asserted, and no row's P2 result is transferred to another row's P3. This is the "one row per instrument, never averaged" rule made explicit.

---

## 6. PER-INSTRUMENT TERMINUS TABLE (one row per instrument, never averaged)

Verdicts are read only after the verbatim Tether quotes in §3. Column "lands at circuit-LB / sparse-NP ∀?" is the literal P2 test; column "still a ceiling?" is the honest ceiling P3 of §0. **No row is a close.**

| # | Instrument (cited, not re-run) | TERMINUS (where it lands) | Lands at circuit-LB / sparse-NP ∀? | Still a ceiling? / grade kept | Fence |
|---|---|---|---|---|---|
| 1 | Chen–Jin–Williams FOCS 2019 — hardness magnification | **Circuit lower bounds**: NP ⊄ P/poly, NP ⊄ NC¹, EXP ⊄ P/poly, from minor MCSP/MKtP bounds over **all sparse NP languages** | **YES** — both: circuit-LB terminus, sparse-NP antecedent | **YES, route ceiling.** Banked Run 1431 UNREACHABLE: "A circuit lower bound via magnification ... this loop does not attempt circuit lower bounds." A circuit-LB terminus is a ceiling, not a close | No circuit bound attempted or banked here; no P/NP claim; cited, not re-run |
| 2 | Hirahara FOCS 2018 + Watanabe 2020 — non-black-box WC→AC | **Worst-case→average-case NP equivalence**: a reduction to a distributional NP problem; Watanabe: not black-box without unproven assumptions | **NO** — lands at average-case NP hardness (the premise-side / slot-(ii) twin), not a circuit LB and not a sparse-NP ∀ | **YES, different ceiling.** It ends at the corridor's standing OWED premise (Run 1440/1441); the push at the relevant factor is coAM-capped by AGGM/Thm 1.12 (Run 1587 hardness side) | Premise-side ceiling is not a close; no existence/impossibility; two grades (worst-case/average-case) never merged |
| 3 | Hirahara–Ogitsuka APPROX/RANDOM 2026 — one-sided-error parameterized reductions | **MDP/SVP sibling**: constant-factor one-sided-error hardness; derandomization conditional on a nondeterministic-circuit assumption | **NO** — sibling-object hardness + a circuit-shaped *premise*; not a circuit-LB conclusion, not a sparse-NP ∀ | **YES, different ceiling.** Right technique, wrong object (Fig 12 :117 "same atoms, wrong bond" as banked); transfer to MDL/CMMSA is OWED #4 | "Derandomized under assumption" is a conditional, not a close; no collapse claimed |
| 4 | Dumer–Micciancio–Sudan FOCS'99 — MDP + direct product | **MDP NP-hardness under RUR**, constant factor amplified to 2^{log^{1−ε} n} by direct product | **NO** — hardness of the **sibling** MDP quantity, not a circuit LB / sparse-NP ∀ | **YES, different ceiling.** The technique is the right shape, the object is wrong for MDL/CMMSA; the MDL direct-product analogue is OWED #5 | Sibling hardness is not the MDL factor gap; no averaging of objects |
| 5 | Moshkovitz ISAAC 2023 — PCP regularization → MCSP | **Worst-case NP-hardness of CMMSA** under randomized reductions, produced by code-side PCP regularization; capped at O(ℓ) by the coAM protocol | **NO** — worst-case hardness endpoint, not a circuit LB / sparse-NP ∀. Its push to O(ℓ) terminates at **NP ⊆ coAM** (a collapse ceiling) | **YES, different ceiling (collapse).** Run 1431 UNREACHABLE #1: "Closing the worst-case interval at the hard end (O(ℓ) NP-hardness). Would give NP ⊆ coAM ... Named as a route-ceiling, not attempted" | Collapse ceiling is not a close; no collapse proof; worst-case pin kept separate from average-case characterisation |
| 6 | arXiv:2611.26273 — locally dense codes, deterministic parameterized | **Deterministic SVP/MDP sibling hardness** via locally dense codes; "not yet available for the MDL/CMMSA quantity" | **NO** — deterministic sibling hardness + a code-side construction; not a circuit LB / sparse-NP ∀ | **YES, different ceiling.** Strongest form of the MDP lineage; transfer to MDL/CMMSA OWED (banked §6/#4 family) | Sibling ceiling, not a close; body NOT SEARCHED this pass, never ABSENT |

**Counted, not averaged:** literal circuit-LB/sparse-NP terminus = **1 of 6** (#1). Ceilings of other kinds = **5 of 6** (#2 premise-side; #3/#4/#6 sibling-object; #5 collapse). Closes of the HN factor gap = **0 of 6**. Receipts for slot (ii)/(iii) = **0 of 6**. Unconditional OWFs = **0 of 6**. Circuit lower bounds attempted or banked in this room = **0** (row #1 records a banked ceiling only). These are six separate readings; adding or averaging them would contradict Fig 1 :28 (carried) and the registration's "one row per instrument, never averaged."

**Result of the test.** Run 1587's literal universal — "every improvement instrument lands at a circuit lower bound / sparse-NP forall" — is **confirmed for the algorithm-side trio it actually named in Room BK §6.2** (magnification → circuit LB; derandomization → circuit-shaped premise; fingerprint → sparse-NP ∀), and **not affirmed verbatim over the broader six-instrument Run-1431 set**: five of six terminate at ceilings of a different kind. What holds without exception over all six is the honest ceiling: **every terminus is a ceiling, none is a close**. That is the whole deliverable; no existence or impossibility conclusion follows from it.

---

## 7. SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, and how far have you come?** Started at Run 1587's single sentence ("every improvement instrument lands at a circuit lower bound / sparse-NP forall") and the six Run-1431-named instruments. Ended with one terminus per instrument named from the banked rows, the literal test applied per row, and the scope of Run 1587's claim corrected (algorithm-side trio vs broader Run-1431 set). Residual **unchanged in kind** (the gap is not closed; the atom stays OWED); what is new is a **graded, per-object terminus table** — new information, not new reach.
2. **What traction has been found?** Held under check: magnification's circuit-LB/sparse-NP terminus (Run 1431 UNREACHABLE); the non-black-box WC→AC bridge ending at the premise-side (Run 1440/1441); the three sibling-object termini (Run 1431 OWED #4/#5 and §6); the coAM/collapse ceiling on the Moshkovitz endpoint (Run 1431 UNREACHABLE #1). Refused terms with what refused them: "gap closed" (no row); "unconditional OWF" (ceiling §0); "all six land at circuit-LB" (five rows say otherwise); "an instrument lands at ABSENT" (Fig 8 :39); "six independent confirmations" (one evidence pool, Fig 2 :40).
3. **What is still open, and what would close it?** (a) the algorithm-side approximator at σ₁ under no OWF (Run 1440, standing OWED) — the only direction yielding Pessiland's exclusion without a collapse; (b) a nonadaptive-barrier-dodging hardness proof at O(ℓ) (Room AC 1549 PCP-step coordinate) — its terminus would be NP ⊆ coAM, a collapse ceiling; (c) transfer of the sibling instruments (#3/#4/#6) to MDL/CMMSA (OWED #4/#5); (d) all six bodies / Oliveira–Santhanam / MZ26 (NOT SEARCHED). None is a circuit lower bound, a collapse proof, or a close attempted here.
4. **What did the aggregate surface?** Eleven readings, one line each, never merged: (i) Run 1431's six named sources; (ii) magnification's sparse-NP antecedent; (iii) magnification's circuit-LB conclusion; (iv) the WC→AC bridge; (v) Watanabe's black-box caveat; (vi) one-sided-error vs deterministic MDP/SVP; (vii) DMS constant→quasi-poly factor; (viii) direct-product amplification; (ix) Moshkovitz PCP regularization; (x) coAM cap at O(ℓ); (xi) locally dense codes. The aggregate is a census, not a score; no "degree of ceiling" was computed.
5. **What is each one's status?** MUST-REMAIN-TRUE: (ii)–(xi) as banked theorem/terminus readings at their own grades. POSSIBLY TRUE: (a)–(d) in Q3. EXCLUDED: any ABSENCE claim; any unconditional-OWF promotion; any collapse/circuit bound; any merge of the six termini; any claim that a ceiling hands a verdict (Fig 9 :60); any claim that the one-pool agreement is six independent witnesses (Fig 2 :40).
6. **Which is a room?** None new. The live directions are already named pieces: (a) = Run 1440's approximator; (b) = Room AC 1549's PCP-step coordinate at Wee's O; (c) = Run 1431 OWED #4/#5; (d) = NOT SEARCHED sources. Re-opening any of them as a fresh reach test would be repetition (failure #5) and would breach the LIMIT. The magnification side-target stays at its banked route ceiling; it is not re-screened as reach.

---

## 8. FIVE-NAMED-FAILURES CHECK

1. **Renaming a closure** — refused: the closure searched is the named improvement-instrument termini alone, at the grade banked in Run 1431. The scope correction (Run 1587's trio vs the broader six) is a reading of the banked rows, not a renamed-closure hunt; no instrument was re-opened as a new reach target.
2. **Anchor read too narrowly** — refused: each terminus anchored to its own author/venue/year and quoted line; NIST-style flattening barred — the circuit-LB terminus (#1) is not read as "the" answer for #2–#6, and the sibling termini (#3/#4/#6) are not merged with the premise-side (#2) or collapse (#5) ceilings. Bodies NOT SEARCHED stay NOT SEARCHED, never ABSENT (Fig 8 :39); the one evidence pool is declared (Fig 2 :40).
3. **Inert vocabulary** — refused: "terminus," "circuit-LB ceiling," "sibling ceiling," "premise-side ceiling," "collapse ceiling," "cited-not-reach," "route ceiling," "one evidence pool" each decide a disposition. Deleting any collapses a verdict — e.g. without "cited-not-reach," row #1 would read as a circuit bound banked here (forbidden); without "sibling," rows #3/#4/#6 would read as progress on MDL/CMMSA (false); without "one evidence pool," six rows would count as six witnesses (Fig 2 :40).
4. **Descriptive pricing** — refused: the prices are the sources' own units (n^{1+ε}, NP ⊄ NC¹, ℓ^{Ω(1)}→ℓ^{1−o(1)}, 2^{log^{1−ε} n}, constant factor, O(ℓ)→NP ⊆ coAM). No scalarized "closeness-to-gap" score is invented; every row is graded as a ceiling, never promoted (Fig 9 :60). No kernel term is fabricated.
5. **Repetition as traction** — refused: Runs 1431/1440/1441/1548/1549/1575/1587 and Rooms AC/BB/BK are cited as banked rows, not re-derived, and no body is re-opened (the one document pass only names termini already stamped). The only new content is the per-object terminus table and the scope correction of Run 1587's claim. No kernel build, no record append, no commit.

---

## 9. NEXT PIECE

No close was reached, so no receipt is stamped and no kernel term is handed (LIMIT). The carried pieces are named, not re-opened:

- **INWARD (instrument extension):** the algorithm-side approximator at σ₁ = ℓ^{1−o(1)} under no OWF (Run 1440's standing OWED piece) — the only direction that yields Pessiland's exclusion without a collapse. The terminus table confirms it is still the missing piece: none of the six instruments supplies it.
- **OUTWARD (source gate + shadow test):** Room AC 1549's PCP-step coordinate check at Wee's O — under h^O, is the Minzer–Zheng star-projection (m+1)-CSP hardness correct there (→ Stage 2 fires) or refuted (→ the PCP horn closes)? Prerequisite: MZ26 body (NOT SEARCHED) and a fixed PCP-verifier access model. A genuinely second, low-overlap frame would also answer the Fig 2 :40 one-pool caveat; none was opened here.
- **NOT SEARCHED this pass, never ABSENT:** all six instrument bodies; Oliveira–Santhanam FOCS 2018; MZ26; final journal versions. Per Fig 8 :39, none of these is a proof that any terminus is absent or that the gap cannot close.

The atom stays **OWED**. If any of these termini is ever converted into a close, the conversion would still give only Pessiland's exclusion — a conditional OWF — never slot (ii)/(iii) and never an unconditional OWF (Runs 1431/1440).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO P=NP OR P≠NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING — ROW #1 RECORDS A BANKED CEILING ONLY). NO COLLAPSE PROOF ATTEMPTED OR BANKED. NO EXISTENCE AND NO IMPOSSIBILITY CLAIM. INSTRUMENTS CITED, NOT RE-RUN AS REACH. TWO GRADES NEVER MERGED (cited-terminus / re-run reach; circuit-LB / sibling / premise-side / collapse ceilings; worst-case / average-case; toy / general). NOT FOUND IS NEVER ABSENT; NOT SEARCHED IS NEVER ABSENT (FIG 8 :39). THE SIX ROWS ARE ONE EVIDENCE POOL, NOT SIX WITNESSES (FIG 2 :40). FILTERS FOR THE BUDGET, NEVER A VERDICT (FIG 9 :60). NO KERNEL BUILD. VERDICT: IMPROVEMENT-INSTRUMENT-TERMINI-ALL-CEILING-IN-OPENED-SOURCES — SIX INSTRUMENTS, ONE ROW EACH, ALL CEILINGS, ZERO CLOSES; RUN 1587'S LITERAL CLAIM CONFIRMED FOR ITS ALGORITHM-SIDE TRIO, NOT AFFIRMED VERBATIM OVER THE BROADER RUN-1431 SET; ATOM OWED. VALIDATION SEAT = THE KERNEL PLUS THE MATH/SCIENCE COMMUNITY. THE KERNEL IS THE ARBITER.
