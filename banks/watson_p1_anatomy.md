# WATSON S4-SO1 P1: THE THEOREM 1.12 ANATOMY READ (Run 1170's P1, fired 2026-12-11)

MODE: grounded. One well-formed question this loop. Document pass: ZERO builds, ZERO fresh compute, ZERO external fetches; the on-disk bytes only. Lane: the TRANSFER lane only; the demand lane untouched; the three-object lesson held. No em dashes. AN ANATOMY READ IS NOT A PROOF AND NOT A CLAIM: the no-claim check ran on this row itself (Section 6).

SCOPE of every row: the on-disk text only - the record's banked rows (TETHER_VPVNP_TRANSFER_RECORD.md and its PvNP-Lean/record mirror), the composition spec's falsifier rows, and the transcript's banked verbatim excerpts (PvNP-Lean/record/p_np_session_transcript_2026-12-31.md.gz). The main session stamps the record; nothing is written there by this pass.

---

## 1. QUESTION (in effect terms)

WHERE DOES THEOREM 1.12'S PROOF CONSUME NONADAPTIVITY AND PARAMETRIC-HONESTY: does its conclusion survive ADAPTIVE QUERY SCHEDULES, and does F-1's validity condition [the coAM face covering the adaptive/boosting forms] resolve BY READ?

Stakes: if the proof's nonadaptivity consumption is LOCAL (a named lemma or step whose adaptivization is a priced, bounded modification), the evasion clause's gate OPENS: the adaptive form is not excluded by the read, and S4-SO1's evasion clause prices against the named local consumption. If the consumption is STRUCTURAL (woven through the argument's core), the gate CLOSES BY READ: the adaptive form faces the read's named structural obstruction and F-1's validity condition resolves toward COVERING. If the on-disk text underdetermines the anatomy, the gate stays UNRESOLVED-BY-READ and the evasion clause of ANY named adaptive reduction remains an assertion rather than a derivation.

## 2. SEARCHED (first, per A3)

### 2.1 The local TR26-052 text's location: SHORTFALL NAMED

- glob `**/*TR26-052*` over the decode tree: NO FILE.
- Name-pattern scan (tr26 | 052 | eccc | hirahara) over every .txt/.json/.tex/.pdf on disk: NO FILE.
- Content greps ("Theorem 1.12", "parametric-honest", "paddable", "GapLearn") over the banks, both record directories, posts, paper, assets, _attic and the watson folders: statement-level hits ONLY. No proof text of Theorem 1.12 exists in any on-disk file.
- The record banks the full text as having BEEN opened TWICE: record :1889-1890 (Run 2, 2026-11-28: "learning-theoretic BOOSTING closure: ECCC TR26-052 local full text plus the adaptive-reduction / boosting literature it cites") and the transcript's :31924-31925 block (2026-12-07, subagent "Import local Pessiland full text", source "ECCC TR26-052", a verbatim excerpt set). The text was in closure twice; NO full-text file is on disk NOW.

THE SHORTFALL, NAMED: the TR26-052 full text and the proof of Theorem 1.12 are NOT on disk. Per the pre-registered branch (c), the anatomy read runs on the record's banked excerpts and rows; it is NEVER fetched externally. The read is PARTIAL by construction.

### 2.2 The on-disk anchors, verbatim

1. Theorem 1.12, full statement (transcript :31925, block "Import local Pessiland full text"): "Theorem 1.12. Let γ, C, ℓ, and ε be as in Theorem 1.5. Suppose there is a randomized polynomial-time parametric-honest nonadaptive reduction from a paddable language L to Gap_{ε,γ}^{σ}Learn[ℓ] for σ(n) := C · ℓ(n). Then L ∈ coAM."
2. Theorem 1.12, short form (transcript :33079): "Suppose there is a randomized polynomial-time parametric-honest nonadaptive reduction from a paddable language L to GapLearn[ℓ] for σ(n) := C · ℓ(n). Then L ∈ coAM."
3. The AGGM06 parent barrier (transcript :31925): "The second barrier is the nonadaptive (black-box) reduction barrier of Akavia, Goldreich, Goldwasser, and Moshkovitz [AGGM06]. They showed that any problem reducible to the task of inverting one-way functions via randomized nonadaptive reductions is in coAM, and in particular, no NP-complete problems can be reducible to the task of inverting one-way functions unless NP ⊆ coAM."
4. The adaptive suggestion (transcript :31925; also :33073): "Almost all NP-hardness reductions in the literature of meta-complexity are parametric-honest and nonadaptive (see, e.g., [Hir23; Ila23] and references therein), and thus the barrier seems formidable. However, in the computational learning theory literature, adaptive reductions have been successfully employed in the context of boosting algorithms (e.g., [Sch90; Fel10; KK09; FS12]), and such techniques have been utilized in the literature of meta-complexity [HN21; GK23]. This suggests that adaptive reductions could offer a viable path toward overcoming this barrier."
5. The paper's own adaptive-statement scoping (transcript :33074): "This is the paper's only statement about adaptive reductions: a suggestion of a path, not a construction; all of its own NP-hardness and GapLearn-to-inversion reductions are explicitly nonadaptive."
6. The record rows: :967-972 (the barrier), :982-983 ("the nonadaptive route is excluded by the coAM barrier; the adaptive route is unpruned"), :1221-1226 ("the coAM exclusion of parametric-honest NONADAPTIVE reductions to GapLearn (TR26-052) - it is the only barrier whose cut lies INSIDE the live frame... SO WHAT REMAINS: 1 ADAPTIVE reduction (nonadaptive is coAM-excluded) - the single survivor"), :1889-1906 (Run 2's boosting closure), :2115-2122 (Run 6: "boosting adaptivity is internal to the learner. TR26-052 Theorem 1.12 sends reductions INTO coAM containment, not out"), :1807-1811 (the Avoid correction), :2896-2898 (Run 30's premise zoom), :965-966 (Section 6's CMMSA chain).
7. F-1 verbatim (watson_composition_spec.md :51): "F-1 (the coAM face): a theorem that EVERY reduction realizing the ell^{1-o(1)} face from a P/poly-oblivious source must be parametric-honest and nonadaptive (or otherwise inside TR26-052's Theorem 1.12 coverage), forcing the hard language into coAM. Kills step S4. The falsifier's own validity condition: it must cover the ADAPTIVE/boosting forms, which are currently unpruned; a killing proof that only covers nonadaptive reductions proves nothing here (that is the banked barrier itself)."

### 2.3 Theorem 1.12's banked statement and its role in the coAM barrier

The banked role (record :1221-1226): Theorem 1.12 is the ONLY barrier whose cut lies inside the live frame, so it defines the residual - the adaptive reduction, the single survivor. Its hypothesis class is the CONJUNCTION (parametric-honest AND nonadaptive); the paper's own suggestion names adaptivity as the path around it (anchor 4). Run 6's banked tell (record :2119): "TR26-052 Theorem 1.12 sends reductions INTO coAM containment, not out."

SEARCHED verdict: Theorem 1.12's PROOF anatomy is in NO closure on disk. The coverage class is banked at statement level in four independent closures (Run 2 :1898-1906; Run 6 :2115-2122; Run 30 :2896-2898; the barrier-cut row :1221-1226); the proof's steps are banked NOWHERE. That is a banked absence, not a proof of absence (Fig 8 :39): the closure searched is named in Section 8.

## 3. THE PRE-REGISTRATION (C2, frozen BEFORE any read)

The anatomy's branch table:

- (a) the proof's nonadaptivity consumption is LOCAL [a named lemma or step whose adaptivization is a priced, bounded modification] -> the evasion clause's gate OPENS: the adaptive form is not excluded by the read; S4-SO1's evasion clause prices against the named local consumption.
- (b) the nonadaptivity consumption is STRUCTURAL [woven through the argument's core, not isolable] -> the evasion clause's gate CLOSES BY READ: the adaptive form faces the read's named structural obstruction; F-1's validity condition resolves toward COVERING the adaptive form.
- (c) the anatomy is underdetermined from the on-disk text [the full proof not on disk] -> the shortfall named, the read partial, the gate's status UNRESOLVED-BY-READ. The parametric-honesty consumption is read on the same axes.

Direction check: the gate-open outcome is the composition's preferred direction (the route wants to survive); the branch table is frozen before the read and the read cannot aim at it. Branch (c) is exactly the shape that fires against that preference when the text is absent: it refuses to let an absent proof be read as either an opening or a closing. The falsifiers F-1..F-6 travel unchanged from the composition spec; none is discharged or re-priced here.

## 4. THE READ (the consumption points, priced as what the on-disk text supports)

What the on-disk text CAN price (each point carries its citation; nothing beyond it is asserted):

- CP-1 (THE HYPOTHESIS-CLASS CONJUNCTION; transcript :31925, :33079). The theorem's hypothesis carries two adjectives JOINTLY: "parametric-honest nonadaptive". The on-disk statement therefore shows the coverage class is the conjunction of the two premises. What it does not show: whether the proof consumes the two as two separable walls (two lemma-level consumption points) or as one fused object. Both readings are consistent with every on-disk byte.
- CP-2 (THE AGGM06 LINEAGE; transcript :31925). The on-disk description names Theorem 1.12's parent: AGGM06's "nonadaptive (black-box) reduction barrier", proved for reductions to one-way-function inversion. The parent's name carries "black-box" WITH "nonadaptive" in the banked form. The proof MECHANISM itself is not on disk: neither the parent barrier's protocol nor the GapLearn extension's protocol appears in any excerpt. The read cannot name where inside the protocol nonadaptivity is consumed; that would be an assertion, and P1 exists to prevent exactly that.
- CP-3 (THE STATEMENT-LEVEL PAIRING WITH THE ADAPTIVE SUGGESTION; transcript :31925, :33073-33074, anchor 5). The paper names adaptive (boosting) reductions as the suggested path past the barrier IN THE SAME SECTION as the barrier, and banked reading :33074 confirms this is the paper's ONLY adaptive statement. The on-disk text is consistent with BOTH branch (a) and branch (b): a suggestion implies neither that the adaptivization is a bounded modification (local) nor that it is impossible (structural). The suggestion prices the DIRECTION of the paper's own belief, not the proof's anatomy. Per Fig 9 :60, a filter must not hand over a verdict: the suggestion is a filter on where to look, not a witness on where nonadaptivity enters.
- CP-4 (THE PARAMETRIC-HONESTY AXIS; all on-disk sources). NO on-disk text defines "parametric-honest" or states where the proof consumes it. The term appears only inside the coverage class (record :967-972, :1898-1899) and inside F-1's banked form. The honesty axis is therefore UNREAD from disk: its consumption point is not locatable, its separability from the nonadaptivity consumption is not locatable. P4 (the honesty clause) stays gated, and its gate now carries TWO conditions: P1's anatomy in hand, and the text on disk.
- CP-5 (SECTION 6's CMMSA CHAIN; record :965-966). "Section 6 reduces CMMSA to agnostic learning under small-advice distributions; Section 7 reduces to inverting auxiliary-input functions." Banked at statement level. The chain's internal query structure (whether its own reductions are adaptive or nonadaptive is banked only for the paper's own reductions: "all its own NP-hardness reductions are nonadaptive", record :1898-1899) is not on disk. P2's banked anchor is this chain; the anchor is statement-level and P2's lemma is priced independently.

THE ADAPTIVE-SCHEDULE QUESTION, ANSWERED PER THE READ: NOT ANSWERABLE BY READ. The question "does the conclusion survive adaptive query schedules" is a question about the proof's interior, and the proof's interior is not on disk. What breaks: nothing that the read can name. What survives: nothing that the read can certify. The honest answer is the named shortfall, not a guess priced as a read.

## 5. THE ADJUDICATION

BRANCH FIRED: (c). The anatomy is underdetermined from the on-disk text: the full proof is not on disk, the read is partial, the shortfall is named (Section 2.1). Branch (a) does NOT fire: no on-disk lemma-level text exists from which a local consumption point could be named with a line citation. Branch (b) does NOT fire: no on-disk text supports calling the consumption structural; that call would be an assertion, and asserting it would be the exact failure P1 was priced to prevent (the evasion clause would be "derived" from nothing).

F-1's VALIDITY CONDITION: UNRESOLVED-BY-READ. Not resolved toward covering (branch (b) did not fire), not resolved toward not-covering (branch (a) did not fire). What the read DOES resolve is the resolution CHANNEL: the condition can be resolved by read only over the proof text; statement-level excerpts cannot price the evasion clause of any named adaptive reduction, no matter how many closures bank them.

THE GATE (the evasion clause's gate): UNRESOLVED-BY-READ. Consequences priced:
- P4 (the honesty clause) stays gated, now on P1's anatomy AND on the text restoration (CP-4).
- P2 (the weak-hypothesis interface) stays purchasable independently (its anchor is Section 6's chain, record :965-966, and its price does not run through the gate), but no P2 result closes the gate: the route's evasion clause remains an assertion until P1 lands on the proof text.
- P3 (the blowup absorption) untouched; its arithmetic is priced against the revised gap (record :952-955), not against the proof's anatomy.

THE FALSIFIER LEDGER: F-1..F-6 all travel UNCHANGED; NONE fired; all armed. F-1 does not fire: no ground-paid theorem covers the adaptive/boosting forms; the only banked theorem (Theorem 1.12) covers the parametric-honest NONADAPTIVE conjunction, which is the banked barrier itself, and F-1's own validity condition explicitly discounts that as "proves nothing here" (composition spec :51). The route is NOT dead at S4 and NOT lifted; the stall's status is SHARPENED-PURCHASE, unchanged from Run 1170, with P1 now half-priced: one loop spent, the read partial, the remaining price is the text restoration plus one read loop over it.

## 6. THE ROWS

- P1-L1 (THE LANDING ROW): BRANCH (c) FIRED: THE TR26-052 FULL TEXT AND THE PROOF OF THEOREM 1.12 ARE NOT ON DISK; THE ANATOMY READ RUNS ON THE BANKED EXCERPTS AND ROWS AND IS PARTIAL; THE CONSUMPTION POINTS CP-1..CP-5 ARE PRICED AT STATEMENT LEVEL; THE ADAPTIVE-SCHEDULE QUESTION AND THE PARAMETRIC-HONESTY AXIS ARE NOT ANSWERABLE BY READ. MODE: grounded. SCOPE: the transfer lane, on-disk bytes only.
- P1-L2 (THE SHORTFALL ROW): the full text was in closure TWICE (record :1889-1890, Run 2, 2026-11-28; transcript :31924-31925, 2026-12-07) and is on disk NOWHERE. The channel, not the ground, moved (Fig 10 :24): the banked statements do not decay, the local copy did. The restoration is the named purchase.
- P1-L3 (F-1'S VALIDITY CONDITION): UNRESOLVED-BY-READ. The condition resolves by read only over the proof text. F-1..F-6 armed, NONE fired; the route not dead, not lifted.
- P1-L4 (THE NEXT MOVE): the next loop's ONE well-formed question: RESTORE THE LOCAL TR26-052 FULL TEXT TO DISK (a SEARCHED-first pass over where the Run-2-era and 2026-12-07-era local copies went: the _attic, the logs, the temp stores the transcript's subagents read from; the restoration comes from banked sources only, NEVER an external fetch), then FIRE the anatomy read over the restored proof of Theorem 1.12: name each lemma or step where nonadaptivity and parametric-honesty are consumed, and adjudicate branches (a)/(b) from the proof itself. If the text cannot be restored from banked sources, P1's gate stays UNRESOLVED and P2 (the weak-hypothesis interface) may fire as the next purchasable sub-price, with the evasion clause explicitly carried as UNPRICED. Per Fig 3's chain discipline, S5 (the EF layers) stays UNWORKED while S4's input has not arrived.
- P1-L5 (THE NO-CLAIM CHECK, ON THIS ROW ITSELF): CLEAN. No P=NP or P!=NP inference anywhere; nothing asserts that Theorem 1.12's conclusion survives or fails adaptive query schedules; the branch adjudication is a status of the READ, not of the mathematics; every consumption point carries its citation or its named absence. P VS NP: OPEN.

## 7. THE FIGURE COMPLIANCE TABLE (all 15 referenced simultaneously)

| figure | governing line (verbatim) | how this ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | the anatomy priced per consumption point (CP-1..CP-5) and per axis (nonadaptivity, parametric-honesty); no blended "the proof consumes X" |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | the two premises of the coverage class are read as two slots, never merged into one adjective |
| Fig 1 | :23 "The ground enters as the only metric." | no ground payment claimed; the on-disk anchors are the only settled readings; the read certifies wiring, never the mathematics |
| Fig 1 | :25-26 "coverage, and compression achieved / predicates minted, and credibility accrued" | the counts (five consumption points, two closures that held the text) are frame-internal, not success measures |
| Fig 1 | :28 "The gap is measured per object, not per step." | per-axis, per-citation readings; the shortfall is measured per axis (nonadaptivity: unresolved; honesty: unread), never averaged |
| Fig 2 | :29-30 "An anchor is whatever settles the question ... If it moves when you push on it, it is not an anchor." | the falsifier ledger is stated before the read and not updated by it |
| Fig 2 | :31-32 "Independence ... is what makes agreement mean something." | the four coverage-class closures (Run 2, Run 6, Run 30, the barrier-cut row) counted at pool level; Run 2 and Run 6 read the same local text, so they are ONE witness |
| Fig 2 | :33 "The anchor must not update." | F-1..F-6 frozen; the pass spends a price, never discharges a falsifier |
| Fig 2 | :35 "Alignment is triangulation, not negotiation." | the branch table is the triangulation instrument; the adjudication comes from what is on disk, not from what the route wants |
| Fig 2 | :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the statement-level agreement of four closures is counted as the two pools it is (the local-text pool, the record row pool), not as four |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | a wrong branch call would close or open the route's gate; branch (c) is the purchase made at that size: refuse to resolve rather than resolve on absent text |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | no effort spent re-reading the banked statement level for a fourth time; the break is the missing proof text and the purchase is its restoration |
| Fig 3 | :20-21 "The chain is ordered by dependency ... effort spent above the break arrives at a step that cannot use it." | the sub-prices ordered by dependency: P1 gates P4 (now doubly gated); P2 purchasable but its route value runs through the gate |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | the adaptive-schedule question is a question BELOW the break (the proof is absent); the read refuses to answer it and banks the refusal |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | the anatomy has no instrument while the proof text is off disk: named, not finessed |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | the restoration crosses as a METHOD (re-locate the banked text), never as a replay of a past read's conclusions |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | the round trip banked: Run 1170 priced P1; this pass returns the partial read plus the named shortfall; the gap between them is the remaining price |
| Fig 5 | :33 "The three guards are a product, not a checklist." | support (the text was in closure twice), reachability (on-disk bytes only), novelty (the read is not an atom) all pass as a product |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the bargain: five priced consumption points + a named shortfall < an unpriced assertion that the gate opens or closes |
| Fig 5 | :53-55 "refuted: a term we hold is wrong; a term is owed that says so" | no refutation fired; but the refutable term is named: "the anatomy resolves by read" is FALSE while the text is off disk, and this row says so |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM" | the sought-for shape (branch (a), the gate open) pre-registered as an ordinary term in Section 3, bound before the read, and it accrued its residual: underdetermined |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | banked excerpts and rows only; zero external fetch; the pass invents no primitive |
| Fig 6 | :24 "Import from a live peer is debited against that frame's independence." | the transcript's verbatim excerpt block is an adopted import; its debit is carried (the subagent read the text, this pass did not), not re-paid |
| Fig 6 | :28-30 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it?" | INWARD: the on-disk representation (statement-level excerpts) cannot hold a proof anatomy; OUTWARD: the text may live in a temp store or attic, priced as the restoration pass first |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | the read starts from the instrument already returning something: the statement-level excerpt set, which prices the coverage class exactly |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | nothing deleted; the four coverage rows stand; P1's reachability narrowed: the anatomy is derivable only from the proof text |
| Fig 7 | :35-36 "A room's agreement is variation, not a verdict. ... The next room must differ from the last, and match the residual it surfaced." | this room (a document read over on-disk bytes) differs from the prior room (Run 1170's naming pass) and matches its surfaced residual (P1) |
| Fig 8 | :32 "Closure is idempotent." | the pass composes banked atoms; no search length over the banks adds the proof text by itself |
| Fig 8 | :39-40 "So a search that finds nothing is never a proof of absence." | the text's absence is a SEARCHED result over a named closure (the decode tree's file surface); its unavailability as proof text is NOT promoted to "the anatomy is unknowable" |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone." | the union banked: the statement-level excerpt set (prices the coverage class) + the record rows (price the barrier's role); the surplus is exactly where the shortfall lives |
| Fig 8 | :53 "Residual first, frame second." | the residual (the unlocatable consumption points) described in Section 1 before any file was opened |
| Fig 9 | :4-5 "First: is there a fact here? ... are not one hard question but several well-formed ones. Split it rather than search." | the anatomy question split: the nonadaptivity axis and the parametric-honesty axis priced separately (CP-1..CP-5 vs CP-4); the adaptive-schedule question split from F-1's validity question |
| Fig 9 | :27-28 "describe it before you go looking, or any frame you pick will seem to fit" | the effect sentence (Section 1) precedes the file searches |
| Fig 9 | :43-44 "The verdict tells you to leave. The lookup tells you where to go. ... Only a sealed room can be searched to the end." | the lookup answered: the decode tree's file surface is exhausted for proof text; the closure searched is named in Section 8 |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict." | the branch table filters; the falsifiers witness; the paper's own adaptive suggestion is used as a filter on where to look, never as a verdict (CP-3) |
| Fig 10 | :24 "the ground does not decay, the channel does" | the banked statements stand; the local copy is gone: the shortfall is a channel event, and the restoration is a channel repair, not a re-derivation |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it." | this pass cannot certify its own branch call; the adjudication is candidate until the proof text is on disk and read |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | the shortfall row is convention-layer: an obligation named (restore, then read), no world-claim about the theorem |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | declared stake: a subagent run under the standing delegation, spawned by a session that wants the route alive; branch (c) is the anti-aim instrument fired against that stake |
| Fig 11 | :43-44 "The habitat is enumerated, never composed." | the enumerated contact list: the two record directories, the banks, the transcript, the temp stores and _attic named as the restoration pass's search surface |
| Fig 11 | :61 "Introduction is available; exclusion is not." | nothing subtracted: the statement-level excerpts stay banked and useful; the absent text stays an obligation, not an exclusion |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | zero builds; this pass substitutes a paper pass for a build; it prices the wiring of the evasion clause, never capability |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information" | the bond carried: each consumption point names its relation to the gate (conjunction, lineage, filter, unread axis, anchor), not just its name |
| Fig 12 | :94 "The arrangement is the substance." | the arrangement (searched -> preregistered -> read -> adjudicated -> rowed) is the read; the citation list alone is not |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | the route named: CP-1..CP-5 are the -> chain from the priced question to the branch call |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits (the read's description length) and actions (the spent loop, the remaining restoration + read loops) priced apart, never summed |
| Fig 12 | :139-140 "A vocabulary that cannot refuse can only accumulate." | branch (c) IS the refusal: the read refuses to resolve on absent text, and the falsifier ledger stays the standing refusal operator |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence" | the four coverage closures counted by pool; shared-root rows debited as ONE witness per face |
| Fig 13 | :115-118 "The set is closed. The arrangements are not." | the on-disk excerpt set is closed; the anatomy read over it is the open arrangement, blocked on an import (the restored text) |
| Fig 13 | :128-135 "A term carries the atoms it was built from and the bonds that joined them." | provenance: every consumption point carries its file and line; decidability: what is derivable under what is held is named (the anatomy is NOT derivable from the excerpts; the restoration pass IS) |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | "the anatomy resolves by read" was a claim not yet makeable from disk; branch (c) names it as unmade, not as missing machinery |
| Operators | :73-74 "Subtraction is the nearest bond and is not it." | the read's pruning of the question (what CANNOT be answered from disk) is a subtraction face; the negation lives in the falsifier ledger and in the branch table's refusal |
| Symbols | :37-40 (R, the residual, per slot) and :53-59 (phi, its cost, the leftover) | the read is phi; left(R,phi) = the unpriced remainder: the restoration pass, the anatomy over the restored text, and the honesty axis CP-4; the bargain priced in Sections 5 and 6 |

## 8. UNKNOWNS NAMED AND THE SEARCHED CLOSURE

- Unknown 1 (P1's remaining price): where the Run-2-era and 2026-12-07-era local TR26-052 copies went, and whether the full text can be restored to disk from banked sources; then the proof-level anatomy of Theorem 1.12 over the restored text (branches (a)/(b) adjudicated from the proof, not from the excerpts).
- Unknown 2 (unchanged, separate): whether F-6's advice face has a truth (the composition spec's Unknown 2; untouched here).
- Unknown 3 (unchanged, downstream): the S^1_2 layer's feasibility face; S5 ordered OFF.
- Unknown 4 (unchanged, priced inside P2): whether the antichecker family's recast into a GapLearn-type NO-instance family admits the weak-hypothesis interface the CMMSA chain's Section-6 analogue gives for CMMSA; not derivable from the banked rows.
- Unknown 5 (new, named by CP-4): the definition of "parametric-honest" and its consumption point inside the proof; UNREAD while the text is off disk; P4's gate now carries it.

THE CLOSURE SEARCHED: glob **/*TR26-052* (no files); the name-pattern scan over every .txt/.json/.tex/.pdf (no files); content greps over TETHER_VPVNP_TRANSFER_RECORD.md (both copies), THEOREM_CLASS_CENSUS.md (both copies), watson_s4_reduction.md (both copies), watson_composition_spec.md (both copies), the PvNP-Lean banks directory, the record and record/data directories, the posts, paper, assets, _attic and watson folders, and p_np_session_transcript_2026-12-07.txt. Statement-level anchors found and banked; proof text found NOWHERE. No external source opened.

P VS NP: OPEN.
