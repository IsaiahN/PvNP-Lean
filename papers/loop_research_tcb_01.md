# Loop research_tcb_01: holdings vs literature on TC0-tier CAPP/SAT, THR-THR Tier B text, post-STOC26 follow-ups

DECIDES: what the repo actually holds (by file:line, classified) versus what opened literature now contains on (a) TC0-tier CAPP/SAT algorithms beyond depth 2, (b) complete Tier B text for Chen-Tal-Wang STOC26 plus formalization efforts, (c) follow-up work after Chen-Tal-Wang STOC26. Records only. No Lean edits.
HOURS: one inventory pass over three sister Lean files plus loop_frontierb3b_01.md; cslib-frontier clone grep at commit 4e305867; websearch passes listed per section below.
PRIOR CASE: lean/FrontierB3bShadow.lean (B3b skeleton, commit f2d01aae), lean/FrontierTierShadow.lean (Tier inventory), lean/FrontierTC0Shadow.lean (Tier C slot), papers/loop_frontierb3b_01.md (provenance table), papers/loop_tc0_gen_01.md to loop_tc0_gen_03.md (B3c candidate rounds, sister rooms read-only here).
ANALOGUE: n/a (inventory plus literature opening; no analogue is evidence).
LIMIT: no P=NP claim, no P!=NP claim. Every external lower bound is cited only as a conditional shape (algorithm hypothesis implies separation shape) or as an attributed external statement with provenance grade. No external statement is upgraded past its opened text.

HEAD at room start: d88019dc (lean: sqbound_32 S3 ...), checked via git log in this room. Working tree carried unrelated sister edits (BothCollapseShadow, ClockFreePhiShadow, SquaredBoundShadow modified; sq32 txt files and two loop records untracked) at room start; this room commits only this file, explicitly.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Use: Fig 6 :32 separates the held skeleton (descriptions, named fields) from opened primary text (returning something) and from faithful definitions (instrument). Fig 8 :40-42 separates the missing text tails (unreachable-at-budget for the prior search channel; remedy applied here: new targeted queries) from the faithful paper circuit model and any depth-3 algorithm (underivable from slot; named residues below).

WATSON header note: Fig6:32 and Fig8:40-42 labels as cited in the task. Per-domain verdicts below are never averaged.

## (i) HOLDINGS INVENTORY (in-repo, classified, file:line)

Classification key: DEFINITION (a Lean def or structure datatype with no external claim), NAMED HYPOTHESIS FIELD (a structure field asserting an external-shaped statement, uninhabited), CONDITIONAL THEOREM (a proved Lean theorem whose hypotheses include named fields), EXTRACTED TEXT (quoted external text banked in a record).

### lean/FrontierB3bShadow.lean

| Item | Lines | Class | Exact held content |
|---|---|---|---|
| ThrGate, ThrThr2, XorThrThr2, eval, acceptCount, acceptProb | 62-106 | DEFINITION | Minimal integer-weight depth-2 datatype replayed from FrontierTierShadow; header lines 55-59 state the paper size measure, weight bit-length, fan-in are NOT modelled |
| acceptCount_le, acceptProb_nonneg, acceptProb_le_one, witness lemmas | 108-123, 267-273 | CONDITIONAL THEOREM (unconditional on datatype) | Proved bounds and the n=1,h=1 witness acceptCount=1, acceptProb=1/2 by decide |
| CappRuntimeShape, ThrThrSizeShape, NoThrThrSizeShape | 138-151 | DEFINITION (shadow shapes) | Real-exponent shadows; lines 147-149: negated size shadow "at shadow grade only; no circuit class is defined here" |
| CappThrThr12Hyp | 174-183 | NAMED HYPOTHESIS FIELD (structure) | Fields estimate, err, runtime, err_tendsto_zero, accurate, exponent_saving. exponent_saving (181-183): "for every eps in (0,1), some delta with eps < delta < 1 (the Omega(eps) shadow), 0 < c0, constant M, and the runtime bound. NAMED HYPOTHESIS FIELD, NOT PROVED" (header 169-172). No instance claimed (172) |
| CappThrThr12Hyp.accurate size gate | 163-168, 179-180 | GAP NAMED IN FILE | "The O(n^(2.5-eps)) size gate of the extracted statement is NOT modelled... this field is therefore stated for every instance of the minimal datatype... named here as a residue" |
| cappRuntimeShape_of_12, capp12_accurate_conditional, capp12_err_conditional | 188-205 | CONDITIONAL THEOREM | Projections of the named fields only (188-192 instantiates exponent_saving at eps=1/2) |
| Lemma38TransferHyp | 222-223 | NAMED HYPOTHESIS FIELD | transfer : CappRuntimeShape t -> NoThrThrSizeShape s. Header 220-221: "Not inhabited here" |
| lemma38_conditional | 230-233 | CONDITIONAL THEOREM | CappThrThr12Hyp + Lemma38TransferHyp give NoThrThrSizeShape. Header 225-229: "Hypothesis composition only; proves neither the algorithm nor the lower bound" |
| not_capp12_of_sizeShape | 239-243 | CONDITIONAL THEOREM | Contrapositive of the same named field |

### lean/FrontierTierShadow.lean

| Item | Lines | Class | Exact held content |
|---|---|---|---|
| AccThrDeciderHyp, accThr_decider_conditional | 116-132 | NAMED HYPOTHESIS FIELD + CONDITIONAL THEOREM | Abstract port of the clone Tier A decider shape; header 104-114: clone binding left to transfer room; DECISION only, no counting field, matching clone open #SAT note |
| ThrGate/ThrThr2/XorThrThr2/acceptCount/acceptProb (Tier B datatype) | 148-213 | DEFINITION | Same minimal datatype; header 140-145: "not a faithful formalization of the paper's circuit model (fan-in, weight bit-length, and size measure conventions are NOT modelled)" |
| CappRuntimeShape, ThrThrSizeShape, NoThrThrSizeShape | 230-241 | DEFINITION (shadow shapes) | Existential form with some 0<eps<delta<1 (single eps, not per-eps) |
| CappThrThrHyp | 255-262 | NAMED HYPOTHESIS FIELD | estimate, err, runtime, fast : CappRuntimeShape runtime, err_tendsto_zero, accurate. Header 248-249: "No instance is claimed and the algorithm is not constructed" |
| capp_runtime_conditional, capp_accurate_conditional | 266-275 | CONDITIONAL THEOREM | Projections of named fields |
| ThrThrLowerHyp | 280-281 | NAMED HYPOTHESIS FIELD | transfer : CappRuntimeShape t -> NoThrThrSizeShape s. Header 277-279: "Named, not inhabited" |
| thrthr_lower_conditional, thrthr_combined_conditional | 284-296 | CONDITIONAL THEOREM | Hypothesis composition only; header 290-292: "it proves neither the algorithm nor the lower bound" |
| Tc0SeparationShape, Tc0OpenHyp | 315-320 | DEFINITION + NAMED HYPOTHESIS FIELD | Tc0OpenHyp has exactly one field openStatement : Tc0SeparationShape hasTc0 (320), i.e. not-forall hasTc0. Header 300-306: "No TC0 circuit class is defined here... no instance of this structure is claimed" |
| tc0_open_conditional | 323-325 | CONDITIONAL THEOREM | Projection of the openStatement field only. Answer to the room question: yes, openStatement only |
| bridgeTier and injectivity | 333-362 | DEFINITION + CONDITIONAL THEOREM | Tier mapping name only |
| SineNetWinWinHyp (addendum) | 448-455 | NAMED HYPOTHESIS FIELD | winwin : lowerShape or fastShape over abstract Props; header 419-422: neither disjunct formalized or claimed |

### lean/FrontierTC0Shadow.lean

| Item | Lines | Class | Exact held content |
|---|---|---|---|
| Tc0RuntimeShape, NoTc0Shape | 37-44 | DEFINITION (shadow shapes) | Real-exponent shadow mirroring CappRuntimeShape; negated separation shape over abstract hasTc0 |
| Tc0EstimatorHyp | 53-60 | NAMED HYPOTHESIS FIELD | estimate, err, runtime, fast, err_tendsto_zero, accurate over abstract Circ/inputLen/acceptProb. Header 48-52: "The depth-d acceptProb definition itself is a slot parameter here, not modelled. No instance claimed" |
| tc0_estimate_accurate_conditional, tc0_estimate_runtime_conditional | 63-72 | CONDITIONAL THEOREM | Projections only |
| Tc0TransferHyp | 78-79 | NAMED HYPOTHESIS FIELD | transfer : Tc0RuntimeShape t -> NoTc0Shape hasTc0. Header 74-77: "The diagonalization content is carried by this field" |
| tc0_slot_conditional | 84-88 | CONDITIONAL THEOREM | Estimator + transfer give NoTc0Shape. Header 81-83: "Hypothesis composition only; proves neither the estimator nor the separation" |
| MissingLemma_ExplicitRestrictionFamilyHyp (C1) | 102-109 | NAMED HYPOTHESIS FIELD | avgProb accurate to err at Tc0RuntimeShape cost; randomized form deliberately absent (99-100) |
| MissingLemma_MidWireRestrictionHyp (C2) | 123-131 | NAMED HYPOTHESIS FIELD | restrict to CircPrev with accurate estimatePrev; weighting is part of the named missing step (118-122) |
| MissingLemma_MiddleDecorrelationHyp (C8) | 148-155 | NAMED HYPOTHESIS FIELD | acceptProbPrev (toPrev C) accurate for original acceptProb; header 142-147 names it the decorrelation step to be discharged separately |
| MissingLemma_SumConstraintCountHyp (C3) | 170-177 | NAMED HYPOTHESIS FIELD | countEst accurate for abstract sumCount at Tc0RuntimeShape cost |
| MissingLemma_WeightBoundHyp (C4) | 191-193 | NAMED HYPOTHESIS FIELD | bound : W C <= (inputLen C)^k over abstract W; header 186-190: no such field exists in the sister datatype (weight bit-length not modelled) |
| MissingLemma_RealThrApproxHyp (C5) | 208-215 | NAMED HYPOTHESIS FIELD | approxProb accurate to err; header 201-207: rate relation to c is part of the named step; "No opened source states this for THR gates" |
| Six projection theorems | 112-222 | CONDITIONAL THEOREM | One projection per MissingLemma field |

### papers/loop_frontierb3b_01.md provenance table (lines 181-198)

EXTRACTED TEXT grades held at that room: Abstract SEARCH-TEXT-OPENED (183); Thm 1.1 SEARCH-TEXT-OPENED complete (184); Thm 1.2 SEARCH-TEXT-OPENED complete (185); Def 3.5 SEARCH-TEXT-OPENED complete (186); Def 3.6 SEARCH-TEXT-OPENED head only, continuation NOT extracted (187); Lemma 3.8 SEARCH-TEXT-OPENED head + tail join (188); Lemma 5.3 SEARCH-TEXT-OPENED head only truncated (189); Thm 5.2 and Thm 5.4 full statements NOT extracted (190, only Cor 5.5 combining line opened); Cor 5.5 complete (191); Thm 6.1 statement head only truncated at CAPPo(1) (192); Thm 6.1 proof structure fragments per part (193); Cor 6.2 complete (194); ACM direct fetch FETCH-FAILED (195); ECCC direct fetch FETCH-FAILED prior rooms, maintenance page (196); SYM-THR variants beyond quoted sentences USER-SUPPLIED-only remainder (197); faithful paper circuit model USER-SUPPLIED-only / not bound (198).

Inventory verdict on the user belief "we already had this stuff": partly exact. Held: faithful-shaped conditional skeletons for Tier B (per-eps field in FrontierB3bShadow, existential field in FrontierTierShadow), a Tier C slot with estimator plus transfer fields over abstract parameters, six named MissingLemma fields, and extracted text for Thm 1.1, Thm 1.2, Def 3.5, Lemma 3.8 head+tail, Cor 5.5, Cor 6.2. Not held: any faithful circuit definition (size measure, weight bit-length, fan-in, encoding), any inhabited algorithm hypothesis, any discharge of any transfer field, the Tier B text tails listed in the table, and any depth>=3 (TC0 beyond depth 2) algorithm statement with a circuit class attached. The next section names each gap exactly.

## (ii) GAP LIST (per needed item, held vs needed)

- G1 Text tail, Def 3.6 (CAPP definition continuation). Held: head only, loop_frontierb3b_01.md:109-112,187. Needed: full definition including the 0<delta<1 parameter and additive error clause.
- G2 Text tail, Thm 5.2 full statement. Held: not extracted, loop_frontierb3b_01.md:131-132,190. Needed: full statement (algorithm, inputs, output collection, degree, correctness probability).
- G3 Text tail, Thm 5.4 full statement. Held: not extracted, loop_frontierb3b_01.md:131-132,190; only the Cor 5.5 combining line (129) held. Needed: full statement (deterministic algorithm class, error, runtime).
- G4 Text tail, Lemma 5.3 tail. Held: head only, loop_frontierb3b_01.md:128,189. Needed: input circuit shape, partition, output clause.
- G5 Text tail, Thm 6.1 statement runtime tail and proof tail. Held: statement head truncated at CAPPo(1), proof in 3 fragments, loop_frontierb3b_01.md:135-142,192-193. Needed: runtime bound, the eps/2 remark, and the proof derivation after the three-part skeleton (transform to C*, reduction list, averaging step closings).
- G6 Faithful definitions. Held: minimal datatypes with size measure, weight bit-length, fan-in explicitly not modelled (FrontierB3bShadow.lean:55-59,163-168; FrontierTierShadow.lean:140-145; FrontierTC0Shadow.lean:186-190,201-207). Needed: a faithful THR-THR (and SYM-THR, and depth-d TC0) circuit definition matching the paper model: real or integer weights and thresholds as the paper uses them (see world item W2 footnote quote), gate count and wire count, encoding, and the O(n^(2.5-eps)) size gate attached to the estimator hypothesis.
- G7 Algorithm formalization (inhabited CAPP/SAT/#SAT). Held: named fields only, zero instances (FrontierB3bShadow.lean:172,220-221; FrontierTierShadow.lean:248-249; FrontierTC0Shadow.lean:29,52). Needed: an inhabited hypothesis or a proved existential decider/estimator statement at Tier B or TC0 grade, in the repo or in an opened external formalization.
- G8 TC0 discovery beyond depth 2. Held: abstract slot only (FrontierTC0Shadow.lean:53-88), Tc0OpenHyp.openStatement only (FrontierTierShadow.lean:319-320), six MissingLemma fields. Needed: any opened result giving a nontrivial CAPP/SAT/#SAT algorithm for depth>=3 threshold circuits or full TC0, or a conditional transfer theorem with a concrete circuit class and encoding attached (not abstract Circ parameters).

## (iii) WORLD FINDINGS (opened sources only; provenance per quote)

Provenance grades used here: SEARCH-TEXT-OPENED (websearch returned body text from the indexed source this room), SEARCH-TEXT (snippet grade only, not relied on for any verdict), DIRECT-FETCH-FAILED (recorded). This room's direct fetch of https://eccc.weizmann.ac.il/report/2026/167/ returned the institute maintenance page ("Our website is temporarily unavailable"), same failure class as prior rooms; no direct-fetch claim is made for any ECCC quote below, all are SEARCH-TEXT-OPENED via websearch body returns from the indexed ECCC download text.

### W1. Post-STOC26 follow-ups and depth>=3 / TC0-tier results

Search scope for the negative part of W1, stated exactly: websearch queries this room on (a) Chen Tal Wang STOC 2026 THR THR CAPP, (b) arXiv/ECCC 2026 depth-3 threshold circuits THR THR THR CAPP SAT, (c) site:eccc.weizmann.ac.il 2026 threshold circuits CAPP TC0, (d) Lijie Chen homepage and ECCC author pages for Chen and Wang, (e) "Improved Bounds for Depth-Two Threshold Circuits Computing Andreev" 2026. Sources actually returned and opened in those passes: ECCC TR26-039 and TR26-167 download text, ACM STOC26 PDF text, Semantic Scholar page, devnag.com research page, ECCC author pages for Lijie Chen and Yichuan Wang, ar5iv arXiv 1809.05932 (#SAT for small constant-depth PTF circuits, 2018, pre-STOC26 background only). No arXiv listing, ECCC 2026 report, or author-page item beyond the ones quoted below was returned for a depth>=3 CAPP/SAT/#SAT algorithm improvement, a depth-3 THR algorithm, or a TC0-tier algorithm past depth 2.

Found, post-STOC26, depth-2 only (SEARCH-TEXT-OPENED):

(a) Dev Nag, "Almost-Everywhere Near-Cubic Wire Lower Bounds for SYMTHR and THRTHR", ECCC TR26-167, first version August 17, 2026, Version 2 September 15, 2026, Version 3 October 16, 2026 per the author page. Quote: "For every fixed c > 0, there is one language Fc and positive constants bS,c and bT,c such that, at every sufficiently large input length n, no SYMTHR circuit with at most bS,cn3/log10 n wires and no THRTHR circuit with at most bT,cn3/log12 n wires has agreement at least 1/2 +n-c with (Fc)n. The same language works for both classes, and the gates may have arbitrary real weights." And: "The main algorithmic contribution is a deterministic circuit-acceptance-probability problem (CAPP) algorithm for a conjunction of at most four input circuits; we abbreviate this task by AND<=4-CAPP." And on formalization: "Separately, Theorem 2.5 (the fixed-advantage bound) has been formally verified in Lean 4 from nine quoted statements of the cited results" and "the formalization required no changes to its proof". The author page adds, for the companion gate paper (Version 3, October 2026): "This paper raises the gate exponent for these SYMTHR circuits from Chen-Tal-Wang's 5/2 - eps to 3, up to logarithmic factors" and "Formal proof: Theorem 2.5, the fixed-advantage result, proved in Lean from nine published statements. The inverse-polynomial-correlation headline (Theorem 2.3) is not formalized." Cited here only as attributed external statements; the wire/gate measures and almost-everywhere correlation form differ from the repo shadow shapes, and no depth>=3 claim appears.

(b) Christian Reitwiessner, "Improved Bounds for Depth-Two Threshold Circuits Computing Andreev's Function", ECCC TR26-330, November 2026. Quote: "All numbered results are formalized in Lean; the asymptotic consequences are derived from explicit bounds in the parameters." And: "for agreement on a 1/2 + eps fraction of inputs, matching bounds of eps2n3/2 gates up to polylogarithmic factors". This is an explicit-function (Andreev, in P) depth-2 result, not an E^NP algorithmic-method CAPP result and not depth>=3; recorded to close the "any 2026 follow-up" question for this search pass, not as a Tier B algorithm.

(c) Author-page scope check: the ECCC author page for Lijie Chen returned TR26-039 (14th March 2026) as the threshold-circuit item and TR26-015 (probabilistic polynomial-time reasoning, unrelated); the ECCC author page for Yichuan Wang returned TR26-039 only. No follow-up threshold-circuit report by Chen, Tal, or Wang returned in this pass. Tal's author page was not separately opened this room; scope limit recorded.

Negative finding for (a) of the task, scoped: no such result found in the sources and queries listed above for a CAPP/SAT/#SAT algorithm for depth>=3 threshold circuits, for full TC0, for an exponent beyond 2.5 at depth 2 in the worst-case gate measure via the algorithmic method by the STOC26 authors, or for SYM-THR beyond the sentences already quoted in loop_frontierb3b_01.md, other than the Nag depth-2 wire/gate follow-up quoted in (a). Pre-STOC26 background returned and not counted as new: arXiv:1809.05932 "A #SAT Algorithm for Small Constant-Depth Circuits with PTF gates" (2018) for small constant-depth TC0, and the older quantified derandomization line for TC0 with restricted wire counts (ECCC TR17-145, TR18-199), both predate and are outside the post-STOC26 question.

### W2. Tier B text completion (Chen-Tal-Wang, STOC26 / ECCC TR26-039, 2026-03-14)

All quotes SEARCH-TEXT-OPENED this room from the indexed ECCC download text (eccc.weizmann.ac.il/report/2026/039/download), with one ACM text-layer cross-check noted. Superscript flattening in returns is preserved where flagged.

Def 3.6 tail (closes G1): "Definition 3.6. (CAPP) For any circuit class A (with binary output) and a real number 0 < delta < 1, A-CAPPdelta is the following problem: given an A-circuit C on n input bits, we need to estimate Prx~{0,1}n[C(x) = 1] with additive error <= delta."

Thm 5.2 full statement (closes G2): "Theorem 5.2. There is a deterministic O(2n-n^{eps/30}) time algorithm that, given a collection of m = O(n^{2.5-eps}) linear threshold gates C = {Ti : {0,1}n -> {0,1}}i in [m] and a partition I in (binom{n}{n^{eps/10}}), outputs a collection of multi-output polynomials {Pr,a in (F2[x1,...,xm])^{m+1}} of degree n^{1-eps/6}, and outputs for each pair (z, r), a choice a(z, r), such that: for any z such that Columnz(I) is C-good, Prs,r~[2^{n^{eps/100}}], x~Columnz(I) [1hotSUM(C(x)) = Pr,a(z,r)(C(x))] >= 1 - 1/2^{n^{eps/500}}." Flattening flag: the return renders the partition size with a dropped superscript in one rendering ("binom{n}{eps/10}") and with n^{eps/10} in the Lemma 5.3 return; the exponent placement is as returned, not silently repaired.

Lemma 5.3 tail (closes G4): "Lemma 5.3. There is a deterministic O(2n-neps/50) time algorithm that, given an n-input POLYF2[n1-eps/8]THR circuit C with at most poly(n) different THR gates at the bottom, and a partition I in binom{[n]}{n^{eps/10}}, outputs Prx in Columnz(I)[C(x) = 1] for each z in {0,1}[n]I." (Set-difference superscript flattened in return.)

Thm 5.4 full statement (closes G3): "Theorem 5.4. There is a deterministic algorithm for XOR2SYMO(n2.5-eps)THR-CAPPo(1) that runs in O(2n-neps/100) time." Cross-check flag: the ACM text-layer return renders this as "CAPP_{O(1)}" where the ECCC return renders "CAPPo(1)"; the ECCC rendering matches the Thm 5.4 proof tail also returned this room ("Equations (10) and (11) give that |p-tilde - p| <= o(1), which satisfies the requirement."), so the o(1) reading is the one recorded here and the ACM O(1) glyph is flagged as a text-layer flattening of the subscript o, not a content conflict.

Thm 6.1 statement tail (closes the statement half of G5): "Theorem 6.1. There is a deterministic algorithm for XOR2THRO(n2.5-2eps)THR-CAPPo(1) that runs in O(2n-n^{eps/100}) time. (Remark: To prove Theorem 1.2 with parameter eps, it suffices to prove Theorem 6.1 with parameter eps/2; we use 2eps in Theorem 6.1 for better readability.)" Same ACM/ECCC o(1) versus O(1) flattening flag as Thm 5.4.

Thm 6.1 proof tail (partial; does not close G5): opened this room, in order: "Proof. Let C be the XOR2THRO(n2.5-2eps)THR circuit." then a transform step ending "...circuit C*, where crucially each POLYF2[O(1)] gate has only O(1) many different 1hotSUM", then "2. We reduce CAPPo(1) on C* to (some variant of) CAPPo(1) on POLYF2[O(1)]1hotSUMTHR circuits C1*, ..., CN*.", then "3. Similarly to Theorem 5.4, we present a deterministic O(2n-n^{eps}/100)-time algorithm that outputs, for any k in [N] and each good column z, an estimate pk(z) that is 1/n^{omega(1)} close to Prx~Columnz(I)[Ck*(x) = 1]. Finally, taking the average over pk(z) for good columns z would give us the desired Prx~{0,1}n[Ck*(x) = 1] up to additive error o(1)." Still missing exactly: the body of step 1 (construction of C* and the SUM-to-1hotSUM transform invocation), the derivation inside step 2 (how the variant CAPPo(1) problems and the list C1*..CN* are produced, including N), and the closing error accounting after the averaging sentence (no equation numbers or final square-qed marker returned). The Thm 5.4 proof, by contrast, was returned complete this room including equations (7) to (11) and the closing line quoted above; that completeness is recorded for Thm 5.4 only.

Faithful-definition witness (for G6, partial): footnote text returned this room from the ACM layer: "A function f : {0,1}n -> {0,1} is a linear threshold function (LTF) if there are weights w1,...,wn, t in R such that f(x) = 1 if and only if sum wi xi >= t" and "Given an input circuit C : {0,1}n: the SAT problem asks whether there is a satisfying input x in {0,1}n that makes C(x) = 1; the CAPP problem asks to estimate Prx~{0,1}n[C(x) = 1] within an additive error eps." Note: real weights in the paper's LTF definition, whereas both repo datatypes use integer weights (FrontierB3bShadow.lean:63-64, FrontierTierShadow.lean:149-150). This is a concrete held-versus-needed mismatch for G6, now named from opened text.

### W3. Existing Lean formalization efforts (cslib-frontier clone, commit 4e305867)

Clone grep this room over CslibFrontier/Computability/Circuit (rg, patterns ThrThr, CAPP, acceptProb, TC0, exists decider/SAT, #SAT). Findings, with exact signatures:

(a) Tier A decision decider (already inventoried in FrontierTierShadow.lean:23-58, re-confirmed present): exists_accThrSAT_decider in SymAnd/ACC0/ThrSAT.lean, decision SAT for ACC0THR only; the clone's own note that the counting (#SAT) form remains open is recorded at FrontierTierShadow.lean:41-44. No CAPP endpoint in the SymAnd/ACC0 files returned beyond this decider.

(b) Depth-d CAPP/SAT hypothesis definitions plus exact transfer theorems, WeightedThreshold/HofmeisterCompiler.lean (all SEARCH-OPENED by direct file read this room): circuitAcceptProb defined at lines 136-139 as rational satCount over 2^n; HasSuperpolyMajDepthSATDecider (143-153) and HasSuperpolyIntThrDepthSATDecider (157-167) are Prop-valued hypothesis definitions with ComputableInOWithOutput and superpolynomial-savings runtime bounds; HasMajDepthCAPP (269-279) and HasIntThrDepthCAPP (283-293) are the analogous CAPP hypothesis definitions, with accuracy clause "|approxCAPP c - circuitAcceptProb ... c| <= eps c.fst" over depth-bounded encodings. Proved theorems: exists_intThrDepthSAT_of_majDepthSuccSAT (244-265) and exists_intThrDepthCAPP_of_majDepthSuccCAPP (299-301, conclusion HasIntThrDepthCAPP d eps from HasMajDepthCAPP (d+1) eps): these are transfers between hypotheses (Hofmeister weight reduction, depth +1), not inhabited algorithms. Grep found no inhabitant of HasMajDepthCAPP or HasIntThrDepthCAPP at depth >= 1 other than the depth-0 non-vacuity examples noted in that file (lines 598-627, 811-813: exact eps=0 depth-0 witnesses). Grade: DEFINITION of faithful hypothesis shapes (concrete Circuit type, encoding, ComputableInOWithOutput) plus CONDITIONAL THEOREM transfers; the algorithm hypotheses themselves remain open in the clone.

(c) TC0SATBridge.lean conditional separations (direct file read this room, lines 498-617): exists_mem_NEXP_notMem_TC0_of_extMajSAT (505-518) and exists_mem_ENP_notMem_TC0_of_extMajSAT (524-569), each assuming "for all d, HasSuperpolyMajDepthSATDecider d" and concluding a language in NEXP (resp. ENP) outside TC0; corollaries exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT (601-605) and exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT (613-617) from the IntThreshold analogue. Docstrings state verbatim "which remains open" and "No unconditional TC0 separation is claimed" (502-504, 521-523). Grade: CONDITIONAL THEOREM with faithful TC0 circuit class attached (the bridge the repo slot lacks), hypothesis uninhabited.

(d) SparseDepthTwoSharpSAT/Extraction.lean (direct file read, lines 24-41): "Layer 1 of the sparse depth-2 threshold #SAT pipeline, supporting subsequent variable-partitioning and dominance-counting layers", with extractSparseForm and polytime certificates for depth<=2 integer-threshold circuits. No subsequent-layer endpoint (no CAPP/#SAT decider theorem) exists in that directory this room: the directory contains only Extraction.lean (file list returned by rg --files). Grade: DEFINITION plus proved structural lemmas for a depth-2 normal form; algorithm endpoint NOT-FOUND in clone at 4e305867, with grep evidence: rg pattern "theorem exists_.*(CAPP|SAT|Sharp)" over WeightedThreshold returned only the HofmeisterCompiler transfers and TC0SATBridge conditionals listed above.

(e) Depth hierarchy and weight reduction: GoldmannHastadRazborov.lean (constDepth_weightedThreshold_eq_TC0, iUnion_majDepth_eq_TC0 per grep lines 1142-1159) gives faithful TC0 class equalities in the clone. Recorded as definition-grade support for G6/G8 binding, not as an algorithm.

(f) TauCeti / Mathlib: no directory named TauCeti exists under C:\Users\Admin\Desktop\decode (directory listing taken this room). Mathlib grep over PvNP-Lean .lake/packages/mathlib/Mathlib was launched this room and completed after the first commit of this record (background shell return): exit 2 with no hit lines, and a follow-up check showed .lake/packages/mathlib does not exist in PvNP-Lean (no .lake directory in either PvNP-Lean or the cslib-frontier-latest clone root checked), so exit 2 is a path error (os error 3 class), not a no-match result. Grade: NOT-CHECKED (Mathlib source not materialized locally), not NOT-FOUND; no Mathlib CAPP/threshold-decider hit is claimed either way. Any future room with a materialized Mathlib tree should rerun: rg -i "CAPP|ThrThr" over .lake/packages/mathlib/Mathlib.

(g) External Lean effort outside the clone: Nag TR26-167 Theorem 2.5 (W1a) is a Lean formalization from nine quoted published statements, with the headline Theorem 2.3 explicitly not formalized. That is a formalized conditional derivation at depth 2 in the wire measure, not an inhabited CAPP algorithm and not depth>=3.

### W4. Williams-method variants for TC0 (conditional shapes, opened quotes)

All quotes SEARCH-TEXT-OPENED this room; all are conditional shapes (algorithm hypothesis implies lower bound), none is an unconditional TC0 result, and none supplies a depth>=3 algorithm.

(a) Bathie-Williams / Williams CCC2019 depth-d extension (LIPIcs CCC 2019, "Stronger Connections Between Circuit Analysis and Circuit Lower Bounds, via PCPs of Proximity", R. Ryan Williams): "Theorem 9. There is an absolute constant delta > 0, such that for any constant d, if CAPP for poly(n)-size LTd circuits with error delta can be solved in 2n/nomega(1) time, then NEXP is not subset of LTd. The same is true with SAT in place of CAPP." And Theorem 8 is the depth-2 case for THRTHR with the same runtime shape. This is the general-depth conditional transfer the repo Tc0TransferHyp shadows abstractly.

(b) Santhanam-Williams, "On Uniformity and Circuit Lower Bounds" (journal version returned this room): "Theorem 1.5 Suppose for all k, there is an O(2n/nk)time deterministic algorithm for solving DERANDOMIZE-TC0 on all TC0circuits of n inputs, nk size, and depth k. Then NEXPnotsubset TC0/poly." Plus the gloss: "2n-omega(log n)time algorithms for approximating the acceptance probability of a given circuit to within 1/10 is already enough to yield NEXPnotsubset P/poly." Conditional derandomization variant at full TC0 grade; hypothesis open.

(c) Murray-Williams STOC2018 easy-witness strengthening (ACM return this room): "algorithms for approximately counting satisfying assignments to given circuits which improve over exhaustive search can imply circuit lower bounds for functions in NQP or even NP", applied there to ACCTHR. This strengthens the target class in the transfer (NEXP down to NQP/NP) at the ACCTHR tier; no TC0-depth>=3 algorithm is supplied by it.

(d) Williams talk slides (simons.berkeley.edu / semanticscholar PDF returns this room): "2n/nomega(1)-time CAPP algorithm for TCd => NEXPnotsubset TCd. TCd: depth-d, poly-size, linear threshold circuits". Slide-grade restatement of (a); recorded as SEARCH-TEXT corroboration only, not relied on for any verdict alone.

(e) Chen-Tal-Wang Lemma 3.8 placement (for contrast at depth 2): the proof-sketch quote returned this room states the two requirements "(i) nalpha-size THRTHR can compute parity (which is true for alpha >= 1) and (ii) a CAPP algorithm for Onalpha-size OR3THRTHR", relaxed to XOR2 via the 2-query PCPP. This is the exact place where a depth>=3 analogue would need its own parity/PCPP inputs; no such analogue was returned this room.

## (iv) VERDICTS PER GAP (never averaged across domains)

Domain A, TC0-tier algorithms beyond depth 2 (task item a): STILL-OPEN. No opened post-STOC26 result gives a nontrivial CAPP/SAT/#SAT algorithm for depth>=3 threshold circuits or full TC0 (W1 negative finding, scope stated). Exact missing object: a proved or published existential algorithm statement for depth-d TC0 (some d>=3) with concrete circuit class, encoding, error, and nontrivial runtime, of the shape HasIntThrDepthCAPP d eps or HasSuperpolyIntThrDepthSATDecider d with an inhabitant, in literature or in the clone.

Domain B, Tier B text (task item b): CLOSED-BY-RESEARCH for the statement tails G1-G4 and the Thm 6.1 statement tail, by the SEARCH-TEXT-OPENED quotes in W2 (Def 3.6, Thm 5.2, Lemma 5.3, Thm 5.4, Thm 6.1 statement). STILL-OPEN for the Thm 6.1 proof body after the three-part skeleton: exact missing object is the step-1 construction of C* (transform invocation), the step-2 derivation producing C1*..CN* and the bound on N, and the closing error accounting. Note the o(1) versus O(1) text-layer discrepancy recorded in W2; the ECCC reading governs.

Domain C, faithful definitions (G6): STILL-OPEN in repo. YARDSTICK NOW IN HAND from the clone (W3b, W3c, W3e): circuitAcceptProb, HasMajDepthCAPP/HasIntThrDepthCAPP, HasSuperpolyIntThrDepthSATDecider, and TC0 class equalities give faithful shapes with encodings and ComputableInOWithOutput. Missing object in repo: a binding of the repo slots to those clone definitions (or an equivalent faithful definition with real weights per W2 footnote, gate/wire size measures, and the O(n2.5-eps) size gate), replacing the integer-weight minimal datatypes. The integer-versus-real weight mismatch (W2) is part of this gap.

Domain D, algorithm formalization (G7): STILL-OPEN as an inhabited algorithm at Tier B/TC0 grade. Partial closures by research, stated without averaging into Domain A: (1) clone conditional transfers exist as proved Lean theorems between faithful hypotheses (W3b, W3c), so the transfer shape G8-side "conditional theorem with concrete class" is CLOSED-BY-RESEARCH at the level of the clone statements (hypotheses explicitly uninhabited there); (2) Nag's Lean formalization of a fixed-advantage depth-2 wire bound from nine quoted statements (W1a) is an external conditional formalization, headline theorem not formalized. Exact missing object: any inhabitant of HasIntThrDepthCAPP d eps (eps=o(1) or eps=0) for d>=2, or of the repo CappThrThr12Hyp fields, or a clone SparseDepthTwoSharpSAT endpoint beyond Layer 1.

Domain E, Williams variants for TC0 (task item 4): CLOSED-BY-RESEARCH as conditional shapes (W4a Theorem 9 depth-d, W4b Theorem 1.5 derandomization, W4c easy-witness target strengthening). None discharges Tc0TransferHyp in repo form, because the repo shape is over abstract Circ/hasTc0 parameters (FrontierTC0Shadow.lean:53-79) while the opened shapes attach concrete classes (LTd, TC0/poly, DERANDOMIZE-TC0). Binding those is Domain C/D work, not new mathematics needed from literature.

Per-gap verdict summary (no cross-domain average): G1 CLOSED-BY-RESEARCH (W2 quote). G2 CLOSED-BY-RESEARCH (W2 quote, flattening flagged). G3 CLOSED-BY-RESEARCH (W2 quote). G4 CLOSED-BY-RESEARCH (W2 quote). G5 statement CLOSED-BY-RESEARCH (W2 quote); proof body STILL-OPEN (missing objects named in W2). G6 STILL-OPEN (yardstick in hand at W3b/W3e; repo binding missing; integer-vs-real weight mismatch named). G7 STILL-OPEN (no inhabitant anywhere opened; Nag conditional formalization is depth-2 wire measure only, W1a). G8 STILL-OPEN for any depth>=3 algorithm; CLOSED-BY-RESEARCH for the existence of faithful conditional transfer theorems in the clone (W3c) and in literature (W4a, W4b), hypotheses uninhabited in both.

## DOPPLER FIELDS

B3b term (Tier B text completion plus faithful binding):
- N_before (at start of this room, per loop_frontierb3b_01.md Doppler): 2 (transfer discharge as named field; statement-completion residue plus faithful-model binding counted as one residue term).
- This room: statement-completion subterm closed by W2 quotes (Def 3.6, Thm 5.2, Lemma 5.3, Thm 5.4, Thm 6.1 statement); Thm 6.1 proof body remains a named residue inside the text term.
- N_after: 2 (transfer discharge as named field; faithful-model binding, now separated from text completion, plus the Thm 6.1 proof-body residue counted with the transfer term as named fields to discharge).
- net shift: 2 to 2 (net 0 terms; one subterm closed, one residue term split into two named residues; shift recorded honestly as 0, not as progress in term count).
- depth: search-text depth 1 (indexed body text via websearch; direct ECCC fetch FAILED this room, maintenance page; no PDF page opened).
- error_named: yes. (a) Superscript/subscript flattening in returns, including the partition-size glyph in Thm 5.2 and the o(1) versus O(1) rendering for Thm 5.4/6.1 between ACM and ECCC text layers. (b) Thm 6.1 proof body steps 1-2 derivation and closing accounting not returned. (c) Nag version numbering differs across returns (TR26-167 v1 Aug 17, v2 Sep 15, v3 Oct 16, 2026 per author page; gate companion v3 Oct 2026); quotes are attributed to the returned version text. (d) Mathlib grep NOT-CHECKED: .lake/packages/mathlib absent locally, background grep exit 2 is path error, not no-match (W3f, amended post-commit).

B3c term (TC0 discovery beyond depth 2):
- N_before (at start of this room, scope of this room): 3 (discovery of any depth>=3 algorithm; faithful TC0 definitions; transfer diagonalization binding).
- This room: discovery narrowed to a scoped negative (W1) plus named conditional shapes in literature and clone (W4a, W4b, W3c); definitions yardstick located in clone (W3b, W3e); no term closed.
- N_after: 3 (same three terms, each now with a named missing object in Domains A, C, D).
- net shift: 3 to 3 (net 0; reclassification only, from unnamed absence to named missing objects; rate-zero on closure, nonzero on naming).
- depth: search-text depth 1 for literature (same channel limits as B3b); direct file-read grade for clone holdings (W3a-W3e).
- error_named: yes. (a) Negative finding scoped to the queries and sources listed in W1; Tal author page not separately opened. (b) arXiv coverage was via search returns, not a direct arXiv listing sweep. (c) Tc0EstimatorHyp and MissingLemma fields remain abstract-parameter shapes; no literature quote above is claimed to inhabit them.

## RESIDUES (named, not claimed)

1. Thm 6.1 proof body (step 1 construction of C*, step 2 derivation and N bound, closing error accounting): exact missing object named in Domain B. Remedy if needed: one more targeted extraction pass or a direct PDF page read in a future room authorized for fetch.
2. Faithful definition binding in repo (real-weight LTF per W2 footnote, size/wire measures, encoding, O(n2.5-eps) size gate on the estimator): clone yardstick at W3b/W3e. This is a Lean-room task, out of scope here (records only, no Lean edits this room).
3. Inhabited depth>=2 CAPP hypothesis (repo or clone): missing everywhere opened (Domain D). Nag conditional formalization (W1a) is the nearest external artefact and is depth-2, wire-measure, nine-statement-conditional.
4. Mathlib/TauCeti check: NOT-CHECKED (W3f): no TauCeti directory under decode root; Mathlib source not materialized in PvNP-Lean or the clone (no .lake/packages/mathlib), background grep exit 2 = path error. Rerun command recorded in W3f for a room with a materialized tree.
5. SYM-THR standalone formalization: still only the quoted sentences and the clone Adjacent definitions; no separate SYM size shadow in repo (FrontierB3bShadow.lean:45-46 records the same convention).
