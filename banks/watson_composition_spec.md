# THE COMPOSITION SPECIFICATION PASS
## The input-oblivious O2P hard truth table -> the input-dependent, NP-verifiable antichecker set A

MODE: grounded. One well-formed question this loop. Document pass: ZERO builds, ZERO fresh compute, ZERO external fetches (the record's banked citations are the anchors). Lane: the TRANSFER lane only. The demand lane (the corridor's T7/PT rows) is a DIFFERENT LANE and appears nowhere below except in the lane-separation clause; the TF-3 carry discipline was checked and does NOT bind (this summary does not carry the tri-fold). The no-claim check ran on this row itself: no P=NP or P!=NP inference anywhere; the four gates are PREMISES priced per gate, never asserted.

SCOPE of every row: banked transfer-lane bytes + the record's banked literature rows, read as banked. A SPECIFICATION IS NOT A CLAIM: the specification states what a construction WOULD have to establish, at what price, never that it holds or fails.

---

## 1. QUESTION (in effect terms)

Does the banked material suffice to SPECIFY, step by step with prices, the single uncensused composition: turn the input-oblivious O2P hard truth table into an input-dependent, NP-verifiable antichecker set A whose advice complexity ell realizes the ell^(1-o(1)) gap, with the bridge's S^1_2/EF proof obligation named? And what falsifier would kill the route before any detail commits?

Outcome stakes: if the specification resolves into named priced steps, the composition moves from UNCENSUSED to SPECIFIED-WITH-PRICES and the next loop has a priced target. If it hits a named barrier mid-lift, the route is DEAD at that step. If a step's form is not derivable from the banked rows, the stall is named and that step is the next session's question.

## 2. SEARCHED (first, per A3)

The record's closure searched. The composition row verbatim (record :1000-1005):

> What is MISSING is the composition: turn the input-oblivious O2P hard truth table
> into an INPUT-DEPENDENT, NP-verifiable antichecker set A whose advice complexity
> ell realizes the ell^{1-o(1)} gap, and prove the bridge in S^1_2/EF. That single
> composition is the entire remaining search. Note: GJK found WE for NP iff a
> half-Levin reduction from NP to computational-gap learning -- the half-Levin
> route withholds witness extraction, so the antichecker must supply it.
> Everything else is pruned or conditional. Shape, not atom; ground decides.

The banked rows consumed, each quoted or numbered exactly:

- R1. THE O2P CONSTRUCTION (:994-995, :609-611, :1010-1017): "O2P construction: range avoidance on PTT gives explicit hard truth tables, but lands in P/poly because the witness is INPUT-OBLIVIOUS (S2P)." arXiv 2510.15268 Thm 1: explicit L_k in O2P outside SIZE[n^k]. And the exclusion: "O2P construction CANNOT supply Condition I ... They are not in E hard for SUBEXPONENTIAL circuits ... the composition's first link (input-oblivious hard truth table -> E-hard function) has NO known bridge. This is a NEW EXCLUSION: the 'lift O2P' line in the target is unexecutable as stated; it needs a separate breakthrough E lower bound."
- R2. THE Kra04 WIN-WIN CASE SPLIT (:1018-1021, :778-779, :1638-1639): "Condition I is 'given for free' in Pich-Santhanam's sense: if all functions in E can be approximated by subexponential circuits, P != NP follows directly [Kra04]. So a proof can case-split; the missing case still needs the E lower bound, but it need not be proved unconditionally first." Krajicek 2004: at least one of [E-computable 2^Omega(n)-hard function, NP != coNP, no p-optimal PPS] is true.
- R3. THE ANTICHECKER'S BANKED DEFINITION, Condition 2 of Efficient Adversaries, CCC 2026 (:1101-1105): "A subset of {0,1}^n, |A| poly(n), poly-size circuit F, poly-size EF-proof that a small circuit B solving SAT on A implies F(B) solves SAT on z. The set exists unconditionally (Lipton-Young); EF proving the transformation efficiently is the open part."
- R4. THE VERIFICATION COST FACE (:2066-2067): "Lipton-Young antichecker verification is Sigma_2^P, not NP; Pich 2022 leaves unconditional efficient antichecker generation open. No explicit NP-verifiable A."
- R5. THE CONDITIONAL NP-VERIFIABLE SHAPES (:2343-2349, :2386-2391): Lemma 27 of arXiv 1911.08297: "explicit NP-verifiable antichecker set A = {(y_i, f(y_i))} CONDITIONAL on NP subset of NC1; existence by counting." OPS Lemma 4.1 conditional on NP subset of P/poly. AH: worst-case refuted (locality barrier, RSW22 / Chen et al 2022); average-case AH PROVED unconditionally (Prop 27, magnification survey) (:1094-1098, :1628-1633).
- R6. THE ELL-GAP, REVISED (:952-955): "ECCC TR26-052 Revision 1 found a technical flaw in the original Lemma 5.10 and replaced the gap. Original: ell/polylog(ell) vs O(ell). REVISED: ell^{1-o(1)} vs O(ell), ell a sufficiently large CONSTANT." Advice complexity of sampling (Def 3.11 / Def C.1, :956-960): "D over {0,1}^n samplable with advice complexity ell if exists alpha:{0,1}^{2^{cn}} -> {0,1}^{<=ell} such that U(alpha(r);r,n) halts, Pr[=bot]<=1/4, and conditioned on non-bot is within statistical distance 2^{-2^n} of D. alpha need NOT be computable."
- R7. THE coAM BARRIER (:967-972): "any randomized poly-time PARAMETRIC-HONEST NONADAPTIVE reduction from a paddable language L to GapLearn[ell] at factor C*ell implies L in coAM. Almost all meta-complexity NP-hardness reductions are parametric-honest and nonadaptive, so this blocks the easy side of the gap. The paper explicitly suggests ADAPTIVE reductions (boosting) as the viable path around it." CMMSA (:961-966): NP-hard to approximate within ell^{1-o(1)}; the O(ell)-approx version in coAM; Section 6 reduces CMMSA to agnostic learning under small-advice distributions.
- R8. THE Pich-Santhanam/CCC 2026 CONDITIONAL EF THEOREMS (:1662-1667): Thm 3(2): "Suppose that there is a p-time function f such that for some n0, S^1_2 proves W^k_{n0}(f). If EF is not p-bounded, then SAT not in Circuit[n^k] for infinitely many n." Open problem 1 (:870-873): p-time witnessing f with w^k_n(f) p-size EF-provable; Corollary 1 gives NP not in SIZE[n^ell] for all ell. Feasible antichecker exists under OWF + E hard for subexp circuits (Lemma 2, :1024-1026). The hypothesis-drop barrier (:1032-1036): any GENERAL implication "proof-system lower bounds => superpoly Boolean lower bounds" implies NEXP not in P/poly unconditionally.
- R9. THE WEAK-THEORY LIMITS (:975-976): KO17: PV1 does not prove P subset SIZE[n^k] for any k (unconditional); Li-Oliveira unprovability in PV1/APC1.
- R10. THE ROUTE-EXHAUSTION ROW (:1037-1041): every route "either (a) a theorem with an unproved hypothesis, (b) excluded by a barrier, or (c) requires a breakthrough lower bound equal to or stronger than the target."
- R11. THE GHOST-NODE CORRECTION (:1668-1698, :1700-1740): the formal theory at the bridge is S^1_2, named and sourced; S^VP is a REMOVED transcription-error phantom ("S^VP removed -- suspected hand-off typo; no node, no boundary").
- R12. THE RUN 738 WITNESS LEAF (:22842, :23527, :23523): the terminal receipt's conjunction includes anticheckerImpliesExplicitA, "THE ONE CONJUNCT WITH NO TOY INSTANCE BANKED, per Run 738's park." The composition specified here IS the proof obligation behind that conjunct.
- R13. THE BARRIER-CUT ROWS (:1182-1242): relativization, natural proofs, algebrization, coAM/nonadaptive; "barriers remove routes inside the map and add no atom (Fig 8 :39)."
- R14. THE BOOSTING IMPORT ROWS (Run 2, :1889-1906): HN21 (Hirahara-Nanashima FOCS 2021, agnostic boosting, cubic hypothesis-size blowup) and GK23 (Goldberg-Kabanets CCC 2023) banked as machinery candidates; "No concrete adaptive reduction closing ell/polylog ell vs O(ell) was opened. Reverser: exhibit one evading Theorem 1.12/AGGM06 coAM barrier and the cubic blowup." (Gap since revised to ell^{1-o(1)}.)

SEARCHED verdict: the composition row is in the record and UNFOUND as a specification; its absence is itself a banked result (:1263: "The circle contains ONE uncrossed composition ... Named, not crossed"). No figure line is strained here; no re-census owed.

## 3. THE PRE-REGISTRATION (C2) - THE FALSIFIER STATED FIRST

THE FALSIFIER (the route-killing form, bound before any specification detail): a proof that the INPUT-OBLIVIOUS property of the O2P source cannot lift to an INPUT-DEPENDENT, NP-verifiable antichecker set realizing the ell^{1-o(1)} face, WITHOUT crossing a named barrier. A killing proof would have one of six shapes, and itself must respect the barrier classes it invokes:

- F-1 (the coAM face): a theorem that EVERY reduction realizing the ell^{1-o(1)} face from a P/poly-oblivious source must be parametric-honest and nonadaptive (or otherwise inside TR26-052's Theorem 1.12 coverage), forcing the hard language into coAM. Kills step S4. The falsifier's own validity condition: it must cover the ADAPTIVE/boosting forms, which are currently unpruned; a killing proof that only covers nonadaptive reductions proves nothing here (that is the banked barrier itself).
- F-2 (the naturality face): a proof that the composed predicate "small circuit B solves SAT on A" used by the lift is non-constructive or non-large in the RR94 sense FOR THE LIFT'S OWN USE. Kills step S3. Validity condition: RR94's barrier ranges over lower-bound predicates over a function population; A is a constructed poly-size set, so the killing proof must show the lift's predicate genuinely falls in RR94's scope, not merely resemble it.
- F-3 (the relativization face): an oracle world in which O2P hard truth tables exist (range avoidance relativizes, banked) yet no input-dependent NP-verifiable antichecker with the realized ell face exists: the lift is oracle-blocked, BGS-class. Kills S3/S4 jointly.
- F-4 (the algebrization face): a low-degree-extension oracle separating the lift's steps (Aaronson-Wigderson class). Kills S3/S4 jointly.
- F-5 (the hypothesis-drop face): a proof that the bridge cannot be stated with premises intact: for example that any poly-size EF proof of Condition 2's transformation already implies EF not p-bounded (self-defeat), or that the implication without premises is breakthrough-equivalent per the banked Pich-Santhanam Prop 1 (NEXP not in P/poly unconditionally). Kills step S5.
- F-6 (the advice face): a proof that the input-dependent A's NO-instance sampling distribution necessarily has advice complexity on the O(ell) (easy) face whenever its source is an oblivious hard table, so the ell^{1-o(1)} face is unrealizable from an oblivious source. Kills the ell-realization clause specifically.

FALSIFIER STANDING AT PRE-REGISTRATION: armed, NOT FIRED, NEGATIVE UNPRICED. No banked row asserts any of F-1..F-6. The banked coAM barrier covers ONLY the parametric-honest nonadaptive form; the adaptive route is banked as unpruned (:982-983). The route-exhaustion row is a SEARCHED result over named routes, not a proof of absence (Fig 8 :39). The specification below is refusable by exactly F-1..F-6.

BRANCH TABLE (frozen before adjudication):
- (a) RESOLVES: the lift's steps are enumerable from the banked rows, each with cost class, gate-dependence, barrier exposure and price named -> the composition moves from UNCENSUSED to SPECIFIED-WITH-PRICES.
- (b) BARRIER HIT: a step's structure requires a move the banked barrier cut excludes -> the route DEAD at the named step, the falsifier's landing (F-1..F-6 fire).
- (c) STALL: a step's form is not derivable from the banked rows -> the stall named, that step the next session's question.

## 4. THE SPECIFICATION (the lift's step list)

The lift has FIVE steps, ordered by dependency (Fig 3). Each row: input / output / guarantee carried / cost class / gate-dependence / barrier exposure / price. Prices are prices, never claims.

### S1. THE SOURCE OBJECT (banked, unconditional, R1)
- Input: the fixed parameter k (the polynomial degree).
- Mechanism: range avoidance on the prefix truth-table generator PTT (arXiv 2510.15268 Thm 1).
- Output: an explicit truth-table sequence f = {f_n}, f_n in O2P \ SIZE[n^k], generated by an FS2P algorithm.
- Guarantee carried: fixed-polynomial hardness, for the fixed k, against all circuits of size n^k, for all large n.
- The property the lift must remove: INPUT-OBLIVIOUSNESS. The generator's output depends only on (n, k); the witness selection is non-uniform (S2P provers) but independent of any SAT instance.
- Cost class: FS2P generation; the object sits in O2P subset P/poly.
- Gate-dependence: NONE. Unconditional; banked.
- Barrier exposure: range avoidance is RELATIVIZING (Vyas-Williams, banked). The step may serve as an existence source only; it must NOT be consumed inside the EF bridge.
- Price: zero new obligation (banked); the carried cost is the P/poly ceiling passed to S3.

### S2. THE CASE-SPLIT WRAPPER (banked, R2)
- Input: the Krajicek-2004 disjunction [E contains a function hard for subexponential circuits OR every E function is subexponentially approximable].
- Output: branch (i): Condition I holds as a HYPOTHESIS (gate G1 consumed conditionally); branch (ii): P != NP follows directly by Kra04 and the composition short-circuits to its own conclusion.
- Guarantee carried: the composition never PROVES Condition I; it needs only the disjunction, which is unconditional as a disjunction. The banked O2P->E exclusion (R1's NEW EXCLUSION) is thereby routed AROUND, not discharged: no step of this specification attempts the E lower bound.
- Cost class: theorem-level branch, unconditional as a disjunction.
- Gate-dependence: G1 consumed on branch (i) only, as a premise.
- Barrier exposure: none new; the win-win case split is the record's own banked instrument.
- Price: conditional; on branch (i) the composition carries G1's full price forward.

### S3. THE INPUT-DEPENDENTIZATION (the core uncensused move)
- Input: the O2P hard table f_n (S1), branch (i) of S2, and the banked Condition-2 shape (R3) with the banked NP-verifiable set shape A = {(y_i, f(y_i))} (R5).
- Output: an explicit, INPUT-DEPENDENT, NP-verifiable antichecker set A over the SAT domain: A subset of {0,1}^n, |A| poly(n); membership in A decidable in NP (the certification task: accept iff the candidate satisfies the antichecker relation); a poly-size transformation F such that "small circuit B solves SAT on A" implies "F(B) solves SAT on z", where the dependence on the SAT instance z is what input-dependent means. The half-Levin route withholds witness extraction, so A must supply it (R1's note).
- Guarantee carried: the antichecker property on A; NP-verifiability of membership (this is the DELTA over the Lipton-Young object, whose verification is Sigma_2^P, not NP, per R4).
- Cost class: the set's EXISTENCE is unconditional in the average-case sense (average-case AH proved, R5); its EXPLICIT NP-VERIFIABLE FORM is conditional everywhere it is banked (R5: conditional on NP subset of NC1; OPS Lemma 4.1 conditional on NP subset of P/poly). Every literature-sweep row in the record reports constructs_set_A = false except conditional nonuniform A.
- Gate-dependence: G3 (the feasible antichecker) consumed as the premise-price of this step. The composition does not prove G3; it runs conditional on it.
- Barrier exposure: the lift must travel the AVERAGE-CASE AH face (proved unconditionally), never the worst-case face (refuted by the locality barrier, banked). Naturality does not apply to A itself (A is small and constructed, not a lower-bound predicate over a population); the relativizing source (S1) must not leak into A's construction. Barrier classes to respect: relativization, natural proofs, algebrization (R13).
- Price: G3's full price. The step's named open object: the record's "explicit NP-verifiable antichecker" (the leaf's anticheckerImpliesExplicitA conjunct, R12).

### S4. THE ELL-GAP REALIZATION (the demand face)
- Input: the input-dependent set A of S3, recast as a NO-instance family for a GapLearn-type agnostic-learning problem under small-advice distributions (the banked CMMSA reduction chain, R7).
- Output: an ADAPTIVE (boosting-form) reduction realizing the ell^{1-o(1)} face for the A-family: the hard language L reduces to GapLearn[ell] at factor ell^{1-o(1)}, placing A's hardness on the demand side of the Pessiland gap (NP-hard on average), not the easy coAM side.
- Guarantee carried: the A-family's hardness sits at the ell^{1-o(1)} face of the REVISED gap (R6: ell^{1-o(1)} vs O(ell), ell a sufficiently large constant).
- Cost class: reduction-level; the banked boosting machinery's measured cost face is HN21's cubic hypothesis-size blowup (R14).
- Gate-dependence: G4 (the adaptive ell-gap reduction) consumed as the premise-price of this step.
- Barrier exposure: THE coAM BARRIER IS THIS STEP'S NAMED EXPOSURE. The reduction must not be parametric-honest nonadaptive (R7: that form lands L in coAM and is EXCLUDED). Adaptivity is the banked escape (TR26-052 explicitly suggests it) and is banked UNPRUNED but with NO BANKED CONCRETE FORM (R14: the boosting closures opened, the machinery candidates named, no concrete adaptive reduction closing the gap).
- Price: G4's full price; this step's mechanism is the named STALL (see the adjudication).
- The ell-realization clause (named separately): the construction's advice complexity meets the ell^{1-o(1)} face iff (i) the NO-instance sampling distribution D over A is samplable with advice complexity ell under Def 3.11/C.1 (the advice string alpha need NOT be computable, which is what allows a non-uniform, oblivious-source witness to sit INSIDE the advice without breaking the NP-verifiability of A's membership relation), and (ii) the reduction of S4 is adaptive and realizes the ell^{1-o(1)} factor. THE CENTRAL SPECIFICATION MOVE, stated as an obligation and not as a mechanism: the obliviousness of the O2P source is carried by the non-computable advice alpha; the input-dependence is carried by A's membership relation and F's dependence on z. If F-6 fires (the oblivious source forces the easy O(ell) face of the advice), this clause is the clause that dies.

### S5. THE EF BRIDGE (the S^1_2/EF formal layer)
- Input: the input-dependent NP-verifiable A with the realized ell face (S3 + S4).
- Output: the bridge firing: SAT not in Circuit[n^k] for infinitely many n, via the banked Pich-Santhanam Thm 3(2) (R8), under premises intact.
- What the proof must establish, at which formal layer, named exactly:
  (a) THE S^1_2 LAYER: a p-time witnessing function f whose witnessing formalization W^k_{n0}(f) is PROVABLE IN S^1_2 (Thm 3(2)'s antecedent shape; the theory is S^1_2, named and sourced, NOT the removed S^VP phantom, R11). This is the layer the record's formalization-library import priced: no premise formalized in any banked library (R14-adjacent rows, record :1949-1954).
  (b) THE EF LAYER: a poly-size EF proof of the transformation instance: "small circuit B solving SAT on A implies F(B) solves SAT on z" (Condition 2's EF clause, R3: "EF proving the transformation efficiently is the open part"). This layer's price is the record's named MISSING STEP.
  (c) THE FIRING PREMISE: EF not p-bounded (gate G2), consumed, never asserted. Banked context: EF p-bounded would give NP = coNP (:1022-1023); no route to prove it, no win-win.
- Guarantee carried: NONE asserted. The implication is stated with premises intact.
- Cost class: proof-theoretic; the weak-theory limits (KO17: PV1 does not prove P subset SIZE[n^k] for any k, R9) are LIMITS this layer must respect, priced as constraints on what S^1_2 may be asked to prove, not as obstacles to the conditional shape.
- Gate-dependence: G2 consumed as the firing premise; S5's antecedent additionally depends on S3/S4's outputs.
- Barrier exposure: THE HYPOTHESIS-DROP BARRIER IS THIS STEP'S NAMED EXPOSURE (R8, Pich-Santhanam Prop 1): the composition must never drop G1..G4; a general implication dropping them is breakthrough-equivalent (NEXP not in P/poly unconditionally). F-5 is thereby answered INSIDE the specification: the premises-intact form is mandatory, not stylistic.
- Price: the EF clause's price (Condition 2's open part) + G2's full price.

## 5. THE ADJUDICATION

BRANCH FIRED: (a) at the artifact level, with the (c) face banked beside, never merged. The lift's five steps are enumerable from the banked rows and each carries its cost class, gate-dependence, barrier exposure and price: the composition moves from UNCENSUSED to SPECIFIED-WITH-PRICES. Banked beside: S4's MECHANISM is not derivable from the banked rows (R14: no concrete adaptive reduction closing the gap was ever opened; TR26-052 names adaptivity as the suggested path without giving the reduction). That is the (c) face firing ON S4 exactly: the stall is named, and S4 is the next session's question. Branch (b) does NOT fire: no step requires a move the banked barrier cut excludes; every barrier exposure above is carried as a constraint the step must respect, and no banked theorem forces any step across a barrier. The falsifier F-1..F-6: NOT FIRED; standing armed and unpriced-negative.

THE FOUR GATES' CONSUMPTION MAP (which gates the composition actually needs, at which layer, at what price; all four consumed, all as PREMISES, zero proved, zero asserted):

| gate | consumed at | mode | price |
|---|---|---|---|
| G1 E-hard for subexp circuits | S2 | conditionally, via the Kra04 win-win case split: the composition needs the DISJUNCTION only; on the other branch the conclusion follows directly, so the gate's load is HALVED by the split (the record's banked case-split row) | the branch-(i) price; never asserted |
| G2 EF not p-bounded | S5 | the bridge's firing premise (Thm 3(2)); the Krajicek-Pudlak territory: open, no route, no win-win | full |
| G3 the feasible antichecker | S3, S5 | the antichecker object's explicit NP-verifiable form; exists conditionally (OWF + E hard for subexp circuits, Lemma 2); the record's Open Problem 1 object | full |
| G4 the adaptive ell-gap reduction | S4 | the mechanism STALL: adaptive form banked unpruned, no concrete form banked | full; the stall is the next question |

The composition therefore consumes FEWER conditional obligations than four gates naively suggest in one place only: G1 is half-loaded by the Kra04 split. Everything else is full price.

## 6. THE ROWS

- CS-L1 (THE LANDING ROW): THE COMPOSITION IS SPECIFIED WITH PRICES: five steps, each with input, output, guarantee, cost class, gate-dependence, barrier exposure and price; the bridge's S^1_2/EF obligation named at both layers (S^1_2 proves W^k_{n0}(f) for a p-time f; EF carries the poly-size transformation proof); the ell-realization clause named (obliviousness in the non-computable advice alpha, dependence in the membership relation and F(z)); all four gates consumed as priced premises, G1 half-loaded by the Kra04 split. MODE: grounded. SCOPE: the transfer lane, banked bytes only.
- CS-L2 (THE ROUTE'S NEW STATUS): UNCENSUSED -> SPECIFIED-WITH-PRICES, with ONE STEP MECHANISM-STALLED (S4, the adaptive ell-gap reduction's concrete form). NOT dead-at-step: no branch-(b) barrier hit. A SPECIFICATION IS NOT A CLAIM: nothing above asserts the lift holds, fails, or is attempted.
- CS-L3 (THE NEXT MOVE): the next loop's ONE well-formed question: NAME THE CONCRETE ADAPTIVE (BOOSTING-FORM) REDUCTION from the S3 antichecker family's hard language to GapLearn[ell] at factor ell^{1-o(1)} that evades TR26-052's parametric-honest nonadaptive coAM barrier, or name its first priced sub-obligation from the banked HN21/GK23 machinery rows. Per Fig 3's chain discipline, work on S5 (the EF layers) must NOT start while S4's input has not arrived: effort spent above the break arrives at a step that cannot use it. The falsifier set F-1..F-6 travels with the row; the route dies the day any of them is ground-paid.
- CS-L4 (THE LANE-SEPARATION CLAUSE): the three-object lesson held: the transfer lane (this specification) and the demand lane (the corridor's T7/PT rows, priced-not-blocked per Run 1166's TF-2) are DIFFERENT LANES; nothing above consumes or amends demand-lane rows; the TF-3 carry discipline was checked and does not bind (the tri-fold is not carried in this summary).
- CS-L5 (THE NO-CLAIM CHECK, ON THIS ROW ITSELF): CLEAN. No P=NP or P!=NP inference; the leaf (SAT not in SIZE[poly], strictly stronger than P != NP, R12) remains the record's priced terminal condition, untouched here. P VS NP: OPEN.

## 7. THE FIGURE COMPLIANCE TABLE (all 15 referenced simultaneously)

| figure | governing line (verbatim) | how this ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | five steps priced per slot; no blended "the composition costs X" |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | the coAM face and the ell face banked separately, never merged |
| Fig 1 | :23 "The ground enters as the only metric." | no ground payment claimed; document pass |
| Fig 1 | :25-26 "coverage, and compression achieved / predicates minted, and credibility accrued" | the counts (five steps, four gates) are frame-internal, not success measures |
| Fig 1 | :28 "The gap is measured per object, not per step." | per-step pricing, not per-program |
| Fig 2 | :29-30 "An anchor is whatever settles the question ... If it moves when you push on it, it is not an anchor." | the falsifier stated FIRST and not updated by the specification |
| Fig 2 | :31-32 "Independence ... is what makes agreement mean something." | the S4 stall (boosting-import closure) and the S3 price (CCC 2026 read) are two evidence pools, counted as two |
| Fig 2 | :33 "The anchor must not update." | F-1..F-6 frozen before adjudication |
| Fig 2 | :35 "Alignment is triangulation, not negotiation." | the branch table is the triangulation instrument |
| Fig 2 | :40-41 | the record's agreement with the literature rows is convention-level, not a verdict |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | a wrong specification would waste the transfer lane's next loop; the falsifier set is bought at that size |
| Fig 3 | :20-21 "The chain is ordered by dependency ... effort spent above the break arrives at a step that cannot use it." | the break sits at S4; S5 work is explicitly ordered OFF until S4's input arrives |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | the next question is S4, never S5 |
| Fig 3 | :27 "A link with no instrument is not a link that works." | S4 has a named instrument candidate (boosting) and no instrument returning something |
| Fig 4 | :22-24 "Only methods cross up. Only head starts come down." | the step list crosses lanes as a METHOD, never as a recording of a toy success |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | the toy antichecker (banked toy tier) vs the real composition: the gap is the S4 stall plus the priced EF layers |
| Fig 5 | :33 "The three guards are a product, not a checklist." | the specification-as-mint passes support (the gap has real mass), reachability (banked rows), novelty (not an atom) together |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the bargain: five steps + one named stall < the unexplained composition |
| Fig 5 | :53-55 "refuted: a term we hold is wrong" | no refutation fired; the route is priced, not refused |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM" | F-1..F-6 pre-registered, bound before the run |
| Fig 6 | :21-23 "MINT composes inside the closure and can never add an atom." | banked rows only; no external fetch; no unread-source import |
| Fig 6 | :24 "Import from a live peer is debited against that frame's independence." | the HN21/GK23 machinery debited in the Run 2 import rows |
| Fig 6 | :28-30 "inward ... outward" | INWARD: sharpened in the record's own terms; OUTWARD: S4's mechanism may live in an unopened frame, priced as import, not asserted |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | the exhaustion row and the coAM exclusion stand; the specification adds a term, deletes nothing |
| Fig 7 | :35-36 "A room's agreement is variation, not a verdict. ... The next room must differ from the last, and match the residual it surfaced." | this loop is a specification pass, differing from the prior route-census loops; the next room is S4 |
| Fig 8 | :32 "Closure is idempotent." | the specification composes banked atoms; it invents no primitive |
| Fig 8 | :39-40 "a search that finds nothing is never a proof of absence." | the route-exhaustion row is a SEARCHED result; nothing above claims impossibility |
| Fig 8 | :45-46, :53 "Residual first, frame second." | the S4 stall is the residual; the boosting frame comes second |
| Fig 9 | :4-5 "not one hard question but several well-formed ones. Split it rather than search." | the composition unbundled into five steps; one question per loop |
| Fig 9 | :27-28 "describe it before you go looking" | the effect sentence (Section 1) precedes the mechanism hunt |
| Fig 9 | :43-44 "Only a sealed room can be searched to the end" | SEARCHED asked first; the closure searched is named |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict." | the branch table filters; the falsifiers witness |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it." | the specification cannot certify itself; its verdict is candidate until a step lands or an import pays |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | the specification is convention-layer: obligations named, no world-claim |
| Fig 10 | :59, :61 | declared stake: a subagent run under the standing delegation; no interest in the reading beyond the row |
| Fig 11 | :43-44, :48 "The habitat is enumerated, never composed." | the four gates and the barrier classes are the enumerated contact list |
| Fig 11 | :61, :66, :70 "A test harness is a substituted habitat ... a synthetic solve proves wiring and never capability." | zero builds: this pass substitutes a specification habitat for a build; it proves the step wiring, never capability |
| Fig 12 | :5, :94 "The arrangement is the substance." | each step's gate-dependence and barrier exposure is the bond an ingredient list alone would drop |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits (the specification's length) and actions (the cost of finding out whether each step holds) priced apart, never summed |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | the step list names the route (->), the goal is the comparison at S5's firing, the progress is the subtraction UNCENSUSED -> SPECIFIED |
| Fig 12 | :139-140 "A vocabulary that cannot refuse can only accumulate." | the falsifier set is the refusal operator; without it this row would only accumulate |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence" | Pich-Santhanam, TR26-052 and CCC 2026 counted as distinct pools; shared-root rows debited as ONE witness |
| Fig 13 | :115-118 "The set is closed. The arrangements are not." | the five steps are closed; S4's mechanisms are arrangements, enumerable without end, possibly needing an import |
| Fig 13 | :128-135 | provenance: every step carries its row numbers; decidability: the specification names what is derivable under what is held (S1, S2, S3-shape, S5-layers) and what is not (S4) |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | F-1..F-6 are claims made, not missing operators |
| Operators | :73-74 "Subtraction is the nearest bond and is not it." | the stall is a subtraction face (S4 removed from the derivable set), not a negation of the route; negation lives in the falsifiers |
| Symbols | :37-40 (R), :53-59 (phi, its cost, the leftover) | the specification is phi; left(R,phi) = S4's mechanism; the bargain is priced in Section 5 |

## 8. UNKNOWNS NAMED AND THE SEARCHED CLOSURE

- Unknown 1: S4's concrete adaptive mechanism (the stall; the next session's question).
- Unknown 2: whether F-6 (the advice face) has a truth: nothing banked prices the advice complexity of an input-dependent antichecker distribution sourced from an oblivious hard table. This is inside S4's stall.
- Unknown 3: the S^1_2 layer's feasibility face: no banked library formalizes any of the four premises (record :1949-1954); KO17's limits price what S^1_2 may be asked.
- The closure searched: the record's transfer-lane rows (:540-:1242, :1900-:2117, :22842+, :2330-:2400) and the run rows through 1166. No external source was opened; the record's banked citations are the anchors, per the discipline.
