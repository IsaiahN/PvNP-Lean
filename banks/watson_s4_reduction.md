# WATSON S4 REDUCTION PASS: the S4 stall's loop (Run 1168's named next move)

MODE: grounded. One well-formed question this loop. Document pass: ZERO builds, ZERO fresh compute, ZERO external fetches; the record's banked citations are the anchors. Lane: the TRANSFER lane only; the demand lane (the corridor's T7/PT rows) untouched; the three-object lesson held. No em dashes. A NAMED CANDIDATE IS NOT A CLAIM: the no-claim check ran on this row itself (Section 7); no P=NP or P!=NP inference anywhere.

SCOPE of every row: banked transfer-lane bytes + the record's banked literature rows, read as banked. A NAMING IS NOT A PROVING: what is named below is a CANDIDATE and a PRICE, never an assertion that the reduction holds or fails.

---

## 1. QUESTION (in effect terms)

Run 1168's named next move, the S4 stall's loop: NAME THE CONCRETE ADAPTIVE [BOOSTING-FORM] REDUCTION from the S3 antichecker family's hard language to GapLearn[ell] at factor ell^(1-o(1)) that evades the TR26-052 parametric-honest nonadaptive coAM barrier - OR NAME ITS FIRST PRICED SUB-OBLIGATION from the banked HN21/GK23 rows.

Stakes: if a concrete reduction names from the banked rows with each sub-obligation priced, S4's stall LIFTS and the route advances. If none names, the FIRST PRICED SUB-OBLIGATION is banked and the stall SHARPENS to a named purchase. If the reduction names but hits a falsifier, the route is DEAD at S4.

## 2. SEARCHED (first, per A3)

### 2.1 The S3 output shape, verbatim

The antichecker family's hard language and its objects, quoted from the banked rows:

- The family shape (record :2343-2345): "Lemma 27 of arXiv:1911.08297 constructs an explicit NP-verifiable antichecker set A = {(y_i, f(y_i))} CONDITIONAL on NP subset of NC1; existence by counting."
- The Condition-2 shape (record :1101-1105): "A subset of {0,1}^n, |A| poly(n), poly-size circuit F, poly-size EF-proof that a small circuit B solving SAT on A implies F(B) solves SAT on z. The set exists unconditionally (Lipton-Young); EF proving the transformation efficiently is the open part."
- The hard language: SAT over the SAT domain. The family's objects are pairs (y_i, f(y_i)) with f the SAT status label; the transformation F carries the dependence on the SAT instance z; the input-dependence IS F's dependence on z (composition spec S3).
- What the source objects are: an input-oblivious O2P hard truth table f_n (record :994-995: "range avoidance on PTT gives explicit hard truth tables, but lands in P/poly because the witness is INPUT-OBLIVIOUS (S2P)") lifted into the family by the input-dependentization step S3.
- What the target consumes: GapLearn[ell] consumes DISTRIBUTIONS over {0,1}^n under the advice-of-sampling measure (record :956-960): "D over {0,1}^n samplable with advice complexity ell if exists alpha:{0,1}^{2^{cn}} -> {0,1}^{<=ell} such that U(alpha(r);r,n) halts, Pr[=bot]<=1/4, and conditioned on non-bot is within statistical distance 2^{-2^n} of D. alpha need NOT be computable."
- What the ell factor means in the banked rows (record :899-904): "OWF does NOT exist IFF minimum description length in agnostic learning is easy to approximate on average with factor O(ell); NP hard on average IFF hard with factor ell/polylog(ell). Pessiland ruled out IFF the gap between ell/polylog(ell) and O(ell) is closed." Revised (record :952-955): "ECCC TR26-052 Revision 1 (23 June 2026) found a technical flaw in the original Lemma 5.10 and replaced the gap. Original: ell/polylog(ell) vs O(ell), ell=omega(1). REVISED: ell^{1-o(1)} vs O(ell), ell a sufficiently large CONSTANT." The hard face ell^{1-o(1)} = the NP-hard-on-average side; the easy face O(ell) = the coAM side.

### 2.2 The TR26-052 barrier's exact coverage, verbatim

- The barrier (record :967-972): "any randomized poly-time PARAMETRIC-HONEST NONADAPTIVE reduction from a paddable language L to GapLearn[ell] at factor C*ell implies L in coAM. Almost all meta-complexity NP-hardness reductions are parametric-honest and nonadaptive, so this blocks the easy side of the gap. The paper explicitly suggests ADAPTIVE reductions (boosting) as the viable path around it."
- What the coverage excludes: the ADAPTIVE form. The banked statement's hypothesis class is parametric-honest AND nonadaptive; the paper's own suggestion names adaptivity as the path around it. The adaptive route is banked UNPRUNED (record :982-983: "the nonadaptive route is excluded by the coAM barrier; the adaptive route is unpruned").
- The falsifier's validity condition (composition spec F-1): the coAM face kills S4 only if a theorem covers the ADAPTIVE/boosting forms. No banked row extends Theorem 1.12 to adaptive forms.
- The Avoid correction (record :1807-1811): "TR26-052 still suggests adaptive boosting for GapLearn; but Ghentiyala-Li-Stephens-Davidowitz (STOC 2026) prove every problem reducing to Avoid is in AM intersect coAM even with randomized many adaptive queries. Adaptive is OPEN for GapLearn and CLOSED for Avoid - two different targets." The evasion is target-specific: adaptive for GapLearn is open; the adaptive closure proved for Avoid does not transfer.
- The barrier cut's placement (record :1221-1226): "the coAM exclusion of parametric-honest NONADAPTIVE reductions to GapLearn (TR26-052) - it is the only barrier whose cut lies INSIDE the live frame... SO WHAT REMAINS: 1 ADAPTIVE reduction (nonadaptive is coAM-excluded) - the single survivor."
- Run 6's learning-theory closure (record :2115-2122): "opened Valiant 1984, Pitt-Valiant 1988, Kearns-Vazirani 1994, Angluin 1988, Littlestone 1988, Schapire 1990, Feldman 2009/10, Kalai-Kanade 2009 full texts. None contains coAM or antichecker. NP-hardness of consistent-representation finding is nonadaptive and conditional (R != NP); boosting adaptivity is internal to the learner. TR26-052 Theorem 1.12 sends reductions INTO coAM containment, not out. ... Reverser: an actual adaptive NP/gap-to-GapLearn reduction evading coAM, or an NP-verifiable A derived from hard-core sets; none found."

### 2.3 The HN21/GK23 banked shapes, verbatim

- The boosting closure (record :1889-1906): "BOOSTING CLOSURE: TR26-052 Section 1.3 only SUGGESTS adaptive reductions; all its own NP-hardness reductions are nonadaptive. Schapire 1990, Freund-Schapire 2012, Feldman 2010, Kalai-Kanade 2009 are learning algorithms, not meta-complexity gap reductions. HN21 = Hirahara-Nanashima FOCS 2021 (agnostic boosting, cubic hypothesis-size blowup), GK23 = Goldberg-Kabanets CCC 2023 (sample complexity O(m^3 eps^-2)). Earlier note that cited 'Hanneke 2021' or 'Ghentiyala-Klivans 2023' as HN21/GK23 is CORRECTED. No concrete adaptive reduction closing ell/polylog ell vs O(ell) was opened. Reverser: exhibit one evading Theorem 1.12/AGGM06 coAM barrier and the cubic blowup."
- The hard-core lever beside them (record :5389-5393): "Impagliazzo FOCS 1995: a somewhat-hard function has a dense hard-core set H on which small circuits only guess. Hirahara & Shimizu, ECCC TR22-108 / FOCS 2022: 'feasible hard-core set' H with trapdoor oracle circuits, generalizing Impagliazzo; hardness self-amplification."
- The premise-zoom status (record :2896-2898): "4. ADAPTIVE ell-GAP: NOT discharged. Gap OPEN; Revision #1 (23 Jun 2026) fixed a flawed Lemma 5.10 and weakened ell to a large constant; STOC uses ell/polylog(ell), optimal unless NP subset coAM; follow-ups quantum/oracle-relative or k-MMSA."
- The characterization row (record :9726-9729): "NP hard on average iff MINLT hard at ell^{1-o(1)}; no OWF iff easy at O(ell). The NP-hard side is a proved inapproximability (optimal up to polylog unless NP subset coAM); the O(ell) side sits in a coAM protocol. The gap is open in both directions (revision 1 retracts the small-superconstant regime). ... TR26-253 shows the worst-case-sibling gap reduction fails on an oracle."

SEARCHED verdict: the S4 reduction's concrete form is in the closure and UNFOUND. It is named as absent by FOUR independent closures (Run 2 :1898-1906; Run 6 :2115-2122; Run 30 :2896-2898; the barrier-cut row :1226). The absence is a banked result, not a proof of absence (Fig 8 :39): the closure searched is named in Section 8.

## 3. THE PRE-REGISTRATION (C2, frozen before any naming)

The sought-for shape, bound as an ordinary term before the pass: a CONCRETE ADAPTIVE [BOOSTING-FORM] REDUCTION, step-listed, from the S3 antichecker family's hard language (SAT via A = {(y_i, f(y_i))}) to GapLearn[ell] at factor ell^(1-o(1)), evading the TR26-052 parametric-honest nonadaptive coAM barrier. The branch table:

- (a) a CONCRETE adaptive reduction NAMES from the banked rows [its boosting form derivable from HN21/GK23 + the S3 shape, each sub-obligation priced] -> S4's stall LIFTS to a priced sub-obligation list; the route advances.
- (b) NO concrete reduction names [the machinery candidates do not compose to the needed form from the banked rows] -> the FIRST PRICED SUB-OBLIGATION banked [the smallest new machinery piece the reduction needs, named and priced, never built]; the route's stall SHARPENS to a named purchase.
- (c) the reduction names but HITS a falsifier [F-1's coAM face covering the adaptive form] -> the route DEAD at S4, the killing face banked.

Direction check: the pass can reach (b) or (c) against the composition's advance; the shape is refusable by the same test as every other term (Fig 5 :65-66). The falsifiers F-1..F-6 travel unchanged from the composition spec; none is discharged or re-priced here.

## 4. THE NAMING PASS (per machinery candidate, from the banked rows only)

- HN21 (Hirahara-Nanashima FOCS 2021, agnostic boosting, cubic hypothesis-size blowup): banked as an ALGORITHM-class object. The banked rows give its shape (weak agnostic learner lifted to a strong hypothesis, cubic blowup in hypothesis size) and its cost face. NO banked row instantiates it as a REDUCTION from a paddable language to GapLearn[ell]: the boosting closure (Run 2) and the learning-theory closure (Run 6) both state the conversion was never opened, and Run 6's tell names the precise missing inversion: "boosting adaptivity is internal to the learner" (record :2119). The adaptivity of a boosting ALGORITHM (its query schedule over samples inside the learner) is a different object from the adaptivity of a REDUCTION (a query schedule over the GapLearn[ell] oracle whose later queries depend on earlier answers). The banked rows give the first; the second is the unopened move.
- GK23 (Goldberg-Kabanets CCC 2023, sample complexity O(m^3 eps^-2)): banked as a sample-complexity face for the same algorithm class. Same verdict: no reduction instantiation banked.
- The hard-core lever (Impagliazzo FOCS 1995; Hirahara-Shimizu TR22-108): banked as the isomer-analogue for hard-core sets, with the "feasible hard-core set" H and trapdoor oracle circuits as the machinery shape. Run 6's reverser names its derived-A form as UNFOUND: "an NP-verifiable A derived from hard-core sets; none found" (record :2121-2122). The lever composes with the boosting form in no banked row.
- TR26-052's own reductions: banked NONADAPTIVE ("all its own NP-hardness reductions are nonadaptive", record :1898-1899), hence inside the barrier's coverage class; they cannot serve as the adaptive escape.
- Follow-ups: quantum/oracle-relative or k-MMSA (record :2897-2898); TR26-253's worst-case-sibling gap reduction fails on an oracle (record :9731). None gives a concrete adaptive GapLearn reduction.

VERDICT OF THE PASS: no concrete adaptive [boosting-form] reduction NAMES from the banked rows. The machinery candidates give the amplifier's shape (HN21/GK23) and the amplifier's substrate (hard-core sets), but the conversion of the boosting loop into an oracle-consuming adaptive reduction over the antichecker family's hard language is banked NOWHERE; it is named as absent by four independent closures.

## 5. THE ADJUDICATION

BRANCH FIRED: (b). NO concrete reduction names; the machinery candidates do not compose to the needed form from the banked rows. Branch (a) does not fire: every candidate fails the derivability test at the same joint (the adaptivity inversion). Branch (c) does NOT fire: no falsifier lands. F-1's coAM face does not cover the adaptive form in any banked row (the barrier's banked coverage is parametric-honest NONADAPTIVE only, record :967-972; the adaptive route is banked unpruned, record :982-983); F-2..F-6 are untouched by this pass; no killing face is banked.

S4's STATUS: SHARPENED-PURCHASE. The stall was "no concrete form derivable from the banked rows"; it now sharpens to a NAMED PURCHASE: the first priced sub-obligation below. The route is NOT dead and NOT lifted.

## 6. THE FIRST PRICED SUB-OBLIGATION (banked, never built)

### S4-SO1. THE HN21-ADAPTIVITY-INVERSION (the smallest new machinery piece the reduction needs)

- NAMED FROM: the banked HN21/GK23 rows (record :1899-1906) + Run 6's banked tell (record :2119) + Run 2's banked reverser (record :1905-1906: "exhibit one evading Theorem 1.12/AGGM06 coAM barrier and the cubic blowup").
- THE OBJECT: convert HN21's agnostic boosting loop (weak agnostic learner lifted to a strong hypothesis, adaptively queried, cubic hypothesis-size blowup; GK23's sample face O(m^3 eps^-2)) into an ORACLE-CONSUMING ADAPTIVE REDUCTION STEP in which:
  (i) the GapLearn[ell] approximator plays the weak learner's role (the reduction's queries to the approximator are the boosting rounds);
  (ii) the later queries DEPEND on the hypotheses built so far (the adaptivity is load-bearing: priced, never assumed; if the adaptivity is removable the reduction falls back inside Theorem 1.12's coverage and the route dies at F-1's coAM face);
  (iii) the cubic hypothesis-size blowup is carried in the ell-parameter mapping so the realized factor stays ell^(1-o(1)) and never collapses to the O(ell) easy face (which is the banked coAM endpoint, record :964);
  (iv) the reduction stays PARAMETRIC-HONEST (inside the barrier's premise class, escaping only via adaptivity; a non-honest escape would make the evasion claim vacuous and the realized factor unmeasured).
- SUB-PRICES (each priced, never built; smallest first):
  - P1 (a document pass; the cheapest and the first purchasable): THE THEOREM 1.12 ANATOMY READ. Locate where the TR26-052 proof consumes nonadaptivity and parametric-honesty, from the local full text (banked present, record :1889). Nothing banked states the proof anatomy; the banked rows quote only the coverage class. Until this read lands, the evasion clause of ANY named adaptive reduction is an assertion rather than a derivation. Price: one loop, zero compute.
  - P2 (a reduction-level lemma): THE WEAK-HYPOTHESIS INTERFACE. The GapLearn[ell] approximator's answers, restricted to the S3 family's small-advice distribution, must constitute weak agnostic hypotheses with advantage delta over random, with delta carried through the blowup arithmetic. Banked anchor: TR26-052 Section 6's CMMSA-to-agnostic-learning chain (the interface's banked analogue, record :965-966); the delta: the S3 family is NOT CMMSA (monotone formulas with at most ell literals, record :961-963), so the interface must be re-instantiated for the antichecker family. Price: one lemma.
  - P3 (arithmetic, priced by the revised gap): THE BLOWUP ABSORPTION. HN21's cubic hypothesis-size blowup and GK23's O(m^3 eps^-2) sample budget mapped into the ell parameter; the revised gap's "ell a sufficiently large CONSTANT" (record :955) prices the absorption as constant-scale arithmetic, not asymptotic. Banked anchor: the reverser names the cubic blowup as one of the two objects to evade (record :1906). Price: the arithmetic written out; no build.
  - P4 (a premise-class check): THE HONESTY CLAUSE. Parametric-honesty of the boosting-form query schedule, priced against the barrier's premise class (record :967-970). Price: named; checked when P1's anatomy is in hand.
- WHAT THIS SUB-OBLIGATION DOES NOT TOUCH: F-6's advice face (the ell-realization clause: the S3 family's NO-instance sampling distribution D samplable with advice complexity ell, the O2P witness inside the non-computable alpha) is a SEPARATE sub-obligation inside the S4 stall, banked as the composition spec's Unknown 2. The adaptivity inversion does not discharge it; the two are priced separately and never merged (Fig 1 :19, :22).
- THE NO-CLAIM CHECK ON SO1 ITSELF: the object is a PRICE. Nothing above asserts that the inversion exists, is easy, or composes. Its own falsifier is named: if P1's anatomy read shows the proof consumes nothing that adaptivity touches (i.e., Theorem 1.12's conclusion survives adaptive query schedules), F-1's coAM face covers the boosting form and the route is DEAD at S4 with the killing face banked.

## 7. THE ROWS

- S4-L1 (THE LANDING ROW): BRANCH (b) FIRED: NO CONCRETE ADAPTIVE REDUCTION NAMES FROM THE BANKED ROWS; THE FIRST PRICED SUB-OBLIGATION IS BANKED: S4-SO1, THE HN21-ADAPTIVITY-INVERSION, with sub-prices P1 (the Theorem 1.12 anatomy read, a document pass) through P4 (the honesty clause), smallest first. The stall SHARPENS to a named purchase. MODE: grounded. SCOPE: the transfer lane, banked bytes only.
- S4-L2 (THE COMPOSITION'S UPDATED STATUS): SPECIFIED-WITH-PRICES, one step mechanism-stalled (S4) -> the stall's CONTENT is now a priced purchase list instead of an open mechanism name. G4's price is unchanged (full); what changed is what the price BUYS: the smallest machinery piece, named. Nothing upstream (S1, S2, S3) and nothing downstream (S5) is amended; the composition's rows CS-L1..CS-L5 stand.
- S4-L3 (THE NEXT MOVE): the next loop's ONE well-formed question: FIRE P1 - read the TR26-052 local full text's Theorem 1.12 proof and locate exactly where it consumes nonadaptivity and parametric-honesty, so the evasion clause of any named adaptive reduction is DERIVED rather than asserted; state whether the conclusion survives adaptive query schedules (the F-1 validity condition, resolved by read, not by assertion). Per Fig 3's chain discipline, S5 (the EF layers) stays UNWORKED while S4's input has not arrived: effort spent above the break arrives at a step that cannot use it.
- S4-L4 (THE FALSIFIER LEDGER): F-1..F-6 all travel unchanged; NONE fired; all armed. New falsifier-level precision banked: F-1's validity condition (must cover the adaptive/boosting forms) is exactly what P1's read prices. If P1's read shows the conclusion adaptive-proof, F-1 fires as ground-paid and the route dies at S4.
- S4-L5 (THE LANE-SEPARATION CLAUSE): the three-object lesson held: the transfer lane (this pass) and the demand lane are DIFFERENT LANES; nothing above consumes or amends demand-lane rows.
- S4-L6 (THE NO-CLAIM CHECK, ON THIS ROW ITSELF): CLEAN. No P=NP or P!=NP inference anywhere; no claim that the reduction exists or fails; the named candidate is a price; P VS NP: OPEN.

## 8. THE FIGURE COMPLIANCE TABLE (all 15 referenced simultaneously)

| figure | governing line (verbatim) | how this ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | the S4 stall priced per sub-obligation (SO1, P1..P4); no blended "the stall costs X" |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | the adaptivity inversion and the advice face (F-6) banked as SEPARATE slots, never merged |
| Fig 1 | :23 "The ground enters as the only metric." | no ground payment claimed; document pass; the banked record rows are the only settled readings |
| Fig 1 | :25-26 "coverage, and compression achieved / predicates minted, and credibility accrued" | the counts (one sub-obligation, four sub-prices, four closures) are frame-internal, not success measures |
| Fig 1 | :28 "The gap is measured per object, not per step." | per-candidate readings (HN21, GK23, hard-core lever, TR26-052's own reductions, follow-ups), never averaged |
| Fig 2 | :29-30 "An anchor is whatever settles the question ... If it moves when you push on it, it is not an anchor." | the falsifier ledger is stated before the naming pass and not updated by it |
| Fig 2 | :31-32 "Independence ... is what makes agreement mean something." | Run 2, Run 6, Run 30 and the barrier-cut row are four closures over different corpora; their agreement counted at pool level |
| Fig 2 | :33 "The anchor must not update." | F-1..F-6 frozen; the pass adds a purchase, never a discharge |
| Fig 2 | :35 "Alignment is triangulation, not negotiation." | the branch table is the triangulation instrument; the verdict comes from the banked rows |
| Fig 2 | :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Run 2 and Run 6 both read TR26-052's local text: their agreement on the absence is ONE witness for the TR26-052 face, plus Run 30's independent zoom as the second pool |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | a wrong purchase name would waste the next loop; the four-closure agreement is bought at that size |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | no effort spent polishing S1-S3 or S5; the break is at S4 and the purchase is at S4 |
| Fig 3 | :20-21 "The chain is ordered by dependency ... effort spent above the break arrives at a step that cannot use it." | the sub-prices ordered smallest-first by dependency; P1 (the anatomy) gates P4 (the honesty clause) |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | S5 ordered OFF; the next question is P1, never the EF layers |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | S4's instrument candidate (boosting) named with its exact unopened joint (the adaptivity inversion) |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | the purchase crosses lanes as a METHOD (the read procedure), never as a recording of a toy success |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | the round trip banked: the composition spec named the stall, this pass returns the purchase; the gap between them is the price list |
| Fig 5 | :33 "The three guards are a product, not a checklist." | support (the gap has real mass: four closures), reachability (banked rows only), novelty (the purchase is not an atom) all pass as a product |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the bargain: one sub-obligation + four priced sub-prices < the unexplained mechanism stall |
| Fig 5 | :53-55 "refuted: a term we hold is wrong; a term is owed that says so" | no refutation fired; the route is priced, not refused; the falsifiers are the refusal operator held armed |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM" | the sought-for reduction pre-registered as an ordinary term in Section 3, bound before the pass, and it accrued its residual: absent |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | banked rows only; zero external fetch; the pass invents no primitive |
| Fig 6 | :24 "Import from a live peer is debited against that frame's independence." | HN21/GK23 debited in the Run 2 import rows; the debit is carried, not re-paid |
| Fig 6 | :28-30 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it?" | INWARD: the joint located in the record's own terms (the adaptivity inversion); OUTWARD: the reduction may live in an unopened frame, priced as P1's read first |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | the purchase starts from the instrument already returning something: the banked CMMSA-to-agnostic-learning chain (P2's anchor) |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | nothing deleted; the four absence rows stand; S4's reachability narrowed to the purchase list |
| Fig 7 | :35-36 "A room's agreement is variation, not a verdict. ... The next room must differ from the last, and match the residual it surfaced." | this room (a naming pass over machinery candidates) differs from the prior room (a specification pass); the next room is P1's anatomy read |
| Fig 8 | :32 "Closure is idempotent." | the pass composes banked atoms; no search length adds the reduction by itself |
| Fig 8 | :39-40 "So a search that finds nothing is never a proof of absence." | four absence rows are SEARCHED results over named closures; the impossibility is NOT claimed |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone." | the union banked: HN21's amplifier shape + the antichecker family's shape; the surplus (the inversion) is exactly where the purchase lives |
| Fig 8 | :53 "Residual first, frame second." | the residual (the missing concrete form) described before any frame was chosen |
| Fig 9 | :4-5 "First: is there a fact here? ... are not one hard question but several well-formed ones. Split it rather than search." | the stall unbundled: the reduction question split into the inversion purchase + the advice face, priced separately |
| Fig 9 | :27-28 "describe it before you go looking, or any frame you pick will seem to fit" | the effect sentence (Section 1) precedes the candidate reads |
| Fig 9 | :43-44 "The verdict tells you to leave. The lookup tells you where to go. ... Only a sealed room can be searched to the end." | the lookup answered: the machinery candidates' frame is exhausted at the named joint; the closure searched is named in Section 9 |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict." | the branch table filters; the falsifiers witness |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it." | this pass cannot certify its own purchase; the verdict is candidate until P1 lands or an import pays |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | the purchase is convention-layer: an obligation named, no world-claim |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | declared stake: a subagent run under the standing delegation; no interest in the reading beyond the row |
| Fig 11 | :43-44 "The habitat is enumerated, never composed." | the enumerated contact list: HN21, GK23, the hard-core lever, TR26-052's own reductions, the follow-ups, the barrier rows |
| Fig 11 | :61 "Introduction is available; exclusion is not." | nothing subtracted from the habitat; the follow-up rows (quantum, oracle-relative, k-MMSA) stay enumerated |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | zero builds: this pass substitutes a paper pass for a build; it proves the wiring of the purchase, never capability |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information" | the bond carried: each sub-price names its relation to the reduction (gates, anchors, deltas), not just its name |
| Fig 12 | :94 "The arrangement is the substance." | the arrangement (inversion -> interface -> absorption -> honesty) is the purchase; the ingredient list alone (HN21+GK23+hard-core) is not |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | the route named: S4-SO1's four clauses are the -> chain from the stall to the purchase |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits (the purchase's description length) and actions (the cost of P1's read, P2's lemma) priced apart, never summed |
| Fig 12 | :139-140 "A vocabulary that cannot refuse can only accumulate." | the falsifier ledger is the refusal operator; without it the purchase rows would only accumulate |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence" | the four absence closures counted by pool; shared-root rows (Run 2 and Run 6 on the same local text) debited as ONE witness per face |
| Fig 13 | :115-118 "The set is closed. The arrangements are not." | the banked machinery set is closed; the arrangements over it (the inversion) are the open space, possibly needing an import |
| Fig 13 | :128-135 "A term carries the atoms it was built from and the bonds that joined them." | provenance: every clause carries its record line; decidability: what is derivable under what is held is named (the inversion is NOT derivable; P1's read is) |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | the inversion is a claim now MADE, priced; not a missing operator |
| Operators | :73-74 "Subtraction is the nearest bond and is not it." | the stall's sharpening is a subtraction face (the open mechanism removed in favor of the purchase list); the negation lives in the falsifiers |
| Symbols | :37-40 (R, the residual, per slot) and :53-59 (phi, its cost, the leftover) | the purchase is phi; left(R,phi) = the advice face (F-6) plus P2..P4 unpriced-in-detail; the bargain priced in Section 6 |

## 9. UNKNOWNS NAMED AND THE SEARCHED CLOSURE

- Unknown 1 (now a purchase): where the TR26-052 Theorem 1.12 proof consumes nonadaptivity and parametric-honesty (P1's read; gates P4; resolves F-1's validity condition by read).
- Unknown 2 (unchanged, separate): whether F-6's advice face has a truth: the advice complexity of the input-dependent antichecker distribution sourced from an oblivious hard table (the composition spec's Unknown 2; untouched here).
- Unknown 3 (unchanged, downstream): the S^1_2 layer's feasibility face; S5 ordered OFF.
- Unknown 4 (new, priced inside P2): whether the antichecker family's recast into a GapLearn-type NO-instance family admits the weak-hypothesis interface the CMMSA chain's Section-6 analogue gives for CMMSA; not derivable from the banked rows.
- The closure searched: the record's transfer-lane rows (:899-908, :940-1041, :1088-1112, :1182-1242, :1630-1640, :1795-1834, :1885-1944, :2095-2126, :2340-2404, :2660-2729, :2770-2880, :2885-2934, :5112-5124, :5380-5410, :5670-5681, :9720-9733) plus the composition spec's rows through Run 1168. No external source opened; the record's banked citations are the anchors, per the discipline.

P VS NP: OPEN.
