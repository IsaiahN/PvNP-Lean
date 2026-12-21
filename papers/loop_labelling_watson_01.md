# WATSON loop labelling_01: N2/N3/N4 clock labelling under RUN 1607 / RUN 1617

DECIDES: if per-code clock assignment is RUN 1617 staging or a modelling choice inside a simultaneous one-Qb structure, and if RUN 1607 fixes any clock/cost model, then the N2/N3/N4 label follows; if the text fixes neither, the filler label is UNDECIDABLE-FROM-TEXT pending a named premise.
HOURS: one document pass over primary text already in-tree; held apart from what it tells us (Fig 12 :126-130).
PRIOR CASE: RUN 1607 (CH), RUN 1610 (CF amendment), RUN 1617 (CK Q3); loop_slotii_subgaps_watson13 figure lines.
ANALOGUE: n/a (text adjudication; no world source opened this pass).
LIMIT: no P=NP/P!=NP claim, no circuit lower bound, no filler claim beyond the verdicts below; two grades never merged.

QUESTION: Do the complete candidates N2 (natural clock size+input+1), N3 (size clock), N4 (consumed clock), simultaneous fields, ONE Qb, machine-computed costs, all TM-mirrored fields kernel-green in one instance, count as fillers of slot (ii) under RUN 1607, or are they spec-changes (RUN 1617 not-filled-by-staging)? Sub-questions: (a) Is per-code clock assignment a "staging"/phase-split forbidden by RUN 1617, or a modelling choice inside a simultaneous structure? (b) Does RUN 1607's text fix ANY clock/cost model (single fuel was our section choice: adjudicate from text, not from our formalization)?

No em dashes in this record.

## DOMAIN CENSUS (per candidate, before any verdict)

R by arity/symmetry/scale: one structure relating code, input, clock function, oracle cost, algebraic cost, one Qb on Cost, one cheap f; code and input are not interchangeable (clock may depend on either or on evaluator behaviour); scale is one instance over all pairs p = (code, input). Partition, not union: N2, N3, N4 are three cost models, never averaged.

Common actors: universal side (empty oracle), breaking sides (Boolean oracle, algebraic oracle), checker side (SlotIIAtom verifier, definitional), kernel (arbiter). Common currencies: bits coordinate and actions (query) coordinate, held as a pair, never summed. Common anchor: RUN 1607 seven-part condition at record :24457.

- N2 (natural clock): actors code/input/clock/Qb. `clockNat3 p := codeSize p.1 + p.2 + 1` (lean/CandidateAttainShadow.lean:1601); `oracleCost O p := tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2` (:2088-2089); `algCost := algCostNat` via AEvalnQ (:2090); `Qb := qBFin`, false exactly at (1,0) and (3,2) (:2031-2032); `f := (1,0)` (:2092); breakAlg witness AtStar at witness3Pair attaining (3,2) (:2076-2081, :2138-2147); breakRel witness by testBit oracle (:2131-2137); boundedViolators at N=6 (:2148-2155); universal via the clock-3 gap over all codes (:2094-2114). Currency: bits = clockNat3 p, actions = queries, unsummed. Anchor: RUN 1607 parts 1 to 7; ledger row papers/candidates_item1/ledger.md:55.
- N3 (size clock): `sizeClock p := codeSize p.1` (:512); `clockU := sizeClock`, `clockB := sizeClock`, `predU := fun _ => True`, `predB := fun _ => True` (:2190-2193); both oracle costs are tmCost at sizeClock p (:2194-2197); `algCost := algCostSizeEv` via AEvalnQ (:2174-2178, :2198); `Qb := sizeQb`, false exactly at (0,1) and (4,4) (:525-526); `f := (0,1)` (:2200); breakAlg witness AtStar at sizeWitnessPair attaining (4,4) (:2180-2185, :2216-2225); universal carried from sizeEvasionBase (:2203). Currency: bits = codeSize only (input-independent), actions = queries, unsummed. Anchor: RUN 1607 parts 1 to 7; ledger :56 (native chunk removed at item1_20, axioms standard trio only).
- N4 (consumed clock): `clockFun p` is steps consumed at the empty oracle under evalB2 at budgetOf/fuelOf allotments (:1220-1223); `costFun O p := (clockFun p, queries of evalB2 O p)` (:1226-1230), so the bits coordinate is frozen at its empty-oracle value under every oracle O; `oracleCost := costFun`, `algCost := algCostCons` via evalB2A (:2417-2422, :2487-2488); `Qb := qBCons`, false exactly at (0,1) and (4,16) (:2430-2431); `f := (0,1)` (:2490); breakAlg witness AtLoop attaining (4,16) (:2450-2455, :2519-2527); breakRel witness decide (n<15) with loop_oracle_cost (4,16) (:1362-1368, :2514-2518); boundedViolators at N=21 (:2528-2535). Currency: bits = empty-oracle consumed steps, actions = queries of the actual run, unsummed. Anchor: RUN 1607 parts 1 to 7; ledger :57.

Order by dependency (Fig 3): clock/cost definition first, then universal field, then breaking witnesses, then bounded violators, then kernel receipt. The labelling question sits at the first step only.

## TETHER (primary, verbatim) AND RUN TEXT (primary, verbatim)

Figure lines (banked verbatim quotes, opened in the loop records named):

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." (papers/loop_slotii_subgaps_watson13.md:17)
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." (papers/loop_slotii_subgaps_watson.md:27, quoted in loop 13 record at :18)
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working." (papers/room_ch_answer_shape_junction.md:74)

RUN text (record/TETHER_VPVNP_TRANSFER_RECORD.md, read at the stated offsets this pass):

- RUN 1607 (:24457): "exact 7-part fill condition (universalProof : forall A, Q(A) over ALL PPT; Q statable without slot i / non-natural / non-relativizing-non-algebrizing / action currency / priced at boundary; a FIXED exhibited f with not-Q f + cheap violation; non-producing verifier of the ONE universal proof; both currencies priced unsummed; provenance + shadow gate with differing closure; kernel receipt 0 sorryAx / 0 Classical.choice)". Full form at papers/room_ch_answer_shape_junction.md:224-232 (§9.1, parts 1 to 7).
- RUN 1610 (:24460): "the bond must come from a differing closure and slot (ii)'s seven parts must hold for ONE Q at the general denominator; splitting into several Q's at restricted denominators is BX's already-closed wrong-denominator obstruction".
- RUN 1617 (:24467): "Q3 TYPE-CHANGE = SPEC-CHANGE-CONFIRMED / SLOT-II-NOT-FILLED-BY-STAGING (both MUST REMAIN TRUE, re-typing-as-receipt EXCLUDED)"; "Slot (ii) still unfilled (universalProof : forall A, Q(A) on ONE Q)". Full form at papers/room_ck_phase_transition.md:211-218 (Q3) and :86: "A staged reading does NOT fill slot (ii) as written: seven Q[i] at seven stages are seven properties, not one universal Q, and a verifier that checks a stage cannot be the non-producing checker of the one universal proof."

What our formalization added beyond RUN 1607 text (lean/SlotIIAtom.lean, read this pass):

- SlotData (:79-89) has abstract `cost : Alg -> Cost` and `Qb : Cost -> Bool`, no fuel field, no clock field. `slotII_all` (:189-202) is the simultaneous conjunction of the formalizable checks for any SlotData, with provenance/shadow closures defined at :164-185 and the non-producing verifier at :138-155.
- TMCodeSlot (:652-668) adds `fuel : Nat` (one global field) and `tm_consistent : oracleCost O p = tmCost ... fuel p.1 p.2` (:658-659). Section 11 states the design choice in-file: "The clock is a field-level design choice: no general clocking theorem for oracle machines is claimed." (:611-613). Section 12 restates TMCodeSlot as CodeSlot "with Boolean-oracle costs computed by tmCost from the section 11 evaluation, at a fuel field" (:635-637). TMBarrierSlot (:688-695) extends TMCodeSlot with breakRel, breakAlg, boundedViolators; `tm_code_all` (:705-722) is simultaneous.
- The ledger scoping already records the point: "The single global fuel is OUR modelling choice, not in RUN 1607, and the pump exploits exactly that." (papers/candidates_item1/ledger.md:10-11).

Strain tests: Fig 6 :32 governs instrument improvement, not text authorship; used here only for the status of replacing a constant fuel field by a clock function (a modelling improvement to an instrument) and never as a licence. Fig 8 :40-42 governs underivable vs unreachable-at-budget; used here to classify a missing textual premise (underivable from the text: go outside for a maintainer premise) against a clause merely not yet found (more search). Fig 5 :65-66 governs binding an ordinary term; the clock function can be bound as a term (it is, in each candidate) without the binding paying the RUN 1607 premise.

Triangulation: Fig 6 :32, Fig 8 :40-42 and Fig 5 :65-66 agree low-overlap on one proposition used below (a modelling improvement is bindable and testable, but a premise absent from the governing text is not manufactured by binding it). One Tether evidence pool; agreement is not a second witness (Fig 2 :40).

## WORLD (secondary)

None opened this pass. No world source is cited. The world is silent here by construction of the pass, not by search; silence decides nothing and flips nothing.

## ADJUDICATION

### (a) Staging or modelling choice: DECIDED, not staging

RUN 1617 staging, as banked in CK Q3 (:86, :211-218), is a split of the seven parts or of Q across stages: seven Q[i] at seven stages, a stage-checker in place of the checker of the one universal proof, "process instead of object" as a re-typing. RUN 1610 (:24460) names the same fence from the other side: seven parts for ONE Q at the general denominator, splitting into several Q's at restricted denominators forbidden.

Each of N2, N3, N4 carries, in one structure instance, one Qb, the universal field over all p (N3: predU and predB both True, :2192-2193), breakRel, breakAlg, boundedViolators, tm_consistent/tmU/tmB at its clock, cost_nonconstant and two_codes (N2 :2087-2155; N3 :2189-2226; N4 :2486-2535). No part is deferred to a later stage, no second Q is introduced, no denominator is restricted. The clock is a component of the cost function (the bits coordinate), bound before the universal field is stated, exactly as the constant `fuel` is a component of TMCodeSlot cost at SlotIIAtom:658-659. Replacing a constant component by a named function of p is a change inside the cost definition, not a split of the conjunction.

Verdict (a): per-code clock assignment in N2/N3/N4 is a modelling choice inside a simultaneous structure, not a staging/phase-split forbidden by RUN 1617. The label VARIANT-SPEC-CHANGE, where its stated ground is staging or phase-splitting, is rejected for all three. (Genuine phase variants that split Q or the parts across stages remain spec-changes under RUN 1617; that fence is untouched and is not what N2/N3/N4 do.)

### (b) Clock model fixed by RUN 1607 text: DECIDED, none fixed

The RUN 1607 seven-part condition (:24457; full form room_ch §9.1 :224-232) constrains: universal over ALL PPT on one Q; statability without naming the class, non-naturality, non-relativization and non-algebrization, action currency, pricing at the boundary; a fixed cheap exhibited f; a non-producing verifier of the one universal proof; both currencies priced unsummed; provenance plus shadow gate with differing closure; kernel receipt. No clause fixes a fuel, a clock, a constant bits coordinate, or a tm_consistent form. "Priced at boundary" and "action currency" price the coordinates; they do not name the function that produces the bits coordinate.

Corroboration from our own formalization read this pass: SlotData, the pre-TM form of the same condition, has no fuel or clock field at all (SlotIIAtom:79-89). The single global fuel and the tm_consistent-at-one-fuel form enter only at TMCodeSlot:652-659, flagged in-file as a design choice (:611-613, :635-637).

Verdict (b): RUN 1607 text fixes no clock/cost model. Single-fuel emptiness results (the pump) are scoped to the SIM modelling choice, as the ledger already states (:10-12). Absence of a single-fuel requirement is not, by itself, a positive admission of any particular per-code clock; that is the subject of (c).

### (c) Per-candidate labelling: UNDECIDABLE-FROM-TEXT for each, spec-change rejected for each

Naming a clock function is an instrument improvement we performed (Fig 6 :32): it is bindable as an ordinary term (Fig 5 :65-66) and it is kernel-tested in each instance. But RUN 1607 text does not say that its "ALL PPT" denominator and its priced bits coordinate are instantiated by any of these three functions. A premise absent from the governing text is underivable from that text (Fig 8 :40-42: go outside for it; more search inside the text will not produce it). It is also not forbidden by the text, and (a) removes the only textual ground (staging) ever cited for the spec-change label. Both promotion to FILLER and demotion to VARIANT-SPEC-CHANGE on clock grounds therefore exceed the text. The deciding premise is a maintainer/spec premise outside RUN 1607, named per candidate below. If that premise is adopted, the candidate is labelled FILLER at the TM-mirrored grade the question poses (SlotData/SlotIIAtom parts as formalized there, kernel-green in one instance); until it is adopted, no filler label is granted and no filler claim is made.

- N2: UNDECIDABLE-FROM-TEXT. Missing premise P-N2: RUN 1607 admits, as its instantiation over ALL PPT, the cost model on OCode x Nat with bits coordinate clockNat3 p = codeSize(code) + input + 1 (CandidateAttainShadow:1601, tm_consistent CandidateAttainShadow:2043-2045) and actions = oracle queries at that clock, priced unsummed. Secondary residue named, not decided here: the checker obligation for qBFin is recorded as paper-only (ledger:51), and the candidate audits at the standard trio rather than 0 Classical.choice (RUN 1607 part 7 strict form); both residues are common to the TM grade and are not clock grounds.
- N3: UNDECIDABLE-FROM-TEXT. Missing premise P-N3: RUN 1607 admits, as its instantiation over ALL PPT, the cost model with bits coordinate sizeClock p = codeSize(code) (:512), input-independent, at one clock for the universal and breaking sides (CandidateAttainShadow:2190-2197), actions = queries, priced unsummed. Secondary residue: axioms standard trio only after item1_20 (ledger:56), same common TM-grade note as N2.
- N4: UNDECIDABLE-FROM-TEXT. Missing premise P-N4: RUN 1607 admits, as its instantiation over ALL PPT, the consumed-clock cost model (CandidateAttainShadow:1220-1230) in which the bits coordinate of every run, including breaking-oracle runs, is clockFun p, the steps consumed at the empty oracle, while actions count the actual run's queries. This premise is stronger than P-N2/P-N3 because the bits coordinate does not measure the run whose queries are counted (clockFun is independent of O in costFun :1227); the text is silent on whether that counts as the priced bits coordinate of the counted run.

Per-candidate verdicts, never averaged: N2 UNDECIDABLE-FROM-TEXT (P-N2 missing); N3 UNDECIDABLE-FROM-TEXT (P-N3 missing); N4 UNDECIDABLE-FROM-TEXT (P-N4 missing). VARIANT-SPEC-CHANGE on staging/clock grounds: rejected for each by (a) and (b). FILLER under RUN 1607: not granted for any, pending the named premise; no filler claim made.

Cost if wrong: labelling a candidate FILLER without P-N2/P-N3/P-N4 would record our modelling choice as RUN 1607 text (a spec change masquerading as a receipt, the RUN 1617 Q3 fence); labelling it SPEC-CHANGE on staging grounds would record a prohibition the staged-Q text does not contain. Undoable: yes, both labels are documentation; the candidates' kernel facts are unchanged either way. Reversed by: a maintainer premise adopting P-N2, P-N3 or P-N4 (then FILLER at TM-mirrored grade), or a textual premise, found by search, that RUN 1607 fixes a clock form incompatible with the named function (then VARIANT-SPEC-CHANGE on that stated ground).

## ANCHOR

record/TETHER_VPVNP_TRANSFER_RECORD.md:24457 (RUN 1607), :24460 (RUN 1610), :24467 (RUN 1617); papers/room_ch_answer_shape_junction.md:224-232; papers/room_ck_phase_transition.md:86, :211-218; lean/SlotIIAtom.lean:79-89, :189-202, :611-613, :635-659, :688-722; lean/CandidateAttainShadow.lean:512, :1220-1230, :1601, :2031-2155, :2189-2226, :2430-2535; papers/candidates_item1/ledger.md:6-15, :55-57; papers/loop_slotii_subgaps_watson13.md:17-19; papers/loop_slotii_subgaps_watson.md:27.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO FILLER CLAIM BEYOND THE VERDICTS ABOVE. TWO GRADES NEVER MERGED. THE KERNEL IS THE ARBITER.
