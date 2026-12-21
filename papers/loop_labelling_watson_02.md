# WATSON loop labelling_02: attacking premises P-N2 / P-N3 / P-N4

DECIDES: if any banked text grounds or refutes a clock premise, that premise is decided; if none does, each premise is sharpened to the weakest single sentence that would decide it.
HOURS: one document pass (record windows, named papers, lean design lines); held apart from what it tells us.
PRIOR CASE: loop_labelling_watson_01 (170ee1cf): N2/N3/N4 UNDECIDABLE-FROM-TEXT, spec-change rejected, premises P-N2/P-N3/P-N4 named.
ANALOGUE: n/a (text derivation pass; no world source opened).
LIMIT: no P=NP/P!=NP claim, no circuit lower bound, no filler claim beyond verdicts below; no lean edits this pass.

QUESTION (effect terms): RUN 1607 binds slot (ii) with ALL PPT quantification, action currency, pricing at the boundary, and unsummed bits+actions, but names no clock. Does any banked text fix the bits coordinate enough to admit or refute "bits := clockNat3 / sizeClock / clockFun respectively" without a new maintainer sentence? If not, what is the weakest sentence that would?

DOMAIN CENSUS (per premise, before verdicts; actors code/input/clock/Qb/oracle; currencies bits/actions unsummed; anchor RUN lines):

- P-N2 (natural clock): actor pair p=(code,input); beta(p)=codeSize(code)+input+1 (lean/CandidateAttainShadow.lean:1601, re-read loop_01); cost=tmCost at beta(p), actions=queries; anchor RUN 1607 :24457 part 2 (priced at boundary) and part 5 (both currencies priced unsummed).
- P-N3 (size clock): beta(p)=codeSize(code) only (:512); one beta both universal and breaking sides (clockU=clockB, loop_01 census); anchor RUN 1607 :24457, same parts.
- P-N4 (consumed clock): beta(p)=clockFun p, steps consumed by evalB2 at the EMPTY oracle under allotments fuelOf/budgetOf (:1214-1223, re-read this pass); costFun(O,p)=(clockFun p, queries of the O run) (:1226-1230), so beta is independent of O by construction; anchor RUN 1607 :24457 plus the breakRel/breakAlg side conditions (non-empty oracles) in SlotIIAtom TMBarrierSlot fields.

Partition, not union: three beta functions, three verdicts, never averaged. Order by dependency: textual constraint first, derivation attempt second, sharpened premise last.

## 1. EXHAUSTIVE TEXT SEARCH (actually read this pass)

Method and scope: record/TETHER_VPVNP_TRANSFER_RECORD.md lines 24440-24480 read by keyword scan (clock/fuel/bits/priced/boundary/action currency/PPT/polynomial); whole-record scans for (slot (ii) AND clock/fuel) and for clock/fuel lines at or after 24000; origin rows RUN 1493 (:24293) and RUN 1494 (:24295) read in full; papers/the_answer_shape_bound.md:7-16, papers/room_ch_answer_shape_junction.md (zero clock/fuel hits by scan), papers/room_bo_typed_gap.md (zero clock/fuel hits; price field at :47, :66, :76), papers/final_corridor_state.md (zero clock/fuel hits; slot (ii) at :34, priced actions at :35), lean/SlotIIAtom.lean:43-89 and :600-669 re-read. Corpus beyond this scope: NOT SEARCHED, never ABSENT.

Findings, quoted:

1. No clock/fuel clause binds slot (ii) anywhere searched. Whole-record scan: zero lines contain both slot (ii) wording and clock/fuel. Neighbourhood 24440-24480: RUN 1607 (:24457) hits only priced/boundary/action currency/PPT; RUN 1610 (:24460) PPT only; RUN 1617 (:24467) no keyword hit in scan (its text is the Q3 staging fence, read loop_01). Final corridor state: "The general-grade premise / slot (ii) ... Formally open; the atom stays OWED" (final_corridor_state.md:34); "Priced actions (R1/R2/R3): the unpriced action coordinate" (:35). No beta anywhere.
2. Origin of the pair, no beta: RUN 1493 (:24293) "Cost := Nat x Nat [bits, actions] kept LITERALLY as the pair", with toy scanBits/tableBits/scanSteps as instances, no canonical bits function. RUN 1494 (:24295) slots: "(i) STATABLE - Q stated without naming the poly-time class; (ii) UNIVERSAL - for every A in the class Q(A), PROVED; (vi) ACTION CURRENCY; (vii) RECORD-BOUNDARY". Answer-shape paper glosses: "(vi) ACTION CURRENCY - Q is stated in what FINDING OUT costs, not in bits" (the_answer_shape_bound.md:14); "(vii) RECORD-BOUNDARY - Q is priced where the record is dropped [memory]" (:15), supported by RUN 1428 (:24293 neighbouring row :24165, "memory is the action currency" via :25 table). Neither gloss fixes beta(p); (vi) if anything de-centres bits (Q stated in finding-out costs, i.e. actions).
3. BO price field, no beta: "Cost is priced via the TwoCurrencies Cost := Nat x Nat, not a scalar" (room_bo_typed_gap.md:47); price row "bits + actions, unsummed, at general grade | neither currency lifts" (:66); "bits for the capture description, actions for the check" (:76). A currency assignment per field, not a clock.
4. Our formalization, explicitly a choice: SlotData cost abstract (:79-89, re-read); tmCost "Fuel exhaustion is marked by the full fuel on the bits coordinate" (:604-609), i.e. bits=ex ante allotment even on failure or early success; "The clock is a field-level design choice: no general clocking theorem for oracle machines is claimed" (:611-613); TMCodeSlot single fuel + tm_consistent (:652-659).
5. Two near-misses, both strain-refused as binding clauses:
   - RUN 1791 (:24645): "composed restricted foralls (oracle-type/fixed-fuel x family-parameter) never become forall over algorithm class". Governs composition of restricted TOY foralls into a class forall. "Fixed-fuel" there qualifies a restricted forall DOMAIN; N2/N3/N4 restrict no domain (pred all True / all p) and put the clock in the cost coordinate. Different quantity; refused as either grounding or refuting any premise.
   - Fig 14 :48-51 via RUN 1554 (:24404) and room_ai (:24): "time is what a clock reads; the clock does not produce time", used there as a filter that a candidate LAW read poly-time cost-ordering as measurement not construction (Fig 1 :27). Governs law-vs-construction, not the semantics of a bits coordinate. Refused as a refutation of P-N4 (see section 2); retained only as the reason P-N4 must be stated explicitly.

Answer to task 1: no banked text in scope fixes beta, even implicitly via boundary, action currency, or PPT standard time. "Priced at boundary" prices f and currency units (SlotIIAtom:86, :206-217 loop_01), "action currency" de-centres bits, PPT gives existence of some polynomial bound per algorithm (section 2) and no canonical choice.

## TETHER (primary, verbatim, before verdicts)

- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." (loop_slotii_subgaps_watson.md:27)
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." (loop_slotii_subgaps_watson13.md:17)
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working." (room_ch_answer_shape_junction.md:74, loop_01)

Classification (Fig 8): a premise-less clock falls on the UNDERIVABLE side within searched scope: the clause is not sitting in the closure unfound (searches in section 1), so more search inside these texts will not produce it; the remedy is outside (a maintainer sentence, section 3). Outside searched scope it remains NOT SEARCHED, never ABSENT (Fig 8 :39 discipline). Fig 6 :32: each beta improves the constant-fuel instrument (bits becomes p-sensitive) while still returning costs; improvement is our modelling act and supplies no premise. Fig 5 :65-66: section 3 binds each premise as an ordinary term; binding accrues the residual, it does not pay it.

Triangulation: three low-overlap lines, one Tether pool (Fig 2 :40). World: none opened; silent by construction.

## 2. DERIVATION ATTEMPTS (per premise, against every constraint found)

Common derivation attempt, fails for all three equally: ALL PPT (RUN 1494 (ii) "for every A in the class") + PPT definition (each A has some polynomial time bound) gives, per A, existence of a bound, hence existence of many clock functions (any poly bound in input, per A). It gives no canonical beta: the bound's exponent/coefficients are A-dependent and unchosen by any banked text, and beta must be one named total function in the structure. Existence of clocks is derivable; identity of the clock is not. All three premises therefore fail derivation at the same step, for different betas.

Constraint tests shared by all three: beta independent of oracle O holds for all three (N2/N3: tmCost fuel parameter; N4: clockFun ignores O at :1227), matching our TM grade form (tm_consistent fuel ex ante, SlotIIAtom:658-659) but that form is our choice, not banked text, so matching it grounds nothing. Cheap f and boundary (bits f/actions f at most 1) are beta-independent in all three instances. Slot (vi) action currency pressures bits-dependence of Qb generally (finite false sets distinguish bits values), equally for single-fuel TMBarrierSlot; not clock-specific, recorded not used.

- P-N2 derivation/refutation attempts: (i) "beta must grow with input because PPT time does" ; no banked growth clause; refused. (ii) "beta=size+input+1 equals A's PPT runtime bound" ; false as stated: it is an evaluator fuel allotment, and exhaustion is marked at full fuel (SlotIIAtom:605-609); most runs price at allotment, not measured runtime. But no banked text requires beta=runtime either; the runtime premise R would also refute our own tmCost target, so R is ours, not text. Result: neither derived nor refuted.
- P-N3 derivation/refutation attempts: (i) "beta independent of input contradicts PPT time bounds / priced-at-boundary memory" ; PPT bounds are per-A existentials over input length; text sets no minimum growth and slot (vii) prices Q at the record boundary, not per-run input reading. Overreading (vii) refused. (ii) "beta=description size matches BO bits-for-capture-description (:76)" ; BO assigns bits currency to the capture description field; it does not identify slot-(ii) cost bits with codeSize. Strain refused as grounding. Result: neither derived nor refuted.
- P-N4 derivation/refutation attempts (stress point): (i) Support attempt: universal side is at empty oracle (universalProofTM, SlotIIAtom:660), and clockFun is defined by the empty run, so beta is anchored exactly where the universal quantifies; break sides then vary only actions. Textual support: none banked states this anchor requirement; SlotIIAtom costO_empty (:267) ties empty cost to cost but permits arbitrary O-dependence elsewhere. (ii) Refutation attempt: beta prices oracle runs by a different run's consumption (loop witness: empty run consumes 4, oracle run making 16 queries consumed strictly more, yet priced (4,16)); Fig 14 clock-reads (section 1.5) is the only near-text and governs laws, not coordinates: strain-refused. (iii) Analogy attempt: tmCost beta is also O-independent and ex ante; clockFun is O-independent and ex post on the empty run. The ex ante/ex post distinction appears in no banked text. Result: neither derived nor refuted; P-N4 needs the explicit sentence below.

## 3. SHARPENING (weakest deciding sentences; cross-dependencies)

Minimal per-premise additions to the spec (one sentence each; denominator clause included because ALL PPT on OCode x Nat is itself uninstantiated by text, loop_01):

- P-N2\*: "For slot (ii), cost(p,O) := tmCost(O, codeSize(code)+input+1) on OCode x Nat is an admissible priced instantiation of Q over ALL PPT, bits and queries unsummed."
- P-N3\*: "For slot (ii), cost(p,O) := tmCost(O, codeSize(code)) on OCode x Nat, one fuel for universal and breaking sides, is an admissible priced instantiation of Q over ALL PPT, bits and queries unsummed."
- P-N4\*: "For slot (ii), cost(p,O) := (steps consumed by the empty-oracle evalB2 run of p at fuelOf/budgetOf, queries of the O run) is an admissible priced instantiation of Q over ALL PPT, bits and queries unsummed."

Generic alternative G\*: "For slot (ii), the bits coordinate may be any named total machine-computed oracle-independent function beta(p)." G\* implies P-N2\*, P-N3\* and P-N4\* (all three betas qualify, including clockFun, which is a total function of p). Each P-\* implies no other P-\*. A syntactic-only premise S ("beta must be an explicit function of codeSize and input") admits P-N2\*/P-N3\* and excludes P-N4\*; S and G\* are different formulations, neither in text. Formulated permissively ("admits") the three are mutually compatible; formulated as uniqueness ("the bits coordinate is") at most one survives. That choice is part of any future adoption and is itself undecided by text.

## VERDICT (per premise, never averaged)

- P-N2: **STILL-UNDECIDABLE-sharpened** to P-N2\* above.
- P-N3: **STILL-UNDECIDABLE-sharpened** to P-N3\* above.
- P-N4: **STILL-UNDECIDABLE-sharpened** to P-N4\* above (explicit empty-oracle-consumed clause unavoidable).

GROUNDED: none (SlotData abstract cost and RUN 1493 pair are our formalizations/spec grammar, not a banked beta). REFUTED: none (no binding constraint found; RUN 1791 and Fig 14 near-misses strain-refused in section 1.5). Cost if wrong: recording any premise as grounded would write our modelling choice into RUN 1607; recording any as refuted would invent a prohibition. Undoable: yes, documentation only. Reversed by: adoption of P-N2\*/P-N3\*/P-N4\* (or G\*), or discovery in NOT SEARCHED scope of a binding beta clause.

## ANCHOR

record/TETHER_VPVNP_TRANSFER_RECORD.md:24165 (RUN 1428), :24293 (RUN 1493), :24295 (RUN 1494), :24404 (RUN 1554), :24457 (RUN 1607), :24460 (RUN 1610), :24467 (RUN 1617), :24645 (RUN 1791); papers/the_answer_shape_bound.md:7-16; papers/room_bo_typed_gap.md:47, :66, :76; papers/final_corridor_state.md:34-35; lean/SlotIIAtom.lean:43-89, :267, :604-613, :635-660; lean/CandidateAttainShadow.lean:512, :1601, :1214-1230; papers/loop_labelling_watson_01.md (premises as first named).

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND. NO FILLER CLAIM BEYOND VERDICTS ABOVE. THE KERNEL IS THE ARBITER.
