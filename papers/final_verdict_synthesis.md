# Final verdict synthesis: the slot-(ii) programme

DECIDES: if a clock class is listed DERIVED or NOT-ATTAINABLE below, the
attainability question for that class is closed at the stated grade; if it
is listed UNKNOWN, no further spectra pass decides it and the named lemma
is the deciding experiment.
HOURS: one synthesis pass over landed records only; no new kernel work.
PRIOR CASE: papers/clock_grouping_coverage.md (adb72887), the five-group
coverage synthesis this record supersedes in completeness but not in
mechanism grouping.
ANALOGUE: n/a (synthesis of kernel records; world sources are cited only
where a landed record already opened them).
LIMIT: every claim below is scoped to its named commit; a claim with no
landed commit at the cutoff in the next paragraph is not made.

## WATSON framing

QUESTION: What, in total, did the slot-(ii) programme establish, class by
class and candidate by candidate, and what remains open?

DOMAIN CENSUS (programme actors, before any figure line is chosen):
R: one slot (ii) relation, read at several grades; arity varies by grade
(SlotData cost pair, TM code plus fuel, beta-clocked code plus input,
circuit plus coding); symmetry: the two currencies (bits, queries) are
never summed and are not interchangeable; scale: spec sentence, kernel
theorem, loop record, programme.
- Spec text: actors RUN 1607/1610/1617 sentences; currency: adopted
  premises; anchor: record/TETHER_VPVNP_TRANSFER_RECORD.md RUN rows.
- Core formalization: actors SlotIIAtom sections 0-38; currency: kernel
  receipts (EXIT=0, axiom audits); anchor: lean/SlotIIAtom.lean at HEAD.
- Clock-class rooms: actors attainability provers and refuters per clock
  family; currency: empty spectra, oracle witnesses, separations;
  anchor: SquaredBoundShadow, BothCollapseShadow, CandidateAttainShadow
  and sisters as cited per claim.
- Checker rooms: actors finite-table and TM2 machine builders; currency:
  TMConstructivePoly and TM2ConstructivePoly exhibits; anchor:
  FiniteTableCheckerShadow, TM2TableShadow.
- Bridge rooms: actors Circ instantiation, BridgeData transfer, coding
  rooms; currency: B0-B3 field receipts; anchor: BridgeInstShadow,
  BridgeTransferShadow, BridgeCodingShadow.
- Williams source room: actors opened papers and bibliographies;
  currency: verified-opened text; anchor:
  papers/loop_williams_sources_01.md (c0ccf72b).
- Labelling room: actors premise attackers and the EXT-G adoption;
  currency: undecidable-from-text verdicts and adopted sentences;
  anchor: papers/loop_labelling_watson_02.md (2786f0ea),
  papers/loop_labelling_watson_03.md (eb9a995c).
Order by dependency (Fig 3 shape, stated in words): spec text first,
then core slot, then clock attainability, then candidates, then
checkers, then the circuit bridge, then labelling over all of it.

TETHER (primary, verbatim):
- Fig 6 :32 "An instrument is not built from a description. It is
  improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions.
  Underivable: go outside. Unreachable-at-budget: the term is already
  in the closure and was not found, so the remedy is more search, not
  another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make
  the sought-for shape an ORDINARY TERM. Write down what an answer
  would look like, bind it, and let it accrue a residual like anything
  else. Then the preference is refusable by the same test as everything
  else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with Fig 6 :32
and Fig 8 :40-42. TRIANGULATED. Use, per line: Fig 6 :32 classifies this
synthesis as an improvement of returning instruments (the landed
records), not a description built from scratch. Fig 8 :40-42 separates
the proved impossibilities (underivable at their stated grades) from
the persistence questions (unreachable so far: named inductions owed,
not new atoms). Fig 5 :65-66 licenses binding each verdict, candidate
and gap below as an ordinary named term with a commit citation, so
each can be refused by the same test as everything else.
WORLD: none opened this pass. Outside sources enter only through
landed records that opened them (Williams sources, c0ccf72b;
bridgecoding_02 STOC retry, f68967f5).

VERDICT: the synthesis itself. Per section below, never averaged.

CUTOFF AND PENDING MATERIAL. Landed cutoff for every claim below:
HEAD f68967f59a6fc84ccd519a70201ea1bc56699af6 (f68967f5, bridgecoding_02).
Working-tree modifications present at synthesis start in
lean/BothCollapseShadow.lean, lean/BridgeCodingShadow.lean,
lean/BridgeTransferShadow.lean and lean/SlotIIAtom.lean, and untracked
scratch files under lean/, are PENDING-RUNNING-ROOM (session field name
unknown to this room) and are used as fact nowhere below.

## 1. The spec and what was formalized

SlotIIAtom (lean/SlotIIAtom.lean at HEAD f68967f5; axiom grades in the
file header: sections 0-10 no axioms or propext only, sections 11-38
the project-standard trio propext, Classical.choice, Quot.sound, with
0 sorryAx throughout as audited per section):

- Sections 0-7, the conditional package: SlotData with
  anti-trivialization fields (two distinct algorithms, nonconstant
  cost, nonzero cheap f), checks 1, 2, 4, 5, 6, 7 proved simultaneously
  (SlotData.slotII_all), boundary pricing, differing closures,
  scalarization unfaithful (commits ba146f79 v3 and predecessors;
  docs/slot_ii_atom.html checks table).
- Section 8: named gaps GAP_CLAUSE3 and GAP_REAL_PPT stated as gaps,
  not data (ba146f79).
- Sections 9, 9b, 9c, clause-3 grades: Baker-Gill-Solovay
  relativization, Razborov-Rudich natural proofs (Large plus
  usefulness), Aaronson-Wigderson algebrization ported as
  oracle-behavior predicates over OracleSlot, with breaking witnesses
  as data (BarrierFree.all_three); RR constructivity at TM grade is
  the grade Section 11 onward builds (d993ec54 v4; 83a14ab3 v5).
- Sections 10-12: the real-PPT reduction to exhibiting one
  TMBarrierSlot over OCode x Nat (TMBarrierSlot.tm_code_all), with
  necessity theorems (oracle-dependent cost, non-large violator,
  non-factoring algebraic access) (83a14ab3 v5; 0b81a773 v7).
- Sections 13-14: the FormalPapers TM2 bridge (BoolOracleFinTM2,
  query-free oracle independence, TM2ClockedIn monotonicity) and
  TM2 query counting inside statements (stepAuxQ, tmStepQ_fst) plus
  the TMConstructive predicate (b6607b6a v6; 0b81a773 v7).
- Sections 15-17: query-free OCode independence in general, the
  simulation half-bridge identifying the section 11 evaluator with
  Mathlib evaln on embed codes and on all query-free codes via
  erasure, TMConstructive.of_code and of_eval_code reductions, and
  the factorization impossibility bound (1e5bb523 v8; a9b77271 v9;
  02c72d5e v10).
- Sections 18-21: TM2 compilation base cases (zero, succ), the TC
  checker exhibit for the zero-pair property at code grade (section
  19) and at TM2 grade (section 20), and succ composed with succ
  (16f95e46 v11; 9680b1e1 v12; 2a73f2bf v13; 0493800e v14).
- Sections 22, 26, 27, 28: translation into Mathlib's ToPartrec basis,
  in file order fragment (section 22), prec (section 26), rfind'
  (section 27), left/right/pair plus totality (section 28);
  translateCodeExt_total and tm2_execute_translateCodeExt close route
  (b) simulation completeness for every Nat code (967e21b6 v15;
  7540ff2b v19; 884b13d4 v20; bba3ad48 v18).
- Sections 23-25: TM2 equality and le checkers, and polytime
  constructivity TMConstructivePoly with the zero-pair exhibit at
  quartic bound (4f99db01, db4fedbc v16; 97a9d5c7 v17).
- Sections 29-34, checkers: section 29 poly-grade of_code_poly and
  query-free erase bridges; section 30 prec/rfind' fuel invariants at
  code grade; section 31 the invented TM2ConstructivePoly predicate
  with zero-pair, eq, le exhibits at linear bounds; section 32 the
  CONDITIONAL TM2-to-OCode bridge (TM2SimByOCode as named hypothesis,
  checkerTM2 instance); section 33 concrete OCode-grade eq/le codes
  at polynomial fuel; section 34 simulation instances for eq/le and
  proved one-direction translations for the three concrete properties
  (bba3ad48-era CheckerBridges increments 1e8626b9 through 868f6d19,
  a7c20986, 04fc6057; merged into SlotIIAtom as sections 29-34 by
  0cdde80f).
- Section 35, code-grade emptiness: TMBarrierSlot as defined (single
  global fuel) is empty, no_tmBarrierSlot (339578e1 port; scoped in
  section 2 below).
- Sections 36-38, candidates: TM-BETA slot form and candidateN2Beta
  (0e06119d), candidateN3Beta at the size clock (070c0b91),
  candidateN4Consumed at the consumed clock (e45d7c1f). These are
  replayed in SlotIIAtom, not only in shadows.

## 2. Impossibility results

Three landed impossibilities, each scoped to its grade. None is a
claim about P versus NP.

- SIM grade, section 35 (SlotIIAtom at HEAD, theorem no_tmBarrierSlot
  at section 35; port commit 339578e1): the single-fuel TMBarrierSlot
  of sections 10-12 is empty. Pump codes attain every (fuel, q) pair
  at the empty oracle, contradicting the breaking requirement under
  that one-fuel cost model. Scope stated in the section 35 header:
  this is a fact about the single-fuel modelling choice, not about
  slot (ii) under beta clocks (section 36 claims nothing here) and
  not about RUN 1607 text.
- TM2, both conventions (papers/loop_tm2slot_01.md, 763451ee): the
  invented TM2BarrierSlot2 is empty under the cap-sentinel convention
  and under the halt-only (0,0) convention alike. EvalB2 projects
  exactly on (value, queries) with the bits correction (consumed
  versus allotted; loopPair 4 versus 256), non-halting machines are
  total under both conventions, pump machines halt, and the replayed
  pump attains the breaking pair at the empty oracle.
- Universal TM2-to-OCode simulation is false over arbitrary encodings
  (papers/loop_tm2toocode_01.md, 725dc8c4): not_forall_tm2SimByOCode.
  A head-copy Fin2 query-free machine on a halting encoding would
  decide the halting problem via ComputablePred.halting_problem.
  Consequence: section 32's TM2SimByOCode hypothesis, quantified
  over arbitrary encodings as an existence claim, is refuted as
  stated; the restricted-encoding plus polynomial-time compiler
  lemma is named missing in that record and remains unlanded at
  cutoff. Sections 32-34 conditional and instance-level bridges are
  unaffected (0cdde80f; 04fc6057; a7c20986).

## 3. Attainability classification by clock class

Vocabulary: AttainableBreaking means every oracle-attained
(clock, queries) pair is empty-attained at that clock (the A4
condition of the coverage schema, item1_06/07); Full means every
query count at every positive clock value is empty-attained;
RichPad is the padded-pump richness condition of richness_01
(7874a92a), which implies attainability, with the converse proved
only in the classes named. GAP-PERSISTS means gap points at
arbitrarily large clock values; DERIVED-ABOVE-B0 means attainability
proved above an explicit bound B0.

| Clock class | Verdict | Citation |
| --- | --- | --- |
| Constant | DERIVED: attainable, RichPad holds (RichPad_const; pumpRich_const) | loop_richness_01 (7874a92a); loop_codeclock_01 (c5f32ed0) |
| Input-only f(x) | Breaking attainability UNCONDITIONAL for all f (fiber separation impossible: oracle guard-dead at inputs at or above the clock fiber). Full iff RichPad iff a sub-clock witness exists. Per family: x+2, 2x, periodic x%3+2, constant at least 1 hold; x, x^2, spike-at-1 fail full/RichPad at c=1 while breaking holds | loop_inputclock_01 (e680923a) |
| Code-only (any kappa(code)) | Class theorem: breaking attainable iff NOT fiber-separated; full iff spectrum-rich. Per-clock verdict is exactly the separation test | loop_codeclock_01 (c5f32ed0) |
| Size kappa = s | NOT attainable: separated, empty-unattainable gap (4,4) over all size-4 codes; evasion barrier at size clock | item1_08 (456ea0ea); loop_richness_01 (7874a92a) RichPad failure |
| Powers 2^s and s^2 | NOT attainable in general: gap (16,4) at s=4, where both clocks equal 16; empty spectrum at s=4 is {0,1,2,3,5} against oracle {0,1,2,3,4,5,6,8,9}. Corrects item1_13 exactness phrasing | loop_saturation_01 (49fcdd93) |
| Consumed (evalB2 steps) | NOT attainable: empty queries bounded by the consumed clock itself while the loop code attains 16 oracle queries at consumed clock 4, gap (4,16) | item1_11 (8ef35a34); loop_consumedcand_02 (a7fd227b) per-point cells |
| Natural s+x+1 (linear both) | NOT attainable: gap (3,2) complete over all codes at clock value 3 (clock3_complete, clock3_gap). RichPad fails (collapse_01). Arbitrary-large persistence beyond the proved point: UNKNOWN (no proved family, no saturation bound; clock_grouping_coverage adb72887 records general both-dependence status as pending empty-bound lemmas) | item1_14 (a39eea76); loop_collapse_01 (6c11c742) |
| Combined linear s+2x, 2s+x | NOT attainable: proved gaps (4,4) at s+2x and (4,2) at 2s+x. Persistence UNKNOWN all five combined clocks of combinedclock_01, empty-bound lemma named per clock | loop_combinedclock_01 (ccb3ae04) |
| Squared (s+x+1)^2 and (s+x)^2 | NOT attainable: sq1 gaps (9,2), (16,3), (25,4), (36,7), (49,7); sq0 gap (4,2). General persistence UNKNOWN both clocks. Deciding lemma: EmptyPhi-iter, the iterated empty-hitting-time bound (within-block solvability proved only at depths 0/1/cf4; succ/comp normal form is the named blocker). Empirical spectra: no crossing found, sq1 k=8..16 (FULL exact empty k=8..11; s at most 10 exact k=12..16, s at least 11 genetic-algorithm lower bounds; gadget gaps 14/14/25/17/9/36/27/30/7), kernel witnesses in SqSpectraShadow | loop_combinedclock_01 (ccb3ae04); loop_sqbound_15 (ca571908); loop_sqspectra_01 (c23086f1); loop_sqbound_04 (e115d936) EmptyPhi-iter statement |
| Product s*(x+1) | NOT attainable: proved gaps (4,4) and (5,4). General persistence UNKNOWN. Deciding lemmas as landed: EmptyBoundProd and OracleBoundProd rank forms (collapse_03), sharpened in collapse_16 to the same-fuel PsiU3m2 repair at the comp-clamp term (PsiU3 monotonicity refuted at the comp term; PsiU3m max-prefix repair monotone but still bound-form crossing; EBT3 at most PsiU3m refuted). Empirical spectra: no crossing at tested d at least 1, product d=0..12 (FULL exact d0=2 equals altQ, the only saturation; d1=5 below 7; d2=17 below 22; d at least 3 lower bounds far below the altQ exponential) | loop_combinedclock_01 (ccb3ae04); loop_collapse_02 (6c11c742); loop_collapse_03 (3392a828); loop_collapse_16 (5af4ff1b); loop_sqspectra_01 (c23086f1) |
| TM2 steps (scoped runQ model) | Attainability DERIVED at the scoped steps-to-halt cost model (popChainTM padding, tm2_attainable_breaking); therefore the TM2 barrier slot is EMPTY under both tested conventions (section 2) | item1_10 (34d35f38); loop_tm2slot_01 (763451ee) |
| Minimal fuel kappa_min | Attainability DERIVED (attainableMin_derived: pump at kappa_min minus 1 realises every q), but the clock is checker-inadmissible: no OCode checker computes kappa_min at any bound (halting problem), so no checker-grade content. Kappa_min is incomparable with consumed both ways, and the consumed gap (4,16) collapses to (1,0) at this clock | loop_minfuel_01 (d0cfbd41) |

Two persistence inductions remain open, one per squared and product
families, exactly as named in the table: EmptyPhi-iter for the
squared clocks (ca571908; e115d936) and the PsiU3m2 comp-clamp term
with OracleBoundProd for product (5af4ff1b; 3392a828). Bound-form
crossing in both programmes is proved not to be saturation
(loop_collapse_16, 5af4ff1b; loop_collapse_09 lesson recorded there):
every closed-form bound tried so far crosses altQ while actual
families stay below, and the empirical spectra (c23086f1) found no
crossing at any tested k or d at least 1.

## 4. Candidates

All candidates below are kernel-green in one instance each. None is
claimed as filler under RUN 1607 alone. EXT-G (generic existential
beta extension beside RUN 1607, not its text) was adopted 2026-12-21
at user direction (eb9a995c); the RUN1607-original label for every
candidate remains UNDECIDABLE-FROM-TEXT (2786f0ea), where premises
P-N2*, P-N3*, P-N4* are sharpened to single sentences and generic G*
(a named total machine-computed oracle-independent beta(p)) implies
all three while each instance implies none (2786f0ea; eb9a995c
section 4 grade analysis: conservative at SlotData and Oracle
grades, genuine widening only at TM grade via TM-BETA).

| Candidate | Beta / clock | False-set, f, N | Fields status | Checker grades landed | Labelling |
| --- | --- | --- | --- | --- | --- |
| N2 (candidateN2Beta, SlotIIAtom section 36) | clockNat3 = size+input+1 | {(1,0),(3,2)}, f=(1,0), N=6 | All TMBetaBarrierSlot fields kernel-green in one instance (0e06119d port; item1_17 8de1d698 shadow complete) | OCode TMConstructivePoly: finite-table instantiation C=16 at degree-8 tablePoly (fintable_02, 76def80e). TM2: object-level via reject bridge, p=X+1, steps a+b+2 (tm2table_02, 8d4cedec) | FILLER-UNDER-EXTENDED-SPEC (EXT-G+P-N2*); RUN1607-original UNDECIDABLE (eb9a995c; 2786f0ea) |
| N3 (candidateN3Beta, section 37) | sizeClock | {(0,1),(4,4)}, f=(0,1), N=9 | All fields kernel-green in one instance (070c0b91 port; item1_18 32449efd, native dependency removed item1_20 8e973983) | OCode: C=26, checker native-free (76def80e). TM2: object-level tm2ConstructivePoly_candidateN3, p=X+1, steps a+b+2 (tm2table_03, 7ea65dfe) | EXT-G+P-N3*; RUN1607-original UNDECIDABLE (eb9a995c) |
| N4 (candidateN4Consumed, section 38) | consumed clockFun (evalB2) | {(0,1),(4,16)}, f=(0,1), N=21 | All ConsumedBetaBarrierSlot fields kernel-green in one instance (e45d7c1f port; item1_18 32449efd; evaluator evalB2A consumedcand_03 baa0b9af) | OCode: C=262 (76def80e). TM2: finite false-set instantiation (tm2table_02, 8d4cedec) | EXT-G+P-N4* with evaluator clause named; EXT-G alone does NOT cover N4 at TM grade (eb9a995c). RUN1607-original UNDECIDABLE |
| Product (productCandidate, shadow) | prodClock = s*(x+1) | {(0,1),(4,4)}, f=(0,1), N=9 | All TMBetaBarrierSlot fields kernel-green in one shadow instance; universal via kernel prodK4_empty_ne representation split (6928fa21) | No concrete product finite-table checker record landed at cutoff; only the generic finite false-set corollaries exist (fintable_03 78747a13; tm2table_04 2c83daa1 preparatory) | FILLER-UNDER-EXTENDED-SPEC (EXT-G+P-prod*) only (6928fa21); RUN1607-original undecidable by the same labelling_02 argument (2786f0ea) |
| Sq1 and sq0 (candidateSq1Beta, candidateSq0Beta, shadow) | (s+x+1)^2 and (s+x)^2 | sq1 {(0,1),(9,2)} N=12; sq0 {(0,1),(4,2)} N=7; f=(0,1) both | All TMBetaBarrierSlot fields kernel-green in shadow instances, gaps by finite constructor cases, 0 native_decide in file (7fa753d4) | No concrete squared finite-table checker record landed at cutoff; generic corollaries as for product (78747a13; 2c83daa1) | CANDIDATE-COMPLETE, FILLER-UNDER-EXTENDED-SPEC (EXT-G+P-sq*) (7fa753d4); RUN1607-original undecidable (2786f0ea) |
| Concrete bridge (bridgeCandidate, shadow) | betaCons = empty-oracle steps (frozen) | {(0,1),(3,6)}, f=(0,1), N=10 | All CircBetaBarrierSlot fields kernel-green at the circuit grade (the section 36 form at circuit mirror); breakRel always-true oracle (3,6); breakAlg AtStarC flips the lazy branch (23b11d0e) | OCode checker for QbBridge: C=41 (fintable_04, 4139bab4). TM2 checker: finite false-set corollary, p=X+1 (tm2table_05, cad5912f). Checker is not candidate completeness (boundary stated in cad5912f) | FILLER-UNDER-EXTENDED-SPEC (EXT-G+P-concrete*) only (23b11d0e); no RUN1607 label |

Per-candidate premise sentences P-N2*/P-N3*/P-N4* are verbatim in
2786f0ea section 3 and eb9a995c section 3. P-prod*, P-sq* and
P-concrete* are the corresponding single-sentence beta/frozen-cost
clauses named in their candidate records (6928fa21; 7fa753d4;
23b11d0e), each under generic G* (2786f0ea).

## 5. Bridge: circuit instantiation to TM grades

Instantiation fields, concrete versus conditional (BridgeInstShadow;
papers/loop_bridgeinst_01.md 4e7aef7b, loop_bridgeinst_02.md
4e79603a):

- Concrete from loop_bridgeinst_01 (4e7aef7b): Circ datatype with
  evalC accounting, frozen-empty-steps betaCons, QbBridge false-set
  {(0,1),(3,6)}, universalBridge and boundedViolatorsBridge kernel,
  CircSAT brute-force satBool complete and sound, size-beta
  full-spectrum obstruction no_break_sizeBeta. TM grounding at that
  point: NO-CONCRETE, named GAP_CIRCUIT_TM_GROUNDING.
- Conditional fields discharged in loop_bridgeinst_02 (4e79603a):
  clamped AevalC on {0,1,2} with AevalC_bool_embed, algCostBridge_bool
  (field B2), breakRelBridge (always-true oracle at branchCirc
  returns (3,6)), breakAlgBridge (AtTwo value-2 agreement, (2,6,7)
  decide), bridgeOracleSlot and bridgeBarrierFree kernel instances,
  with not-relativizing, not-algebrizing, not-natural derived.
  Universal and bounded re-affirmed concrete from _01. TM grounding
  still NO-CONCRETE at _02 (GAP_CIRCUIT_TM_GROUNDING unchanged).

Spectra verdicts per beta (papers/loop_bridgespectra_01.md
2f65588c, hygiene repair loop_bridgespectra_02.md 7cd7657f,
statements unchanged):

- B-size: breaking-attainable, not separated, not full
  (code-only-iff replayed; chain+NOT gadget; RichPadC false).
- B-steps: derived attainable (run-measured region 1<=t, q<=t all
  empty-attained; TM2 padding).
- B-consumed: SEPARATED at the kernel gap (3,6) (branchCirc lazy IF:
  empty steps 3 versus oracle queries 6; fiber bound queries at most
  steps; RichPadC false). This separation is the beta the concrete
  candidate of section 4 occupies.

Transfer T1-T3, fired (papers/loop_bridgetransfer_01.md and _02,
924ca7af; refired _03, 14eaf22d):

- T1 (no_barrier_of_richPad): RichPad at the bridge beta kills any
  concrete barrier instance. Fired verdicts: B-size EMPTY-BY-TRANSFER
  in breaking form (size_no_barrier, RichPadC false proved); B-steps
  EMPTY-BY-TRANSFER, run-measured (steps_no_barrier).
- T2 (separated_shape): finite false-set plus concrete gap transport,
  no impossibility transfer. Fired verdict: B-consumed FORCED-SHAPE
  (consumed_forced_shape, qBridge_forced_shape at gap (3,6)), with
  the sister concrete candidate (23b11d0e, P-concrete*).
- T3 (checker_transfer, plus TM2 variant under named simulation
  hypothesis): transferred under its hypothesis; instantiated in
  _03 modulo the rfl identification below.

B0/B1/B2/B3 status at cutoff:

- B3 (checker agreement): DISCHARGED modulo rfl identification
  (14eaf22d): QbBridge, qBBridgeReplay and qBridge are identical
  lambdas (qBridge_eq_qBBridgeReplay axiom-free); pointwise-Qb
  transport gives tmConstructivePoly_congr_Qb and
  tm2ConstructivePoly_congr_Qb; instantiated forms conditional on
  the named sister checker exhibits (4139bab4 OCode C=41; cad5912f
  TM2).
- B0 (coding retraction): route-a decode_encode DISCHARGED
  (0c0e68c6; replayed in 14eaf22d as b0_decode_encode_circApp).
  Reverse encode_decode still OPEN at cutoff.
- B1, oracle-free fragment: GROUNDED at betaCons (0c0e68c6
  embed_snd_eq_zero; 14eaf22d b1_oracleFree_discharged_circApp).
- B1, oracle fragment at sufficient fuel, ite-free: GROUNDED
  (f68967f5: query-node OCode prog, prog_correct_iteFree and
  prog_tmCost_iteFree, prec combiners via query-free transfer plus
  OEvalnQ_mono). The older (3,6) versus (3,0) mismatch blocks only
  the query-free embed route (oracle-as-input bitOf), not this route.
- B1 at frozen bridgeBeta with eval preservation: OBSTRUCTED for
  every coding (f68967f5: fuel1_eval, fuel-1 evaluations depend only
  on oracle bit 0; no_evalPreserving_at_betaCons by a two-oracle
  adversary at oracleLeaf k; concrete prog_oracleLeaf2_beta_gap).
  This is an impossibility at the frozen fuel, not a search gap.
- B1 lazy iteC exactness: OPEN (f68967f5: eager prog arm exists;
  lazy query exactness not claimed; no prec/rfind combinator in the
  landed set achieves it).
- B2 (algCost bool-embedding): PROVED in sister (924ca7af citing
  4e79603a algCostBridge_bool).
- Full BridgeData tmCost grade: CONDITIONAL on the oracle fragment
  and the B0 reverse (14eaf22d), now sharpened by f68967f5 to:
  sufficient-fuel ite-free grounded, frozen-beta impossible with
  eval preservation, lazy iteC open, B0 reverse open.

Williams sources, verified and corrected
(papers/loop_williams_sources_01.md, c0ccf72b), and the frontier gap:

- Three supplied arXiv IDs were wrong and are corrected: 1005.3052
  (Risaliti et al., astrophysics), 1711.06347 (plant location),
  1212.0953 (Albrecht multiverse) opened and identified as different
  papers; corrected sources verified-opened (CCC11/JACM14 Williams
  ACC paper, ECCC TR17-188/STOC18, arXiv:1212.1891 Natural Proofs
  Versus Derandomization). The survey ECCC NOT-FOUND item corrected
  to CCC14/ICM14. Princeton addendum, Toronto notes, Simons talk
  verified-opened; Grewal-Kumar arXiv:2408.16406 verified-opened;
  cslib-frontier issues #889 and #13025 verified-opened with the
  local November snapshot scoped (threshold clause landed per issue
  #15860; local snapshot predates it). Experimental Proof
  Exploration: NOT-FOUND under the searches named, never ABSENT.
- Quoted implication shapes (Thm 1.3 and Thm 3.2 of the opened
  Williams paper) are recorded in c0ccf72b as conditional-external
  skeleton input only (WilliamsSourceNotes, CONDITIONAL-EXTERNAL).
- Frontier named gap: STOC 2026 TC0 primary text was NOT opened in
  room at c0ccf72b (ECCC maintenance page, ACM wall) and the retry
  at f68967f5 was still blocked in-room (ACM fetch fail, ECCC
  maintenance verbatim). Theorems 1.1 and 1.2 therefore stand as
  USER-SUPPLIED-VERBATIM conditional-external skeleton fields only
  (Stoc2026Thm11Hyp carrying the E^NP caveat over the shadow size
  function; Stoc2026Thm12Hyp over CappTimeShape), provenance not
  upgraded (f68967f5). No verified STOC2026 theorem text exists in
  this programme at cutoff; the named gap is primary-source access,
  and the E^NP membership caveat is part of the supplied statement,
  not a derivation here.

## 6. Minimum covering set

Current minimum: 7 slots (papers/clock_grouping_coverage.md,
adb72887): {constant, input-generic, code-separation, linear-both,
product-both, consumed, TM2-steps}. Three are generic theorems
(constant, input-generic, code-separation), TM2-steps derived,
consumed a singleton mechanism, and linear-both versus product-both
the genuinely open pair. Squared clocks are rescaled linear clocks
for covering purposes except where the clock depends on the
(size, input) split rather than the sum (adb72887 G3 note); product
is that split-dependent case.

RichPad-level collapse is proved, attainability-level collapse is
not: every both-clock tested fails RichPad by the one size-excess
mechanism (6c11c742, loop_collapse_01), but RichPad failure is
necessary-side evidence only (converse unproved in general,
6c11c742 REMAINING).

Collapse condition, stated as landed in loop_collapse_02 (6c11c742):
persistence for both linear and product clocks collapses slots 4
and 5 into one both-class (minimum 6); persistence for one and
saturation for the other separates them (minimum 7 stands, product
named as the separator). Deciding lemmas, named:

- Product side: EmptyBoundProd plus OracleBoundProd inductions
  (6c11c742; rank forms 3392a828, with missing steps M1
  head-sensitive rfind bound, M2 empty prec value bound, M3 empty
  interval-filling), sharpened at cutoff to the same-fuel PsiU3m2
  comp-clamp repair (5af4ff1b: PsiU3m2 definition by WF lex measure;
  EBT3 at most PsiU3m2 as one named subgoal).
- Linear side: the empty-bound lemma of combinedclock_01 (ccb3ae04)
  specialised per linear clock, with the squared rescaling governed
  by EmptyPhi-iter (ca571908; e115d936) where the squared clock is
  the representative.

Until one side of that pair lands, the minimum stays 7
(6c11c742; 5af4ff1b header: minimum stays 7).

## 7. Honest headline and what remains open

Headline: this programme is a classification of satisfiability of
the attainability condition A4 by clock class, with kernel-checked
candidates under an explicitly adopted extended spec. It has no
P=NP or P!=NP consequence, and no circuit lower bound is claimed
anywhere below. Every loop record cited carries that footer
(e.g. f68967f5; c23086f1; 763451ee; 725dc8c4), and the
conditional Williams skeleton is conditional-external input only
(c0ccf72b; f68967f5), never a derived lower bound.

What remains open at cutoff:

1. Two persistence inductions: EmptyPhi-iter for the squared clocks
   (ca571908; within-block solvability at depths 0/1/cf4 only,
   succ/comp normal form the blocker) and the product induction
   (PsiU3m2 comp-clamp term, 5af4ff1b; OracleBoundProd rank forms,
   3392a828). Empirical spectra to date show no crossing
   (c23086f1: sq1 k=8..16, product d=0..12).
2. Lazy iteC exact query counting for the bridge coding (f68967f5:
   eager arm only; exact lazy form OPEN).
3. B0 reverse direction encode_decode (14eaf22d: route-a
   decode_encode discharged, reverse still OPEN).
4. Native chunks in SquaredBoundShadow: at HEAD f68967f5 the
   committed file contains exactly one native_decide chunk,
   sq1K64_table at line 1183 of the HEAD file (sole remaining native
   chunk per ca571908; kernel decide measured stuck at Nat.unpair
   literals). Discrepancy recorded: the synthesis brief for this
   pass spoke of 2 native chunks; the landed file at cutoff has 1,
   and SquaredBoundShadow is unmodified in the working tree at
   synthesis start, so a second chunk, if any, belongs to a
   PENDING-RUNNING-ROOM and is not a landed fact here.
5. STOC 2026 primary text access for the frontier gap of section 5
   (f68967f5: still blocked in-room; Thm 1.1/1.2
   user-supplied-verbatim only, with the E^NP caveat).
6. Concrete finite-table checker instantiations for the product and
   squared candidates (section 4: generic corollaries landed at
   78747a13 and 2c83daa1; concrete prod/sq checker records not
   landed at cutoff).
7. The restricted-encoding TM2-to-OCode compiler lemma named
   missing by 725dc8c4 (universal over arbitrary encodings is false).

No claim in sections 1-6 rests on any PENDING-RUNNING-ROOM material
named in the cutoff paragraph. P VS NP: OPEN. NO CIRCUIT LOWER
BOUND. THE KERNEL IS THE ARBITER.

## Addendum 2026-12-21 (refresh to HEAD 67b44a6b)

Scope: this addendum appends landed results committed after the
original cutoff f68967f5 and before HEAD
67b44a6b6f84106a5cd13dcc0327ef1a39731d55. Sections 1-7 above are
history at that cutoff and are not rewritten; where an addendum item
supersedes a section 1-7 statement, the superseded statement is named
and the landed replacement cited. Commits between 50b44721 (the
original synthesis) and HEAD, all verified by git rev-parse:
77f7b9f5, 3ac59771, 45de792f, d35937e2, aeb8a0b6, 0c3e3e41,
ac0a0dae, 67b44a6b. Working-tree modifications and untracked slice
and scratch files present at refresh start (including
lean/BothCollapseShadow.lean modified and lean/PhiSlice2-4.lean,
SqMinQB and SqTestCls files untracked) are PENDING-RUNNING-ROOM
(session field name unknown to this room) and are used as fact
nowhere below; banked clockfree slices enter only through their
landed commits aeb8a0b6, 0c3e3e41 and ac0a0dae.

### A1. Section 39: TM2 emptiness now in the main file

The TM2 impossibility of section 2 above is no longer shadow-only.
SlotIIAtom section 39 (at HEAD, line 6870 onward; port commit
77f7b9f5, record papers/loop_slotii_integration_04.md) contains
TM2BarrierSlot2 with no_tm2BarrierSlot2 (cap-sentinel convention)
and TM2BarrierSlot2H with no_tm2BarrierSlot2H (halt-only
convention), both empty, replaying tm2_attainable_pos and
runQ_halt_stable from the shadow source tm2slot_01 (763451ee, cited
in section 2). Verification recorded at 77f7b9f5: lake build
SlotIIAtom EXIT=0, standard trio on the named theorems, 0 sorryAx,
no native. Scope unchanged from section 2: the section 39 header
states the TM2 simultaneous form is empty under both non-halting
conventions, complements section 35 code-grade emptiness, and does
not contradict sections 36-38, which are TM-BETA variant forms.
No filler claim changed (77f7b9f5).

### A2. B1 trichotomy, final form at cutoff

Section 5 above left the lazy iteC arm OPEN with an eager arm only
(f68967f5). The landed refinement, in order:

- Ite-free at sufficient fuel: GROUNDED (f68967f5,
  prog_correct_iteFree and prog_tmCost_iteFree via query-node
  programs). Replayed at CircApp grade in bridgetransfer_04
  (3ac59771: SufficientFuelGrounded structure with
  sufficientFuel_prog, conditional labels preserved).
- Frozen bridgeBeta with eval preservation: OBSTRUCTED for every
  coding (f68967f5, fuel1_eval and
  no_evalPreserving_at_betaCons; replayed as b1_frozen_impossible
  in 3ac59771). Unchanged from section 5.
- Lazy iteC: CHARACTERIZED for the prec-based coding progL, not
  closed in general. Bridgecoding_03 salvage (45de792f,
  papers/loop_bridgecoding_03.md) banked progL with progL_correct,
  lazyQ_eq_of_iteElseFree (else-oracle-free fragment exact),
  progL_tmCost_exact at sufficient fuel on that fragment, and
  progL_leak_at_leakCirc (named leak witness outside the fragment).
  Bridgecoding_04 (67b44a6b, papers/loop_bridgecoding_04.md) makes
  the leak the whole story for this coding: leakQ is an explicit
  recursive gap term, lazyQ_eq_evalC_add_leak proves progL queries
  equal lazy evalC queries plus leakQ, leakQ_eq_zero_iff and
  progL_exact_iff_leakZeroAt prove pointwise exactness holds if
  and only if the pointwise recursive condition leakZeroAt holds,
  leakQ_eq_zero_of_iteElseFree proves the structural fragment
  iteElseFree is sufficient, and
  leakQ_zero_not_imp_iteElseFree refutes its necessity (a
  constant-false-condition witness with leakQ = 0 everywhere but
  iteElseFree false). Not claimed at 67b44a6b: a general
  impossibility for arbitrary codings; the traced prefix invariant
  is open and only the prec-family leak is proved (loop_03 leak
  witness). Bridgetransfer_04 (3ac59771) names this residue
  GAP_LAZY_ITEC as a hypothesis field; read together, the pair is:
  progL lazy exactness is characterized exactly by leakZeroAt, and
  a general all-codings obstruction or a leak-free lazy coding
  remains unlanded.

### A3. B0 reverse: refuted globally for prog, proved on its image

Section 5 above left encode_decode OPEN (14eaf22d). Landed verdict
(67b44a6b, bridgecoding_04 TASK 2, building on loop_03 section 10
named there): for the OCode-valued prog coding with
encodeProg p := (prog p.2 p.1, 0), every program in the image has
head .zero or .comp (prog_head, with constNat_head). The global
reverse is REFUTED: encodeProg_not_surjective (no decode satisfies
encodeProg (decode q) = q for all q; witness any .rfind' headed
code) and encodeProg_no_retraction (no retraction by
assignment-bit collisions). The on-image reverse is PROVED:
encodeProg_decode_on_image gives a decode, by choice on the range,
with encodeProg (decode q) = q for q in the range of encodeProg.
Consequence stated at 67b44a6b: BridgeData B0 as stated (two-sided
retraction on all of OCode x Nat) is unfilled for the prog coding;
for the Nat coding the reverse holds on-range only
(encode_decode_on_image). A computable OCode-valued B0 coding with
two-sided retraction on a named sublanguage is the named remaining
form (67b44a6b REMAINING).

### A4. B3: discharged at both grades, confirmation only

No change of substance from section 5: B3 was discharged modulo
the rfl identification at 14eaf22d conditional on the sister
checker exhibits, and both exhibits are landed concrete records
predating the original cutoff (fintable_04, 4139bab4, OCode grade
C=41 for QbBridge; tm2table_05, cad5912f, TM2 grade). The
bridgetransfer_04 salvage (3ac59771) replays the CircApp prog and
frozen-beta machinery with conditional labels preserved and banks
no B3 regression; the rfl identification itself is the
bridgetransfer_03 result (14eaf22d), not a loop_04 result, and is
cited as such here.

### A5. Candidates: no new candidate landed since the original cutoff

The product candidate (6928fa21), the squared candidates sq1 and
sq0 (7fa753d4) and the concrete bridge candidate (23b11d0e, with
bridgeinst_01 4e7aef7b and bridgeinst_02 4e79603a) all predate
f68967f5 and were already tabled in section 4; the spectra hygiene
repair (7cd7657f) likewise predates the cutoff. Between 50b44721
and HEAD 67b44a6b the only commits are the eight listed in the
scope paragraph, and none is a new candidate: section 4's table
stands unchanged at this refresh, including the noted absence of
concrete finite-table checker instantiations for the product and
squared candidates (generic corollaries 78747a13 and 2c83daa1 only).

### A6. Remaining open list, refreshed

1. Squared persistence: UNKNOWN. Deciding lemma remains
   EmptyPhi-iter (section 3). Latest landed sqbound record at HEAD
   is sqbound_15 (ca571908); no sqbound_16 or later record is
   landed at 67b44a6b. Within-block solvability stands at depths
   0/1/cf4 with the succ/comp normal form blocker (ca571908).
2. Product persistence: UNKNOWN. Deciding induction remains the
   same-fuel PsiU3m2 closed form (section 3, 5af4ff1b). Refresh:
   collapse_17 salvage (d35937e2, papers/loop_collapse_17.md)
   banked the green prefix of BothCollapseShadow through
   PsiU3m2_zero_le_phi3form (same-fuel definitions,
   PsiU3m2_prec_eq, leaf/query/succ cases, fuel-1 case including
   rfind' via stopIdx). The PsiU3m2_le_phi3form_aux induction is
   NOT banked: missing rfind' case, prec cf-term at snd at least 1,
   and the omega step at hsum are recorded as the exact residue,
   with the room splice preserved in a backup patch outside the
   repo. Remaining lemma unchanged: same-fuel PsiU3m2 closed form
   plus PsiU3m2_le_phi3form, then Phi versus altQ (d35937e2).
   Minimum covering set stays 7 (d35937e2).
3. Clock-free Phi crash bisection: the refresh brief's "slice1
   banked, beyond-slice1 not banked" is superseded by landed
   commits. Slice 1 banked at aeb8a0b6 (first 815 lines, EXIT=0
   twice, papers/loop_clockfreephi_01.md). Slice 2 banked at
   0c3e3e41 (2992 lines through PhiRec soundness, EXIT=0
   serialized, crash region narrowed to strictly after line 2992
   of the pre-salvage file; memory-contention diagnosis recorded,
   papers/loop_clockfreephi_02.md). Slice 3 banked at ac0a0dae
   (3683 lines through the Phi minimum with eval_empty_le_Phi
   soundness and the precTower4/rfindNest squared-clock crossings,
   EXIT=0 serialized, papers/loop_clockfreephi_03.md). What
   remains unbanked is only the tail after slice 3: the
   product-clock section (pair_ge_add, LB_mono_d_succ,
   crossCode/sqCode2, prod_cross_d7) and the persistence tail,
   lines 3684-3997 of the pre-salvage file, with PhiSlice4 the
   named next slice under the serialized-build protocol
   (ac0a0dae). No claim change: clock-free Phi unification open,
   persistence UNKNOWN both clocks, minimum stays 7 (ac0a0dae).
   Note recorded in ac0a0dae: the slice-3 Phi bound-form still
   crosses the squared gadgets on precTower4 while actual empty
   tmCost there is 0, bound-form crossing not saturation.
4. Native chunks in SquaredBoundShadow: refreshed per the latest
   landed sqbound records (sqbound_15, ca571908, is latest at
   HEAD; sqbound_14, d9fb4790, before it). sq0K16_oracle is
   KERNEL since sqbound_14 (d9fb4790: sq0K16_oracle_kernel by
   symbolic prec rounds induction, native chunk 2 removed at that
   commit; sq0K16_table kernel since sqbound_12, 29b22a0e). The
   sole remaining native chunk in the committed file at HEAD is
   sq1K64_table (native_decide at line 1183 of the HEAD file;
   kernel decide measured stuck on Nat.unpair literals,
   ca571908 audit surface). This confirms the section 7 item 4
   count of one and closes the oracle half of the brief's former
   two-chunk wording.
5. Lazy iteC in general form and B0 two-sided coding: as A2 and A3
   (leakZeroAt characterization landed at 67b44a6b; general
   traced-prefix obstruction open; BridgeData B0 unfilled for
   prog, on-image reverse only).
6. STOC 2026: unchanged. No record landed since f68967f5 alters
   the status: Theorems 1.1/1.2 remain USER-SUPPLIED-VERBATIM
   conditional-external skeleton fields with the E^NP caveat
   (f68967f5), and the bridgecoding_03/04, bridgetransfer_04,
   collapse_17 and clockfreephi records landed since make no
   STOC claim (grep of those records at this refresh: no STOC
   text). Primary text remains not opened in-room.

Postscript landed during this refresh (after the 67b44a6b cutoff,
before push): collapse_18 (784e9a3f, Lean-only commit, no loop
record landed at time of writing) completes
PsiU3m2_le_phi3form_aux over all constructors (rfind' stopIdx sum,
prec snd-chain, comp clamped) plus PsiU3m2_le_phi3form and the
PsiU3m2m wrapper (mono, bound, Kbound) with altQ bound-form
crossing, kernel per its commit message. This supersedes item 2
above at HEAD 784e9a3f: the splice is now banked. Product
persistence remains UNKNOWN: the crossing is bound-form only
(collapse_16 lesson, 5af4ff1b), and no EBT3-at-most-PsiU3m2 or
actual saturation family is claimed in 784e9a3f.

Docs note: the final paragraph of docs/slot_ii_atom.html as landed
at 50b44721 stated lazy iteC exactness and the B0 reverse direction
simply as open at cutoff f68967f5. Items A2 and A3 above supersede
that wording (characterized-by-leakQ and globally-refuted-for-prog
respectively), so the docs paragraph is minimally edited at this
refresh to say so; its cutoff clause now points to this addendum.

P VS NP: OPEN. NO CIRCUIT LOWER BOUND. THE KERNEL IS THE ARBITER.

## Addendum 2 on 2026-12-21 (refresh to HEAD dac00c13)

Scope: append-only. Cutoff is HEAD
dac00c1305039dace09549f9c3ec51ff6ca64912. The first addendum above
(cutoff 67b44a6b, salvaged with its postscript at 0af589f3 after
this room died mid-refresh) is history and is not rewritten, except
that its collapse_18 postscript is corrected in item B3 below by
the later landed collapse_18 record. Commits landed since
67b44a6b and cited here, all verified by git rev-parse: 784e9a3f,
732beec8 (this synthesis, first addendum), 10117a2b, 26faf1a3,
01aeaa7d, c980af70, 3653e3da, 361cbb31, 5149de69, c144ded7,
3dfb86d9, d89ea7ac, 6fa7f0f7, ea497b75, 6d0be5d0, db1331e4,
d4cae34d, dac00c13, and 5f485e66 (sqbound_14 salvage integrate,
sq1K64 sole native chunk reaffirmed there). Untracked
lean/PhiSlice2-6 files in the tree at this refresh start are
PENDING-RUNNING-ROOM (session field name unknown here) and are
used as fact nowhere below; clockfree claims enter only through
landed commits. Anything landing after dac00c13 during this
refresh is likewise pending for this addendum, by the same cutoff
discipline that produced the first addendum postscript.

### B1. Main-file ports: sections 39-42

Section 39 (TM2 emptiness in SlotIIAtom) was already addendum item
A1 at the 67b44a6b cutoff (77f7b9f5) and stands. Sections 40-42
now port the remaining candidates into the main file, ending their
shadow-only status from original section 4:

- Section 40, product candidate (commit c980af70, record
  papers/loop_slotii_integration_05.md): productCandidate :
  TMBetaBarrierSlot in SlotIIAtom, beta = prodClock = size*(x+1),
  false-set {(0,1),(4,4)}, f=(0,1), N=9, replayed from
  ProductCandidateShadow. Lake build EXIT=0, standard trio,
  0 sorryAx (c980af70). Label unchanged: FILLER-UNDER-EXTENDED-SPEC
  (EXT-G+P-prod*) only.
- Section 41, squared candidates (commit 01aeaa7d, record
  papers/loop_slotii_integration_06.md): candidateSq1Beta
  (beta=(s+x+1)^2, false-set {(0,1),(9,2)}, N=12) and
  candidateSq0Beta (beta=(s+x)^2, false-set {(0,1),(4,2)}, N=7)
  as TMBetaBarrierSlot instances in SlotIIAtom, replayed from
  SquaredCandidateShadow reusing section 36 machinery; gap points
  (9,2)/(4,2) by kernel case analyses. EXIT=0, standard trio,
  0 sorryAx (01aeaa7d). Labels unchanged:
  FILLER-UNDER-EXTENDED-SPEC (EXT-G+P-sq1* resp. P-sq0*);
  RUN 1607-original UNDECIDABLE-FROM-TEXT.
- Section 42, bridge candidate (commit 26faf1a3, record
  papers/loop_slotii_integration_07.md): CircBetaBarrierSlot and
  bridgeCandidate replayed verbatim from BridgeCandidateShadow
  into SlotIIAtom at betaCons (frozen-empty steps), false-set
  {(0,1),(3,6)}, f=(0,1), N=10, AtStarC breakAlg; gap (3,6) by
  steps_pos plus queries_le_steps. EXIT=0, bridgeCandidate
  standard trio, witnesses axiom-free (26faf1a3). Label unchanged:
  FILLER-UNDER-EXTENDED-SPEC (EXT-G+P-concrete*) only. Caveat
  carried in the section 42 header from the shadow: the evaluator
  is replayed from the BridgeSpectraShadow stand-in via
  BridgeCandidateShadow; if a different evaluator (e.g. eager IF)
  were adopted, the (3,6) witness would need rechecking
  (loop_slotii_integration_07.md).

No checker-grade change follows from these ports: sections 40-41
are candidate instances, not finite-table checker instantiations,
and section 5/A4 checker status (concrete bridge Qb checkers at
4139bab4 and cad5912f; product/squared concrete checkers not
landed) stands unchanged at this cutoff.

### B2. B1 trichotomy, refined final form

Addendum A2 stated: ite-free grounded at sufficient fuel, frozen
obstructed, lazy iteC characterized for progL by leakZeroAt with
the general gap open. Two landed records refine the third arm
without closing it in general:

- Bridgecoding_05 (361cbb31, papers/loop_bridgecoding_05.md):
  traced-prefix obstruction proved for two named coding classes.
  precSel_exact_imp: in the prec-selector class (base = else
  branch, step ignoring the base result at the prec input,
  arbitrary subcodes), exactness at a node forces the condition
  false or the else branch's lazy queries zero there.
  eagerSel_exact_imp: in the eager-pair class with arbitrary
  combiner, exactness forces the unchosen branch's queries to
  vanish. progL's iteC arm is a prec selector by rfl
  (progL_iteC_eq_precSel) and is not exact at leakCirc
  (precSel_not_exactAt_leakCirc). Explicitly NOT covered: arbitrary-step
  prec, rfind-headed, and non-compositional codings; the
  all-codings obstruction remains OPEN, narrowed to those shapes
  (361cbb31 VERDICT). The prec-family leak is generalized
  pointwise (leakQ_pos_iteC_iff, CanLeak,
  precLeakFamily leakQ = 2 for all k) and is decidable by an exact
  finite search (leakPossibleDec iff some oracle and assignment
  give leakQ above 0); the naive syntactic sufficient condition
  unreachableElseCirc is refuted (361cbb31).
- Bridgetransfer_05 (3653e3da, papers/loop_bridgetransfer_05.md):
  the leak characterization is replayed at BridgeData grade
  (b1_lazy_characterization, b1_lazy_tmCost_at_leakZeroAt at
  sufficient fuel, lazy_forced_shape_exact_iff) and the per-beta
  verdicts are refired unchanged: size and steps
  EMPTY-BY-TRANSFER, consumed FORCED-SHAPE with the candidate
  standing under P-concrete* and not under frozen tmCost B1.
  B1-frozen-impossible unchanged. The B0 table there records:
  Nat coding decode_encode plus on-image reverse proved, prog
  image heads {.zero,.comp}, prog global surjectivity and
  retraction refuted, on-image reverse by choice, global
  encode_decode for prog OPEN in the sense of A3 (refuted as a
  two-sided retraction on all of OCode x Nat).

Final form at this cutoff: (i) ite-free discharged at sufficient
fuel; (ii) frozen-beta tmCost with eval preservation impossible
for every coding; (iii) lazy iteC exact for progL exactly on
leakZeroAt points, obstructed for the prec-selector and eager-pair
classes by traced-prefix counting, decidable per circuit by
leakPossibleDec, and open for arbitrary codings outside those
classes. No all-codings impossibility is claimed anywhere.

### B3. Product side: collapse_18 refutation, collapse_19 envelope

Correction to the first addendum postscript: it reported
784e9a3f (Lean-only) as completing PsiU3m2_le_phi3form_aux and
noted no EBT3 claim. The later landed collapse_18 record
(10117a2b, papers/loop_collapse_18.md) proves the auxiliary
induction and the PsiU3m2m wrapper AND refutes EBT3 at most
PsiU3m2 and EBT3 at most PsiU3m2m at the comp clamp (kernel
counterexamples; the loop_16 prec-cf instance now matches
PsiU3m2 = EBT3 = 13). Product persistence there remained open
only at the named comp-envelope term; minimum stays 7
(10117a2b).

Collapse_19 (commits 6d0be5d0, ea497b75, 6fa7f0f7, db1331e4,
d4cae34d; record dac00c13, papers/loop_collapse_19.md) closes that
comp-envelope term by changing the cap, not by proving actual
saturation: a vBoundU/snd envelope lemma is proved, PsiU3m2v2 is
defined unclamped, and EBT3 at most PsiU3m2v2 is proved for all
fuels, codes and inputs (ea497b75; dac00c13 VERDICT). The loop_18
counterexample instance is charged by the envelope (24 or more,
kernel). The Phi-exact-v2 cap then SATURATES in bound form:
cap attainments at least altQ infinitely often at K=3d+4
(pair-tower family, d=2s+1 at least 5; d4cae34d), while actual
tmCost on that same family is (K,0) by guard failure, kernel
(d4cae34d; dac00c13 VERDICT). General all-codes actual below altQ
is NOT proved; the exact remaining term is a sharp
successful-trajectory bound below Phi3form/U scale (dac00c13
VERDICT and REMAINING). Product persistence (actual gap) is
therefore unchanged UNKNOWN, and the minimum covering set stays
7 (dac00c13). Bound-form saturation of the v2 cap must not be
read as actual saturation: this is the collapse_16 lesson
(5af4ff1b) firing again on the repaired envelope.

### B4. Squared side: sqbound_16 verdicts

Sqbound_16 (Lean commits 5149de69, c144ded7, 3dfb86d9; record
d89ea7ac, papers/loop_sqbound_16.md) isolates the squared
blocker further without closing it. Proved: H for
zero/query/left/right/succ; H(comp cf succ) at HitBound1 level as
a shift and H(comp left/right succ) at HitBound2 as tight
singleton bounds; H(pair cf cg) only for cd0 components, leaves
and named instances, with general simultaneous solvability now
REFUTED as a free composition (succ-pair disjoint counterexample,
rfind' returning none at every tested pair); H(prec cf query)
with fuel-uniform seed, general cg open; H(rfind' cf) at the
sqbound_07 triangular shapes plus the one-step prec-query case
(d89ea7ac VERDICT). Depth-1 and cf4 families now carry
clock-units GAP-PERSISTS statements both clocks (depth-1 for
m at least 4, cf4 for m at least 64, actual zero-set gaps below
gadget values at fuel k^2; 3dfb86d9) - these are proved families
below the gadget, not a general persistence theorem. Both
squared clocks: persistence UNKNOWN, DERIVED-ABOVE-B0 not earned,
squared slot unresolved in the minimum-7 set (d89ea7ac VERDICT).
Remaining lemma isolated to simultaneous solvability for general
straight pairs (cannot follow from component bounds alone, per
the D4 counterexample) and general H(comp)/H(prec cf cg). This is
the EmptyPhi-iter successor form of section 3's named lemma.

### B5. Native chunks and clockfree status at this cutoff

SquaredBoundShadow native inventory at HEAD dac00c13: exactly one
native_decide token, at sq1K64_table (line about 1183), untouched
by sqbound_16 (d89ea7ac D7; also reaffirmed in the sqbound_14
salvage integrate 5f485e66). sq0K16_oracle and sq0K16_table
remain kernel (d9fb4790 and 29b22a0e; see A6 item 4). No other
native chunk is landed in that file at this cutoff.

ClockFreePhi at this cutoff: the last landed clockfree commit is
still ac0a0dae (slice 3 banked, EXIT=0 serialized). Slices 1-3
stand banked as in A6 item 3 (aeb8a0b6, 0c3e3e41, ac0a0dae); the
product-clock section and persistence tail after slice 3 remain
unbanked at dac00c13. Slice files beyond slice 3 present untracked
in the tree at this refresh start are PENDING-RUNNING-ROOM, not
landed facts, and no slice-4-or-later build result is claimed here.

STOC 2026: unchanged at this cutoff. None of the records landed
since f68967f5 (bridgecoding_03/04/05, bridgetransfer_04/05,
collapse_18/19, sqbound_16, integration_05/06/07) contains STOC
theorem text (grep at this refresh: no STOC hits in those
records); Theorems 1.1/1.2 remain USER-SUPPLIED-VERBATIM
conditional-external skeleton fields with the E^NP caveat
(f68967f5), primary text still not opened in-room.

Docs note: the docs final paragraph as salvaged at 0af589f3
already pointed to the first addendum; its open-list wording
(PsiU3m2 closed form landed, bound-form crossing only) is now
superseded in detail by B3 (EBT3 domination proved only for the
v2 envelope cap, whose attainments saturate while actual tmCost
guard-fails) and its candidate sentence does not yet name the
sections 40-42 main-file ports. The paragraph is therefore
minimally edited at this refresh; no other docs text is touched.

P VS NP: OPEN. NO CIRCUIT LOWER BOUND. THE KERNEL IS THE ARBITER.

## PRE-DRAFTED APPENDIX (added 2026-12-21, loop_synthesis_prep_01): final-verdict branches, NOT YET VERDICTS

Status of this appendix: PRE-DRAFTED ONLY. Nothing below is a verdict.
No branch wording below may be quoted as a landed result. Integration
after a landing is mechanical only if the full-test protocol in section
P2 passes in full and the placeholders are filled from landed theorem
names; until then every branch sentence is conditional in form and in
fact. Drafted against Addendum 2 above (cutoff dac00c13) and the loop
records loop_sqbound_16, loop_collapse_19, loop_clockfreephi_06,
loop_bridgecoding_05, loop_bridgetransfer_05 and
loop_slotii_integration_05/06/07. Post-cutoff fragments checked at prep
time (clockfree slices 4 to 6 banked, collapse_20, sqbound_17 sections
1 to 3) decide neither persistence outcome: persistence stays UNKNOWN
in both clocks and the minimum stays 7 in those records, so no branch
below is unconditional today.

### P0. The two pending outcomes, defined for integration use

- Squared outcome (clocks (s+x+1)^2 and (s+x)^2, the rescaled
  sum-type both-clocks, slot 4 representative in section 6 above):
  GAP-PERSISTS means gap points at arbitrarily large clock values in
  clock units (the EmptyPhi-iter successor form ending at general
  straight-pair simultaneous solvability and general H(comp) and
  H(prec cf cg), loop_sqbound_16 VERDICT). SATURATES-BY-DEPTH means a
  landed actual theorem of DERIVED-ABOVE-B0 form: beyond an explicit
  bound stated in the theorem, empty spectra attain the oracle gadget
  values at every depth. Bound-form crossing alone is neither outcome
  (collapse_16 lesson, section 3 above; loop_sqbound_16 D6 note).
- Product outcome (clock s*(x+1), slot 5): GAP-PERSISTS means actual
  gap points at arbitrarily large K (loop_collapse_19 REMAINING: a
  sharp successful-trajectory bound below Phi3form/U scale deciding
  all-codes tmCost below altQ at K=3d+4). SATURATES means actual
  saturation above an explicit bound stated in the theorem (empty
  spectra coincide with oracle spectra above that bound). Attainments
  of a cap at or above altQ are bound-form saturation only and do not
  fill the product placeholder (loop_collapse_19 D4/D5: the v2 cap
  saturates on failed trajectories while actual tmCost on the same
  family is (K,0) by guard failure).
- Squared theorems are read at slot 4 only through the rescaling
  noted in papers/clock_grouping_coverage.md G3 (monotone rescaling
  of the bits coordinate preserves attainability status; squared is
  a function of the linear clock alone, product is not). If a landed
  squared theorem covers only one of the two squared clocks, the
  integration step records that scope explicitly and does not extend
  the wording to the other clock.

### P1. Branch table and exact draft final-paragraph wording

Placeholders, to be filled only from landed theorem names and their
stated bounds: `{{SQUARED_THEOREM}}`, `{{PRODUCT_THEOREM}}`,
`{{MINSET}}`. `{{MINSET}}` is filled with the covering set named in
the branch sentence (6-slot or 7-slot list from section 6). A branch
collapses slots 4 and 5 into one both-class only when both landed
theorems are stated at both-class grade (covering the sum-type and
product-type clocks in the same outcome form); the protocol in P2
checks the landed statements before `{{MINSET}}` is filled with the
6-slot list. If the theorems land per-clock only, `{{MINSET}}` keeps
the 7-slot list and the integration record states why. This guard is
part of every branch below and is not optional.

Branch PP (squared GAP-PERSISTS and product GAP-PERSISTS), draft
wording IF both land at both-class grade:

> Final verdict, conditional on `{{SQUARED_THEOREM}}` and
> `{{PRODUCT_THEOREM}}` passing protocol P2 in full: the squared
> clocks GAP-PERSISTS (`{{SQUARED_THEOREM}}`) and the product clock
> GAP-PERSISTS (`{{PRODUCT_THEOREM}}`); slots 4 and 5 collapse into
> one both-class and the minimum covering set is `{{MINSET}}` (6
> slots: constant, input-generic, code-separation, both-class,
> consumed, TM2-steps).

Branch PS (squared GAP-PERSISTS and product SATURATES), draft
wording IF both land:

> Final verdict, conditional on `{{SQUARED_THEOREM}}` and
> `{{PRODUCT_THEOREM}}` passing protocol P2 in full: the squared
> clocks GAP-PERSISTS (`{{SQUARED_THEOREM}}`) while the product
> clock SATURATES above the bound in `{{PRODUCT_THEOREM}}`; the
> product clock is the separator between slots 4 and 5 and the
> minimum covering set is `{{MINSET}}` (7 slots: constant,
> input-generic, code-separation, linear-both, product-both,
> consumed, TM2-steps).

Branch SP (squared SATURATES-BY-DEPTH and product GAP-PERSISTS),
draft wording IF both land:

> Final verdict, conditional on `{{SQUARED_THEOREM}}` and
> `{{PRODUCT_THEOREM}}` passing protocol P2 in full: the squared
> clocks SATURATE-BY-DEPTH above the bound in
> `{{SQUARED_THEOREM}}` while the product clock GAP-PERSISTS
> (`{{PRODUCT_THEOREM}}`); the product clock is the separator
> between slots 4 and 5 and the minimum covering set is
> `{{MINSET}}` (7 slots: constant, input-generic, code-separation,
> linear-both, product-both, consumed, TM2-steps).

Branch SS (squared SATURATES-BY-DEPTH and product SATURATES), draft
wording IF both land at both-class grade:

> Final verdict, conditional on `{{SQUARED_THEOREM}}` and
> `{{PRODUCT_THEOREM}}` passing protocol P2 in full: the squared
> clocks SATURATE-BY-DEPTH above the bound in
> `{{SQUARED_THEOREM}}` and the product clock SATURATES above the
> bound in `{{PRODUCT_THEOREM}}`; slots 4 and 5 collapse into one
> both-class and the minimum covering set is `{{MINSET}}` (6 slots:
> constant, input-generic, code-separation, both-class, consumed,
> TM2-steps).

Branch-independent sentences appended after whichever branch
paragraph is selected (exact draft text, no placeholders):

> Bridge residue, final form: B1 stands as a trichotomy (ite-free
> grounded at sufficient fuel; frozen bridgeBeta tmCost with eval
> preservation impossible for every coding; lazy iteC exact for
> progL exactly on leakZeroAt points, with pointwise leakQ
> characterization, traced-prefix obstruction proved for the
> prec-selector and eager-pair classes, exact decidable test
> leakPossibleDec, and the all-codings obstruction open for
> arbitrary-step prec, rfind-headed and non-compositional codings;
> loop_bridgecoding_05, loop_bridgetransfer_05). B0 stands as:
> Nat coding decode_encode and on-image reverse proved, prog
> coding global surjectivity and retraction refuted, on-image
> reverse proved by choice, and a global two-sided OCode-valued
> coding open (loop_bridgetransfer_05 section 2). STOC 2026
> Theorems 1.1 and 1.2 remain USER-SUPPLIED-VERBATIM
> conditional-external skeleton fields with the E^NP caveat;
> primary text has not been opened in-room and provenance is not
> upgraded. SquaredBoundShadow carries exactly one native_decide
> chunk, sq1K64_table, untouched by sqbound_16 (loop_sqbound_16
> D7); that chunk is a named residue below, not part of either
> persistence theorem unless its axiom inventory says otherwise.

### P2. Full-test protocol checklist (mandatory before any branch is promoted)

Run serialized, pass-alone, from the lean/ directory. No parallel
lake invocations (memory-contention lesson recorded in
loop_clockfreephi_02 through _06).

1. Build order: SlotIIAtom first (`lake build SlotIIAtom`, EXIT=0),
   then each shadow file containing a cited landing, one at a time
   (at minimum SquaredBoundShadow and BothCollapseShadow, plus
   ClockFreePhiShadow, BridgeCodingShadow, BridgeTransferShadow or
   any file named by the landed theorems). Record EXIT codes.
2. sorryAx grep: search the built files and build output for
   `sorryAx`, `sorry` and `admit`; expected count 0 in source, and
   0 sorryAx in every axiom print.
3. Native token grep, per file: count `native_decide` in each built
   file separately. Expected inventory at integration: exactly 1 in
   SquaredBoundShadow at sq1K64_table (loop_sqbound_16 D7), unless
   the landing removes or replaces that chunk, in which case the
   diff is recorded; 0 in every other built file. Any new native
   token fails the protocol until separately adjudicated.
4. Axiom inventory diff: print axioms for `{{SQUARED_THEOREM}}`,
   `{{PRODUCT_THEOREM}}` and every new theorem they depend on, and
   diff against the synthesis section 2 grades (no axioms or
   propext only at early grades; standard trio propext,
   Classical.choice, Quot.sound at project grade; 0 sorryAx
   throughout). Lean.ofReduceBool anywhere in either theorem's
   inventory fails that branch (the sq1K64_table chunk is the only
   named Lean.ofReduceBool source at cutoff, and neither persistence
   theorem may depend on it).
5. Statement-scope check: read the landed statements. Confirm
   actual (not bound-form) persistence or saturation, the clock(s)
   quantified over, and whether the both-class collapse condition
   in P1 holds before `{{MINSET}}` is filled with 6.
6. Placeholder sweep: after filling, grep this appendix and the
   integration record for `{{`; expected count 0 outside this
   appendix's own placeholder definitions. Mark the appendix
   superseded by the integration addendum; do not edit branch
   wording silently.
7. Docs sweep: only after steps 1 to 6 pass, the final paragraph
   of docs/slot_ii_atom.html may be updated to the selected branch
   paragraph plus the branch-independent sentences. Before that,
   docs stay at the dac00c13 wording.

### P3. What remains open in each branch

In every branch PP, PS, SP and SS, once protocol P2 passes, nothing
mathematical remains open in the attainability classification by
clock class beyond the named residues below. The residues are the
same in all four branches; no branch outcome discharges any of them,
and none of them reopens a landed persistence verdict.

1. B1 in general form: traced-prefix obstruction for arbitrary
   codings (arbitrary-step prec, rfind-headed, non-compositional)
   remains OPEN; proved only for the prec-selector and eager-pair
   classes (loop_bridgecoding_05 VERDICT).
2. B0 as a computable OCode-valued two-sided coding on a named
   sublanguage remains OPEN; on-image reverse only, global prog
   directions refuted (loop_bridgetransfer_05 section 2).
3. sq1K64_table native chunk in SquaredBoundShadow (exactly one
   native_decide token, loop_sqbound_16 D7): kernel-decide stuck on
   Nat.unpair literals; an engineering residue, checked by protocol
   step 4 to be outside both persistence theorems.
4. STOC 2026 primary text access: Theorems 1.1/1.2 remain
   USER-SUPPLIED-VERBATIM conditional-external skeleton fields with
   the E^NP caveat (f68967f5); provenance residue, not a derivation.
5. Concrete finite-table checker instantiations for the product
   and squared candidates: generic corollaries landed, concrete
   records not landed at dac00c13 (Addendum 2 B1 note); checker-grade
   residue, not candidate existence.
6. Restricted-encoding TM2-to-OCode compiler lemma named missing
   in papers/loop_tm2toocode_01.md (725dc8c4); universal over
   arbitrary encodings is false.
7. Clock-free Phi full unification beyond named fragments
   (uniform product crossing family in the PhiRec component beyond
   d=7, persistence beyond the straight-line fragment;
   loop_clockfreephi_06): remains open as an instrument statement
   unless a landed persistence theorem is itself stated clock-free;
   it does not reopen squared or product clock verdicts landed at
   their own clock grades.

P VS NP: OPEN. NO CIRCUIT LOWER BOUND. THE KERNEL IS THE ARBITER.

## PREP (added 2026-12-22, loop_synthesis_prep_02): branch-ready fills, NOT YET VERDICTS

Status: PRE-DRAFTED ONLY, as for P0-P3 above. A1 and A2 are OPEN at
HEAD d13ed57a (verified in loop_synthesis_prep_02 section 1:
sqbound_31 UNKNOWN both clocks; collapse_32 general bound NOT
proved; no sqbound_32 or collapse_33 landed at finish check). No
placeholder below is asserted; fills for unlanded results stay
conditional until the section 4 triggers in loop_synthesis_prep_02
land and protocol P2 passes in full.

Branch fills (exact text in loop_synthesis_prep_02 section 2):
F-SQ-COND substitutes for {{SQUARED_THEOREM}} in PP/PS while A1 is
open (pair_hit_fresh_of_prescribed tower(B) Phi_pair conditional on
a consistent phi, plus unconditional pure-head Phi=m / Phi1(m), cf4
and disjoint cases); F-SQ-SAT in SP/SS only after trigger T-SQ-SAT.
F-PROD-COND substitutes for {{PRODUCT_THEOREM}} in PP/SP while A2 is
open (EnvPrec3 uniformity, precSatCode d0=2, stopSumB_le banked;
Env5sharp2_prec_le_EnvPrec3 NOT landed, 0 hits at HEAD); F-PROD-SAT
in PS/SS only after trigger T-PROD-SAT. {{MINSET}} fills with
F-MIN6 (6 slots: constant, input-generic, code-separation,
both-class, consumed, TM2-steps) iff PP or SS lands at both-class
grade per the clock_grouping_coverage guard quoted in
loop_synthesis_prep_02 section 2.5, else F-MIN7 (7 slots with
linear-both and product-both separate, product named separator).

P2 baselines at HEAD d13ed57a and landing triggers T-SQ-GAP,
T-SQ-SAT, T-PROD-GAP, T-PROD-SAT are measured and named in
loop_synthesis_prep_02 sections 3-4 (incl. the BothCollapseShadow
native baseline correction to P2 step 3). The four branch
paragraphs with fills substituted are in loop_synthesis_prep_02
section 2.6. Nothing in this PREP section upgrades any claim.

P VS NP: OPEN. NO CIRCUIT LOWER BOUND. THE KERNEL IS THE ARBITER.

## VERDICT ASSERTED (flipped 2026-12-22, loop_synthesis_verdict_02): P VS NP scope

History note (preserved): this section was added as
VERDICT-DRAFT-CONDITIONAL by loop_synthesis_verdict_01, when
htierA and htransfer were still hypotheses of
bridge_equiv_prog_instance_v3 at HEAD b87bb7e9. The conditional
draft text, triggers and baselines of that pass stand unchanged
in papers/loop_synthesis_verdict_01.md sections 2-4. The flip to
ASSERTED below is licensed only by the landings and the scoped
P2 full test recorded in papers/loop_synthesis_verdict_02.md
(HEAD 7ae61d9b, all 16 critical-set builds EXIT=0 via the build
slot); if P2 had failed on any file, this section would have
stayed conditional with the exact error recorded instead.

### P VS NP scope (asserted)

Theorem, verbatim by name: `bridge_equiv_prog_instance_v4`
(lean/BridgeEquivShadow.lean line 4893 at HEAD 7ae61d9b). It has
zero hypotheses: epsilon, htierA and htransfer are bound by
existentials inside the statement (lines 4894-4900), and the
proof supplies them from tierAPinHypV3_postBump and
accThrSepTransferHyp_clone_postBump applied through
bridge_equiv_prog_instance_v3 (lines 4913-4916).

The five conjuncts, in plain words:
1. Size emptiness: no oracle/input makes the size candidate
   bridgeCandidateSize report false under its oracle cost.
2. Steps emptiness: no oracle/input makes the steps candidate
   bridgeCandidateSteps report false under its oracle cost.
3. Consumed forced shape: bridgeCandidateConsumed has the
   consumed forced shape (ConsumedForcedShape).
4. Separation: SepACC0Thr (Language Bool) at the clone lambdas,
   i.e. not every language L in Cslib.Complexity.NQuasiP (with
   encBits encoding) lies in Cslib.Circuits.Boolean.ACC0Thr
   (lines 4907-4910; SepACC0Thr defined lines 80-82).
5. Checker consequence (B3): every SlotData S whose Qb equals
   progMinBridgeOnImage.Qb is TMConstructivePoly (line 4911).

Discharge chain: bump 25de0394 (v4.37.0 pins, R1 Hill locals
vendored, PaperLib rename) gives tierAPinHypV3_postBump
(htierA discharged: slot437/thrImportable437/formalPapers437 at
True plus the decider binding); t4SepACC0Thr_postBump 0514f07c
gives the hierarchy step at the clone instantiation, and
transfer_of_hierarchyStep (via transfer_iff_hierarchyStep, the
T4 direction) gives htransfer; bridgeequiv_05 7ae61d9b assembles
bridge_equiv_prog_instance_v4 from these. Axiom audit line from
the P2 BridgeEquivShadow build log: 'BridgeEquivShadow.
bridge_equiv_prog_instance_v4' depends on axioms: [propext,
Classical.choice, Quot.sound] (standard trio, no sorryAx, no
Lean.ofReduceBool).

Residue, verbatim: Tc0OpenHyp carried per S3 (named open
hypothesis shape, openStatement field, no instance claimed;
BLOCKED-ON-FRONTIER acceptable endpoint). CappThrThr12Hyp named
fields per S1 (estimate/err/runtime/err_tendsto_zero/accurate/
exponent_saving, each a named hypothesis field, no instance
claimed, Tier B in-repo formalization not required). eps0
evalSatT instantiation form: evalSatT is instantiated as
fun c => cloneGuard9 eps0 0 c /\ evalRaw9 1 c with eps0 the
existential witness from the clone decider (bridgeequiv_05 G4
residual, verbatim; no fake rfl identification claimed).

### CLASSIFICATION scope (not asserted complete)

The classification verdict is NOT claimed complete in this
section, and nothing above discharges it. Open post-verdict
fill-ins per loop_synthesis_prep_02 triggers: A1 squared
persistence (succ depth at least 2 term), A2 product persistence
(numeric majorant term), clockfree residuals R1-R4, and the
sq1K64_table native chunk. The PP/PS/SP/SS fills stay
conditional until T-SQ-GAP/T-SQ-SAT/T-PROD-GAP/T-PROD-SAT land.
Scopes stay separate: the asserted P VS NP scope above fills no
classification placeholder.

P VS NP: scoped verdict asserted as bridge_equiv_prog_instance_v4
above; no claim beyond its five conjuncts. NO CIRCUIT LOWER BOUND
beyond the SepACC0Thr conjunct. THE KERNEL IS THE ARBITER.

