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
