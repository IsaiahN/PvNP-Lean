# Loop pathmap_01: recursive path map from current frontier to the two verdicts (records only)

DECIDES: a recursive decomposition of each verdict root into named terms that must be discharged for the parent, down to classified leaves; the longest weighted path to each root; the next 10 loops that maximally shorten the critical paths; and the exact leaf set no Lean loop can close. The two verdict trees are mapped separately and never conflated (see census).
HOURS: one census pass over REMAINING_TASKS.md sections A and B, loop_doppler_retro_01, loop_bridgeequiv_04, loop_tether_structure_01, loop_tc0_candidates_03, loop_boundedquery_01, watson/instructions.txt Doppler section, and the field text of BridgeEquivShadow.lean, BridgeTransferShadow.lean, FrontierPortShadow.lean, FrontierTierShadow.lean; this record. No Lean file edited, no build run (sister rooms active in the same tree at read time; their files were not touched).
PRIOR CASE: REMAINING_TASKS.md (read in full, sections A and B done-when definitions below quoted verbatim); loop_doppler_retro_01 (c876da32, per-blocker gauges, ETAs, disagreements); loop_bridgeequiv_04 (56b76be4, v3 remaining htierA TierAPinHypV3 and htransfer AccThrSepTransferHyp); loop_tether_structure_01 (8102be0f, strata D1-D6); loop_tc0_candidates_03 (2e7af282, frontier C1''-C8''); loop_boundedquery_01 (bibliography mapping, no term closed); HEAD at census start c876da32.
ANALOGUE: syntax-directed fuel annotation and visited-trajectory charging are already banked shapes cited inside the trees; no new analogue is introduced in this room.
LIMIT: this map is a plan, not a proof. No claim is made settling P=NP or P!=NP in either direction, and no leaf marked DISCHARGED below upgrades its parent beyond the record cited. Estimates are instrument readings with their basis stated per edge (Section 6), not evidence of closeness.

## WATSON HEADER: CENSUS FIRST, THEN TETHER

### Domain census (before any figure line is applied)

Actors: the two verdict roots as defined in the documents, the banked loop records in papers/, REMAINING_TASKS.md, and the shadow Lean files that bind the hypothesis shapes. Currency: named open terms (combinatorial), loops (temporal), error specificity (qualitative), stratum depth (spatial). Anchor: kernel evidence (commit hash plus EXIT=0) for discharged leaves, verbatim record text for remaining terms.
Relations: a node is a named term that must be discharged for its parent. Both roots are AND nodes over their children unless a child is marked as an alternative branch (OR). Dependencies run from leaves upward; no verdict below averages across branches.
Verdict roots, quoted from the documents before any decomposition:

- CLASSIFICATION VERDICT (REMAINING_TASKS.md lines 13-15): "CLASSIFICATION VERDICT = slot satisfiability by clock decided + minimum set + synthesis addendum 3 + full test." Its blockers are section A: A1 squared persistence, A2 product persistence, A3 clock-free Phi assembly, A4 minimum covering set decision, A5 native chunk, A6 synthesis addendum 3 plus full test.
- P VS NP VERDICT (REMAINING_TASKS.md lines 355-357): "P VS NP VERDICT completion requires B1-B4 closed in Lean (frontier hypothesis explicitly named if B3c remains external) + final synthesis addendum stating the P vs NP theorem by name with proof-term citation." Its blockers are section B: B1 lazy codings, B2 global coding, B3 frontier tiers (B3a ACC0-THR, B3b THR-THR, B3c full TC0), B4 equivalence theorem, B5 checker residue.
- bridge_equiv_prog_instance_v3 (loop_bridgeequiv_04 lines 126-131) is a conditional chain theorem, NOT either verdict: hypotheses verbatim "(htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk) and (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT memNQuasiPT memACC0ThrT)", conclusion at concrete slots plus SepACC0Thr via htransfer. Discharging htierA and htransfer discharges this theorem's hypotheses; the P VS NP VERDICT additionally needs its synthesis addendum (Section 3, node S).

Dependency order, P VS NP scope: D5 bridge spends D1/D2 outputs; D6 frontier anchors D5 Tier-A fields (tether_structure_01 lines 138-142). CLASSIFICATION scope order D1 -> D4 -> D3 -> D2 is separate and no term below crosses scopes.

### Tether (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: this map improves the worse instrument (retroactive counts in loop_doppler_retro_01) from the residuals the banked records already returned; it builds no gauge from a description of progress. Fig 8 :40-42: leaves are split below into budget-side terms (already in the closure, remedy is search or landing) and outside-closure terms (external text, open mathematics, remedy is import or named hypothesis); the split is the union-horizon computation in Section 8. Fig 5 :65-66: every remaining term is written as an ordinary named term with a done-when shape, so each future loop scores against a term, not against momentum, and each preference (scope rulings in particular) is refusable by name.
Triangulation of the header: triangulated (three lines, low overlap: instrument improvement, budget split, ordinary-term binding).

### Leaf classification and marking conventions

Every leaf carries exactly one class: DISCHARGED (commit hash plus EXIT=0 in the cited record), ENGINEERING (priced loops, named loop), FORMALIZATION (priced loops estimate plus basis), EXTERNAL-BLOCKED (exact blocker named), OPEN-MATH (no known route), SCOPE-DECISION (pending decision named). A node with no decomposition basis is marked UNEXPANDED with the room or loop that would expand it; UNEXPANDED nodes are internal nodes, not leaves, and are counted separately. IN-FLIGHT marks sister work present in the tree but not landed at finish time (Section 9); an IN-FLIGHT leaf is never counted DISCHARGED. Depth: minimum depth 3 on the htransfer and B3b branches, depth 2 elsewhere unless a node is a leaf; roots are depth 0.

## 3. TREE P: P VS NP VERDICT (separate tree, never conflated with Tree C)

Root P0 = P VS NP VERDICT (done-when quoted in census). Children (AND): htierA bundle (H), htransfer (X), B1/B0 coding scope (B), checker and BridgeTransfer fields (C), frontier tiers B3a/B3b/B3c (T), synthesis terminal (S).

### 3.1 H: htierA = TierAPinHypV3 (bridgeequiv_04 lines 107-109, BridgeEquivShadow lines 4476-4479: fields bump + decider)

- H.bump (LockstepBumpHyp, fields slot437 / thrImportable437 / formalPapers437):
  - H1 slot437 in-repo landing at v4.37.0. ENGINEERING, 1 loop (rides H4 landing loop). Basis: slotOk scratch-verified EXIT=0, 6731 jobs, 0 edits (frontierlockstep_01, 1ada2fc2); in-repo landing unattempted.
  - H2 thrImportable437 in-repo landing (both exists_accThrSAT_decider and not_forall_NQuasiP_mem_ACC0Thr resolve). ENGINEERING, rides H1 loop. Basis: ThrCheck scratch EXIT=0, 9705 jobs (1ada2fc2).
  - H3 formalPapers437 PaperLib rename (one bump edit). ENGINEERING, rides H1 loop. Basis: FormalPapers v4.37.0 tag exists upstream renamed PaperLib 7f255308 (bridgeequiv_04 lines 102-103).
  - H4 whole-repo lean/ build at v4.37.0 (denominator 701 files). ENGINEERING, 1-2 loops plus spot-checks. Basis: unmeasured (bridgeequiv_04 lines 104-106); frontierlockstep_02 measurement IN-FLIGHT (Section 9).
- H.decider (AccThrDeciderHyp.exists_decider, BridgeEquivShadow lines 109-113: constants 0<eps<delta<1, 0<c0, decideSAT correctness iff evalSat, runtime bound M*2^(n-c0*n^delta)+M):
  - H5 decider correctness field, clone binding in-repo. ENGINEERING, 1 loop after H1/H2. Basis: endpoint resolves in merged scratch graph (1ada2fc2); clone binding not yet in-repo (bridgeequiv_04 lines 108-109).
  - H6 decider runtime field, clone binding in-repo (same existential, runtime clause). ENGINEERING, rides H5. Basis: as H5.

### 3.2 X: htransfer = AccThrSepTransferHyp (BridgeEquivShadow lines 121-125: single field transfer : AccThrDeciderHyp -> SepACC0Thr)

Decomposition basis: the field text itself. transfer_decomp_01 was NOT landed at census start (no papers/loop_transfer_decomp_01.md; a sister lean/TransferDecompShadow.lean exists in the working tree, IN-FLIGHT, Section 9), so the decomposition below is derived in this room from the field text and corroborated, not discharged, by that in-flight file. Its subterm names TD-T1 to TD-T7 are used here to avoid collision with BridgeTransferShadow T1-T3 (node group C below). PENDING-DECOMP-ROOM: loop_transfer_decomp_01 (landing makes TD-T1/T5/T6-fragment/glue leaves DISCHARGED; until then they are ENGINEERING IN-FLIGHT).

- X0 assembly glue (transfer_of_hierarchyStep, hierarchyStep_of_transfer, transfer_iff_hierarchyStep: htransfer holds iff the hierarchy step TD-T4 holds under the decider hypothesis). ENGINEERING (land the in-flight glue file), 1 loop. IN-FLIGHT.
- X1 TD-T1 guard transport (guarded clone decider, guards topDepth<=d and encLen<=2^(n^eps), transports to guarded satisfiability predicate guarded-and-evalSatRaw; FrontierPortShadow lines 146-151 guards). ENGINEERING, 1 loop. IN-FLIGHT (statement-level proof exists only in the sister file).
- X2 TD-T2 clone decider binding (clone types and guards bound to abstract CircT/inputLen/evalSat; CompInO predicate identified). ENGINEERING, rides H5/H6 binding loop. Basis: scratch resolution measured (1ada2fc2); in-repo binding is the H-bundle landing.
  - Depth 3 under X2: X2a guard predicate identification (topDepth/encLen to abstract guarded). ENGINEERING, rides X2. X2b evalSat predicate identification (clone eval m x 0 folded into evalSat). ENGINEERING, rides X2. (These two are sub-leaves of the X2 leaf at depth 3; X2 counted once in Section 5 totals to avoid double counting the same landing loop.)
- X3 TD-T3 simulation content (the simulation inside the clone decider; de novo route only, replay route discharges it upstream). FORMALIZATION, estimate 2-4 loops replay route, basis: port mapping priced in frontierport_01 (d511c444), no measured in-repo rate. UNEXPANDED below this leaf: internal simulation steps have no banked decomposition; expander is the clone-import loop (loop 5 in Section 7) opening the clone ThrSAT proof in-repo.
- X4 TD-T4 hierarchy step (Williams-method content: fast SAT plus universal containment memNQuasiP -> memACC0Thr yields a contradiction, i.e. subexponential nondeterministic decisions contradicting the nondeterministic time hierarchy; SepACC0Thr is its negation by definition, BridgeEquivShadow line 80 shape):
  - X4a predicate identification (abstract memNQuasiP/memACC0Thr identified with clone NQuasiP/ACC0Thr predicates, so the clone endpoint not_forall_NQuasiP_mem_ACC0Thr applies). ENGINEERING, 1 loop. Basis: endpoint resolves in scratch (1ada2fc2); identification unattempted in-repo.
  - X4b Williams simulation formalization (only if X4a bypass fails: the nondeterministic simulator construction itself). FORMALIZATION, estimate 3-6 loops, basis: no banked shape beyond the statement; retro measured rate 0 inhabitations over bridgeequiv_01-04 (loop_doppler_retro_01 Part 4). UNEXPANDED below this leaf: simulator construction steps unnamed; expander is loop 6 in Section 7 (T4 attempt) or the clone-import loop, whichever first shows whether X4a suffices.
- X5 TD-T5 separation-witness extraction (SepACC0Thr iff exists L in memNQuasiP outside memACC0Thr). DISCHARGED (frontierport_01, d511c444, EXIT=0: nQuasiPSeparation_conditional; also replayed in bridgeequiv shadow).
- X6 TD-T6 runtime/guard conversion (clone runtime bound in n under encoding guard to abstract bound in inputLen):
  - X6a saved-exponent fragment (n - c0*n^delta <= n). ENGINEERING. IN-FLIGHT (only in sister file; not landed).
  - X6b full conversion remainder (encoding-length guard discharged or carried, exponent form matched). FORMALIZATION, 1-2 loops, basis: statement shapes banked (FrontierPortShadow lines 143-151), conversion unattempted.

### 3.3 B: B1 progAll scope and B0 on-image sufficiency

- B1a progAll list-exact on all Circ (progAll_listExactAt). DISCHARGED (bridgecoding_17, 1d1603ae, EXIT=0).
- B1b fuelOf packaged, progAll_tmCost_at_fuelOf at beta=fuelOf input 0, ProgAllBridgeSlot. DISCHARGED (bridgecoding_18, 1ac854fc, EXIT=0; replayed bridgeequiv_04, 56b76be4, EXIT=0).
- B1c GAP_LAZY_GENERAL discharged by progAll (gap_lazy_general_of_progAll). DISCHARGED (bridgeequiv_04, 56b76be4, EXIT=0).
- B1d progAll scope decision (does the single progAll witness at beta=fuelOf suffice for B4, or are arbitrary coding families required, i.e. GAP_LAZY_GENERAL_V3 critical?). SCOPE-DECISION (disagreement D-B1 in loop_doppler_retro_01 Part 3; bridgeequiv_04 lines 79-90). One ruling loop; gates B1e/B1f criticality.
- B1e mod-k uniformity for arbitrary coding families (GAP_LAZY_GENERAL_V3 component 1). FORMALIZATION, class C in retro gauge, measured rate 0 over its 1 naming loop; ETA unbounded at single-witness replay zoom.
- B1f fuel packaging for arbitrary exact codings (V3 component 2). FORMALIZATION, as B1e, rate 0 over 1 loop.
- B1g BridgeData-level progAll instantiation (encode_decode retraction for progAll, B2/B3/B4 fields and RichPad status at beta=fuelOf). FORMALIZATION, estimate 2-3 loops, basis: named not-closed in bridgecoding_18 lines 151-160 and bridgeequiv_04 lines 172-174; retraction is a construction, not a replay.
- B1h minimal fuel (tightening the +50 iteC guard overestimate). ENGINEERING, 1 loop, non-critical (guards are safe overestimates, bridgeequiv_04 lines 84-85).
- B1i tmCost at inputs other than 0. ENGINEERING, 1 loop, critical only if a scope ruling requires it (B1d).
- B0a Nat coding forward decode_encode. DISCHARGED (bridgetransfer_05 table, replayed bridgeequiv_04, 56b76be4, EXIT=0).
- B0b Nat coding on-image reverse encode(decode n)=n on range. DISCHARGED (same replay).
- B0c prog coding on-image reverse by choice. DISCHARGED (same replay).
- B0d prog global surjectivity and forward retraction. DISCHARGED as refutation (b0_encodeProg_not_surjective, b0_encodeProg_no_retraction; permanent for the prog class, do not retry).
- B0e B0 sufficiency scope decision (is on-image B0 enough for the transfer, or is global BridgeData.encode_decode required?). SCOPE-DECISION (REMAINING_TASKS B2 lines 316-320: spawn a global room only if a transfer verdict requires global B0; bridge_equiv_prog_instance_v3 fires on-image without global encode_decode).
- UNEXPANDED node B0f: global OCode-valued coding with both retraction directions, if B0e rules global required. No decomposition basis on file (bridgetransfer_05 line 112: no such coding claimed on any named fragment). Expander: a new coding-class room (invent a class with global retraction), spawned only under that ruling.

### 3.4 C: checker fields and BridgeTransfer T1-T3 (glue theorems, BridgeTransferShadow)

- C1 B3 checker both grades at QbBridge (CheckerOf, tmConstructivePoly_of_checkerOf). DISCHARGED (bridgeequiv_04 lines 114-116, 56b76be4, EXIT=0).
- C2 BT-T3 checker_transfer glue (B3 field -> TMConstructivePoly). DISCHARGED conditional glue (BridgeTransferShadow, replayed in 56b76be4 line).
- C3 TD-T7(i) checker-coding simulation (clone multi-tape decider simulated by OCode checker on Nat.pair c.1 c.2 inputs; AccThrDeciderToCheckerCoding field, FrontierPortShadow lines 235-241). FORMALIZATION, estimate 2-4 loops, basis: frontierport_01 synthesis (d511c444) names it the only field the decider touches beyond B3; rate 0. Sibling of htransfer, not a sub-field (shared decider premise, different conclusion).
- C4 TD-T7(ii) polynomial fuel conversion (clone bound in n under guard to polynomial fuel in c.1+c.2). FORMALIZATION, 1-2 loops, rides C3; basis as C3 (FrontierPortShadow lines 90-98 items (i)-(iii) packed in the coding lemma).
- C5 TD-T7(iii) Qb-versus-satisfiability agreement on decoded circuits. FORMALIZATION, 1 loop, rides C3; basis as C4.
- C6 B5 carrier identification (carrier vs bridgeOracleSlot, slotBridgeQb_Qb_rfl). DISCHARGED (bridgetransfer_03 rfl-identification, via REMAINING_TASKS lines 340-343; replayed bridgeequiv_04 line 116).
- C7 B5 wording verification in synthesis addendum (definitional identification still stated). ENGINEERING, 1 loop, gated by S2.
- C8 B2 costA_bool at AccThr grade (algebraic evaluator agreement). FORMALIZATION, estimate 1-2 loops, basis: frontierport_01 discharge grade notDischarged (FrontierPortShadow lines 79-81, 298-303); no endpoint mentions it.
- C9 B4 status at AccThr grade (RichPad beta or code-only separated for the AccThr betas). FORMALIZATION, estimate 1-2 loops, basis: frontierport_01 grade notDischarged (lines 99-102); at concrete QbBridge slots the status verdicts are already discharged (C10/C11 inputs).
- C10 BT-T1 RichPad glue (RichPad beta -> no concrete barrier, conditional on tm_grounded and encode_decode inputs). DISCHARGED conditional glue (BridgeTransferShadow; concrete-slot verdicts refired none-remaining in 56b76be4, EXIT=0).
- C11 BT-T2 separated_shape glue (code-only separated beta boundary). DISCHARGED conditional glue (same replay).
- C12 B1 frozen-beta grounding form. DISCHARGED as refutation (frozen betas impossible, proved; REMAINING_TASKS B1 footer "PERMANENTLY IMPOSSIBLE -- do not retry"; sufficient-fuel form is B1b).

### 3.5 T: frontier tiers B3a/B3b/B3c

- B3a = H bundle (cross-reference, not double counted): ACC0-THR decision tier port.
- T1 tier scope decision (does Tier A ACC0-THR suffice for the verdict theorem, or is Tier B THR-THR required?). SCOPE-DECISION (bridge_equiv_prog_instance_v3 concludes at Tier A; FrontierTierShadow lines 89-98 map tiers to verdicts without deciding which the verdict needs). Gates T3/T4 criticality.
- T2 B3b primary text acquisition: STOC 2026 Thm 1.1/1.2 (Chen-Tal-Wang, DOI 10.1145/3798129.3800802, pp. 874-885, ECCC TR26-039). EXTERNAL-BLOCKED: exact blocker is fetch access (ACM full text FETCH FAILED, ECCC report page BLOCKED by institute maintenance page, Semantic Scholar abstract OPENED as corroboration only, author homepages opened with no paper text; FrontierTierShadow lines 60-66; 0 acquisitions in 8 cycles per REMAINING_TASKS lines 327-332 and retro Part 2 B3b).
- T3 B3b Thm 1.2 CAPP algorithm formalization (CappThrThrHyp: deterministic estimator for XOR of two THR circuits, error o(1), O(2^(n-n^Omega(eps))))). FORMALIZATION, estimate 3-6 loops after T2, basis: skeleton only (FrontierTierShadow lines 245-264, user-supplied verbatim), no measured rate. UNEXPANDED below this leaf: algorithm steps cannot be decomposed until T2 opens the text; expander is the B3b acquisition loop (loop 4, Section 7) via a changed channel.
- T4 B3b Thm 1.1 lower-bound transfer (ThrThrLowerHyp.transfer: fast CAPP runtime -> NoThrThrSizeShape). FORMALIZATION, estimate 2-4 loops after T2/T3, basis: field shape banked (FrontierTierShadow lines 278-281), Williams-step content as X4b. UNEXPANDED below this leaf for the same reason as T3.
- T5 B3c skeleton as named hypothesis (Tc0OpenHyp / Tc0EstimatorHyp slot, FrontierTC0Shadow). DISCHARGED as bookkeeping skeleton (tc0_candidates_02, aaab5c57, EXIT=0, shape-binding only, no instance; untouched in round 3, 2e7af282). This discharges "carry as named hypothesis", not the mathematics.
- T6 C1'' TC0 root accuracy (exact potential equals the estimator problem itself, MissingLemma_PotentialIsEstimator_d; cheap potential bias 0.1 nested thresholds, delta_r>0 at fixed order). OPEN-MATH (tc0_03 lines 323-331; dichotomy proved, stratum exhausted).
- T7 C2'' general block pattern weights at sub-2^n cost (exact blocks bias 0 at DP cost W+1=2^n on exponential weights; delta_r>0 at every fixed moment order). OPEN-MATH (tc0_03 lines 332-337).
- T8 C3'' counting outside-stratum operation (no strictly decreasing measure over Shannon/constraint/MITM operations; escape needs a same-(d,n) oracle or circuit reparametrization). OPEN-MATH (tc0_03 lines 338-345).
- T9 C4'' weight bound as theorem (MissingLemma_WeightBoundHyp, skeleton-bound only, load-bearing in C1''/C2''/C3''). OPEN-MATH (tc0_03 lines 346-348).
- T10 C5'' real-degree route (affine error approx 0.21, degree n^alpha conditional on MissingLemma_RealThrApproxHyp). OPEN-MATH (tc0_03 lines 349-351, UNGROUNDED).
- T11 C6'' uniformity forall (d,c) (all v3 passes shape-specific or conditional-cost only). OPEN-MATH (tc0_03 lines 352-354).
- T13 C8'' correlated middle-variable decorrelation (covariance drop in C1'', block patterns in C2'', constraint alphabet growth in C3''). OPEN-MATH (tc0_03 lines 358-360).
- T14 B3c route scope decision (named-hypothesis route accepted, per done-when lines 355-357 "frontier hypothesis explicitly named if B3c remains external"). SCOPE-DECISION, text already permits it; if an unconditional verdict were required instead, T6-T11/T13 block unconditionally (Section 8).

### 3.6 S: synthesis terminal (P VS NP scope)

- S1 concrete instance construction (discharge htierA and htransfer instances at the concrete CircT/inputLen/evalSatT/LangT slots of bridge_equiv_prog_instance_v3). ENGINEERING, 1 loop, gated by H and X. Basis: v3 theorem shape banked (56b76be4); instances are the H/X leaves, this leaf is their assembly at concrete predicates.
- S2 final synthesis addendum stating the P vs NP theorem by name with proof-term citation. ENGINEERING, 1 loop, gated by S1 (REMAINING_TASKS lines 355-357).

## 4. TREE C: CLASSIFICATION VERDICT (separate tree, depth-2 minimum, A1/A2 depth-3)

Root C0 = CLASSIFICATION VERDICT (done-when quoted in census). Children (AND): A1 phi-existence subtree (A1), A2 sharp2 subtree (A2), A3 residuals R1-R4 (A3; core already discharged in-file), A4 minimum set and A6 synthesis plus full test (AS). A4 follows A1+A2 only (REMAINING_TASKS line 243).

### 4.1 A1 subtree: phi-existence (done-when, REMAINING_TASKS lines 99-100: "theorem Phi below gadget forall k>=k0 (GAP-PERSISTS) OR kernel attainment family >= gadget infinitely often, per clock sq1/sq0")

- A1a consistent phi existence (fresh values at essential coordinates satisfying BOTH zeroEq systems). FORMALIZATION, compound-solver class C (retro Part 2 A1), measured rate 0 closures in 3 loops since isolation at sq29 (sqbound_29-31); ETA unbounded at false-side-prescription zoom (retro). Either branch of the done-when closes it: A1a construction, or A1h no-solution pair.
- A1b bound form (solution bound in (a,m,code), not tower(B) in prescribed values and not disclosed given-hit t0). FORMALIZATION, rides A1a; basis: sq31 conditional bound is tower(B) (loop_sqbound_31 lines 107-110), binding subterm identified in retro Part 2.
- A1c []-coupled short-coordinate system ([] essential coordinate reads the whole pair (a,t), coupling both systems; [] subcase forces t'=t0 rigidity). FORMALIZATION, rides A1a; basis: sq30/s31 split determination and []-rigidity (f88cc3bb replay), mixed-head prescription OPEN at sq31 lines 147-150.
- A1d H(pair) unconditional general assembly (EmptyPhi-iter over pair/comp/prec). FORMALIZATION, rides A1a-c; basis: conditional-on-phi form discharged (A1k), unconditional OPEN (sq31 line 110).
- A1e H(comp) general cg (mixed essential sets with [] or unbounded false-side hit values). FORMALIZATION, rides A1a; basis: sq31 lines 111-114 OPEN.
- A1f H(prec) general (general cg at mixed essential coordinates). FORMALIZATION, rides A1a; basis: sq31 lines 115-117 OPEN; true-side-agree rounds discharged under A1k.
- A1g clock-unit comparison (persistence decided per clock sq1 and sq0 separately; bound in one clock buys nothing in the other). FORMALIZATION, rides A1a per clock; basis: sq31 line 125 both clocks UNKNOWN, tether_structure D2 per-clock separation (loop_15/16 propagation none).
- A1h alternative branch: kernel no-solution pair (straight pair with mixed short essential coordinates and no bounded joint solution), restating the done-when on the preservation/min-form side (sq27 given-hit form). FORMALIZATION, alternative to A1a; basis: pre-stated DECIDES in tether_structure_01 lines 680-688. A1a or A1h closes A1a's obligation; counted as separate leaves because either may be the closing loop.
- A1i H(rfind') triangular form plus pair transfer plus disjoint none case. DISCHARGED (sqbound_18/21/30, replayed loop_sqbound_31, f88cc3bb, EXIT=0).
- A1j pure-head assemblies (true-head Phi=m either side, false-head a-independence Phi1(m) transfer, prec rounds under pure heads). DISCHARGED (sqbound_29, fcf2dd33 and a12a8637, replayed f88cc3bb, EXIT=0).
- A1k fresh prescription conditional on a given phi (buildCoord rebuild, comp pullback arbitrary outer, prec true-agree, [] t'=t0 subcase). DISCHARGED conditional (loop_sqbound_31, f88cc3bb, EXIT=0). Conditional form only; unconditional is A1d.
- A1l cf4 and singleton fresh instances. DISCHARGED (loop_sqbound_31, f88cc3bb, EXIT=0).
- A1m native chunk sq1K64_table as separate leaf (sole native_decide; qB64 max 1332 too weak, decides stuck measured). ENGINEERING (compute-bound, smallest certified sub-check search), basis: REMAINING_TASKS A5 lines 246-249 done-when "grep native_decide = 0 in file or chunk shrunk to smallest certified sub-check"; 0 movement in 10 sqbound loops (retro Part 2 A1). ETA unbounded until a smaller sub-check is found.

### 4.2 A2 subtree: sharp2 (done-when, REMAINING_TASKS lines 168-169: "Phi^sharp(K) < altQ forall d>=d0 (GAP-PERSISTS) OR saturation family with kernel attainments >= altQ infinitely often")

- A2a Env5sharp2_prec_le_EnvPrec3 with fuel-indexed Env5sharp2 budgets (guarded prevsum at snd=0 repair, e.g. prevterm absorbed in Bf slack). FORMALIZATION, class C, measured 1 repair per loop loops 27-32 with recent-window core net 0 (retro Part 2 A2); ETA interval [12 loops full-window constant rate, unbounded recent-window] (retro). Dominant A2 leaf.
- A2b budget source (Bf/Bg from Env5sharp2 own closed form at subcode sizes, not Env5 tower values EnvY^(10^(size+4))). FORMALIZATION, dominant subterm of A2a; basis: collapse_32 lines 103-112 (loop_32, d06cafdd).
- A2c (codeSize,Snd,F) closed form for Env5sharp2 below altQ at K=3d+4 (minimum 6 reachable). FORMALIZATION, rides A2a/A2b; basis: collapse_32 lines 124-129 REMAINING.
- A2d alternative branch: saturation family with kernel attainments >= altQ infinitely often. FORMALIZATION, alternative to A2a-c; basis: no saturation family found in any tested family (collapse_32 lines 96-100, actuals GAP-side).
- A2e stopSumB numeric bound at clock (currently super-altQ, budget existence only). FORMALIZATION (wrong side of altQ), rides A2a; basis: collapse_32 lines 113-114. Existence form is A2f.
- A2f stopSumB numeric bound existence (stopSumB_le). DISCHARGED (loop_collapse_32, d06cafdd, EXIT=0).
- A2g altCode empty exact actuals. ENGINEERING, 1 loop; basis: side term listed collapse_32 lines 130-131, class L in retro.
- A2h small-T depth-3 actuals. ENGINEERING, 1 loop; basis as A2g.
- A2i linear-clock persistence (actuals). ENGINEERING, 1 loop; basis as A2g.
- A2j general gated family kernel theorem. ENGINEERING, 1-2 loops; basis: side term collapse_32 line 132, class L in retro.
- A2k EnvPrec3 prec uniformity plus closed form (m+1)2^m(Bf+Bg) side, and precSatCode recompute < altQ forall s>=2 (d0=2). DISCHARGED (loop_collapse_32, d06cafdd, EXIT=0).
- A2l BudOk predicate plus Env5sharp2 soundness under BudOk, nested delta-free at sharp2. DISCHARGED (loop_31, 54e4d0b7, replayed d06cafdd, EXIT=0).
- A2m stopIdx telescope (stopIdx_le_of_eval) plus nested collapse. DISCHARGED (loop_30, via retro Part 1 collapse table; replayed in d06cafdd line).
- A2n Env5sharp2 fuel-uniformity. DISCHARGED as refutation (fuel-nonmonotonicity via comp clamp, loop_27/31; uniform budgets do not exist for the sharp majorant, do not retry).

### 4.3 A3 residuals (core done-when met in-file for PhiAssemblySharp, clockfreephi_17, e43c4d62, EXIT=0)

- A3core PhiAssemblySharp substitutions discharged summary (rep1 forall-k, rep2 both sq forms, prod d7 at rfindNest24, prod odd at rfindNest, satCode odd Sharp). DISCHARGED (loop_clockfreephi_17, e43c4d62 and b10d3c8c, EXIT=0, native_decide=0 file-wide per loop_14).
- R1 cross-file PhiSubstShadow instantiation not performed. ENGINEERING, 1 loop; basis: shape banked, clockfreephi_17 lines 91-101 residual 1.
- R2 Sharp sq0 at rep1 packaging (one-line corollary). ENGINEERING, 1 loop, rides R1; basis: residual 2 ibid.
- R3 PhiAssembly non-Sharp crossings not claimed. SCOPE-DECISION (by-design exclusion, clockfreephi_17 residual 3; not a term toward the A3 done-when unless scope changes).
- R4 Sharp at crossCode d7 not claimed (prod d7 discharged at rfindNest24 and min-Phi at crossCode; Sharp at crossCode specifically open). ENGINEERING, 1 loop; basis: residual 4 ibid.
- A3ref CE native_decide x5 eliminated file-wide and both Sharp<->Psi-v5 comparison directions refuted forall C. DISCHARGED as closures/refutations (loop_14 native elimination; loop_15/16 refutations; do not retry C-dial).

### 4.4 AS: synthesis children of the classification root

- A4 minimum covering set decision 6 vs 7 (follows A1+A2; placeholders {{SQUARED_THEOREM}} {{PRODUCT_THEOREM}} {{MINSET}} in papers/final_verdict_synthesis.md appendix). ENGINEERING, 1 loop after A1+A2 decide; basis: REMAINING_TASKS A4 lines 243-245. Minimum stays 7 on current evidence (shared pool, counted once per retro Fig 2 discount).
- A6a synthesis addendum 3 fill (per-branch table, loop_synthesis_prep_01). ENGINEERING, 1-2 loops gated by A4; basis: REMAINING_TASKS A6 lines 250-253.
- A6b P2 full-test protocol (serialized builds, SlotIIAtom first, sorryAx/native greps, axiom inventory diff). ENGINEERING, 1 loop, rides A6a; basis: REMAINING_TASKS A6 line 251-253.

## 5. LEAF COUNTS BY CLASS (counted from the trees above, no averaging)

Tree P leaves (56): DISCHARGED 15 (X5; B1a,B1b,B1c,B0a,B0b,B0c,B0d; C1,C2,C6,C10,C11,C12; T5), ENGINEERING 16 (H1-H6; X0,X1,X2,X4a,X6a; B1h,B1i; C7; S1,S2), FORMALIZATION 13 (X3,X4b,X6b; B1e,B1f,B1g; C3,C4,C5,C8,C9; T3,T4), EXTERNAL-BLOCKED 1 (T2), OPEN-MATH 7 (T6,T7,T8,T9,T10,T11,T13), SCOPE-DECISION 4 (B1d,B0e,T1,T14). UNEXPANDED internal nodes (not leaves): B0f, and sub-decompositions below X3, X4b, T3, T4.
Tree C leaves (36): DISCHARGED 11 (A1i,A1j,A1k,A1l; A2f,A2k,A2l,A2m,A2n; A3core,A3ref), ENGINEERING 11 (A1m; A2g,A2h,A2i,A2j; R1,R2,R4; A4,A6a,A6b), FORMALIZATION 13 (A1a,A1b,A1c,A1d,A1e,A1f,A1g,A1h; A2a,A2b,A2c,A2d,A2e), SCOPE-DECISION 1 (R3), EXTERNAL-BLOCKED 0, OPEN-MATH 0 (A1/A2 solvers are formalization with pre-stated alternative branches, not open mathematics; see Section 8). Grand total: 56+36 = 92 leaves.

## 6. CRITICAL PATH COMPUTATION (per-edge basis stated; M = measured rate, E = estimate class, X = external cycle count)

Edge weights are loop counts. Where retro measured rate is 0, the weight is reported unbounded at current zoom (retro ETA convention), never as a large finite number invented from a zero denominator.

Tree P edges (basis):
- H bundle: H1+H4 serial spine 1 + (1 to 2) loops [M: feasibility 2 closures in 2 loops, landing 0 in 1 scaffold loop, lockstep_02 error_named=no]; H5/H6 ride H1 loop [+1, E]. H-bundle total 2-3 loops after scheduling (retro Part 4).
- X chain after H: X2 rides H5 [+0, E]; X6b 1-2 [E, shapes banked]; X4a 1 [E]; X4b 3-6 [E on top of M: 0 inhabitations in 4 bridgeequiv loops]; X3 replay 2-4 [E, parallel to X4]; X1/X0/X6a landing 1 [IN-FLIGHT]. Longest X chain: H (2-3) -> X6b (1-2) -> X4a+X4b (4-7) = 7-12 loops [E], with X3 (2-4) and C3-C5 checker chain (4-7 total: C3 2-4 [E], C4 1-2 [E], C5 1 [E], all rate 0 measured in frontierport synthesis) in parallel.
- B1e/B1f: unbounded at replay zoom [M: rate 0 in 1 naming loop each]; removed from path iff B1d rules progAll witness sufficient.
- B1g: 2-3 [E], parallelizable.
- T2: unbounded [X: 0 of 8 fetch cycles]; T3 3-6 and T4 2-4 after T2 [E]. Removed from path iff T1 rules Tier A sufficient.
- T6-T11/T13: unbounded [M: 0 survivors in 3 TC0 rounds, 2e7af282]; removed iff T14 named-hypothesis route stands (written done-when permits it).
- S1+S2: 2 loops gated [E, L class in retro].
Tree P critical path, dominant chains: (i) under rulings B1d (witness suffices), B0e (on-image suffices), T1 (Tier A suffices), T14 (named hyp stands): H bundle 2-3 -> max(X4 chain 4-7, checker chain 4-7) -> S 2. Total 8-12 loops, estimate class E, dominant subterm X4b jointly with C3 (both FORMALIZATION at measured rate 0; X4b dominates by window in retro: htransfer 0 over 4 loops). (ii) if any scope ruling goes the other way, path becomes unbounded at current zooms for that branch (B1e/B1f rate 0, T2 external, T6-T13 open math). (iii) B3b branch alone, if T1 requires Tier B: T2 unbounded-external -> T3+T4 5-10 [E]. Per retro Part 4 single-term answer stands: htransfer dominates the Tier-A path; B3b acquisition dominates by window length (8 cycles) on the Tier-B branch. Both statements kept, not averaged.

Tree C edges (basis):
- A1 chain: A1a/A1h either-branch solver [M: 0 closures in 3 loops since sq29 isolation, 8 classification sub-closures loops 22-31]; A1b/A1c ride A1a (same event, retro gauge); A1d/A1e/A1f/A1g ride A1a. Weight: unbounded at false-side-prescription zoom [M].
- A1m native: unbounded until smaller certified sub-check [M: 0 movement in 10 loops].
- A2 chain: A2a/A2b [M: 1 repair/loop loops 27-32; full-window net +1 in 6 loops, rate 0.17/loop, ETA 12; recent-window net 0, ETA unbounded]; A2c/A2e ride A2a; A2d alternative. Weight interval [12, unbounded], recent rate preferred (retro).
- R1/R2/R4: 1-2 loops total if assigned [E, L class], non-gating (do not gate A4).
- A4+A6a+A6b: 3-4 loops gated [E] after A1+A2.
Tree C critical path: A1 solver (unbounded) dominates; second is A2 ([12, unbounded]). If A1 lands in one solving attempt (branch unknown), A2's 12-loop full-window path dominates the remainder, then A4/A6 3-4. A3 contributes 0 gating distance (retro Part 4).

## 7. NEXT 10 LOOPS (ordered; room, target node, done-when; sequence is priority order, rooms may run in parallel where dependencies allow)

1. Scope-ruling loop (bridgeequiv room). Target: B1d, B0e, T1, T14 (all four SCOPE-DECISION leaves). Done-when: one ruling record deciding progAll-witness sufficiency, on-image B0 sufficiency, Tier-A sufficiency, and named-hypothesis TC0 route, each cited to its done-when text. Cost: 1 loop; removes up to three unbounded branches from Tree P. Cheapest single decision (retro Part 4).
2. transfer_decomp_01 landing loop (transfer room). Target: X0, X1, X5 (already discharged upstream, re-land), X6a. Done-when: papers/loop_transfer_decomp_01.md plus TransferDecompShadow committed, EXIT=0, axioms trio, 0 sorryAx; TD-T2/T3/T4/T6b/T7 fields named as remaining. Converts 4 ENGINEERING IN-FLIGHT leaves to DISCHARGED and fixes the X3/X4b decomposition basis.
3. frontierlockstep_02 completion loop (lockstep room). Target: H4. Done-when: PHASE/BREAKAGE/VERDICT sections filled with numerator over the 701-file denominator, error_named yes or no with named failing files; replaces the scaffold whose error_named=no blocks any H4 ETA (retro Part 3 B3a).
4. B3b channel-change acquisition loop (frontier room). Target: T2. Done-when: primary text of Thm 1.1/1.2 opened via a different channel than the 8 failed identical retries, or that channel's exact failure recorded; at most one attempt per hourly cadence per REMAINING_TASKS line 331. Only loop that can unblock T3/T4 expansion.
5. htierA bump landing loop (frontier room). Target: H1, H2, H3, H5, H6, X2 (rides). Done-when: repo pins at v4.37.0 lockstep plus PaperLib rename, serialized build EXIT=0, TierAPinHypV3 instance inhabited in-repo (slotOk/thrOk/fpOk plus decider). Depends on loop 3 measurement.
6. htransfer hierarchy attempt loop (transfer room). Target: X4a then X4b. Done-when: either HierarchyStepHyp inhabited via clone separation predicate identification (X4a suffices), or the exact failing Williams-simulation term named as ordinary term (X4b decomposed one level). This is the dominant-term loop; a named failure here is a successful loop by the instrument (error_named=yes).
7. checker-coding loop (bridge room). Target: C3, then C4/C5. Done-when: multi-tape-to-OCode simulation lemma for the clone decider shape proved, or its exact failing term (machine-model mismatch quantified) named. Parallel to loop 6; jointly dominant with it.
8. consistent-phi solving loop (sqbound room). Target: A1a (either branch A1h). Done-when: a bounded joint solution construction for both zeroEq systems over short essential coordinates, or a kernel no-solution pair restating A1 on the preservation side (tether_structure DECIDES lines 680-688). Dominant Tree C loop.
9. sharp2 budget loop (collapse room). Target: A2b then A2a/A2c. Done-when: Env5sharp2_prec_le_EnvPrec3 with Env5sharp2-own budgets at snd=0, composed to (codeSize,Snd,F) closed form below altQ at K=3d+4, or a saturation family with kernel attainments.
10. runtime-conversion loop (transfer room). Target: X6b, C8, C9 (AccThr-grade residue). Done-when: clone runtime bound converted to abstract bound under guard discharged, B2/B4 AccThr grades moved from notDischarged to named lemma or discharged. Shortens the non-dominant X/C edges so loop 6/7 landings compose without a second pass.
First non-critical follow-ups (not in the 10): A3 residuals R1/R2/R4 packaging (1-2 loops, non-gating), A1m native sub-check shrink, B1g BridgeData progAll instantiation, B1h/B1i tightenings, C7 wording verification inside S2.

## 8. UNION HORIZON: leaves no Lean loop can close, and what BLOCKED-ON-FRONTIER would look like

Exact set, by class:
- OPEN-MATH (no Lean loop closes these; only an external theorem or a changed verdict definition does): T6 (C1'' root accuracy / Tc0EstimatorHyp instance forall d,c), T7 (C2'' general pattern weights), T8 (C3'' outside-stratum counting operation), T9 (C4'' weight bound theorem), T10 (C5'' real-degree approx), T11 (C6'' uniformity), T13 (C8'' decorrelation). Common shape: each is a forall-(d,c) statement about TC0 estimation, NEXP notin TC0 class; 0 survivors in 3 candidate rounds with stratum dichotomies proved (2e7af282). No in-repo candidate generation at the current strata (depth-2 potential, blockwise weighting, 4-operation counting) has positive expected shift (retro Part 2 B3c).
- EXTERNAL-BLOCKED (no Lean loop closes acquisition; formalization after acquisition is Lean-closeable): T2 (B3b primary text, blocker: ACM/ECCC fetch access, 0 of 8 cycles). After T2 opens, T3/T4 leave this set and become ordinary FORMALIZATION.
- Not in the horizon, explicitly: A1a/A1h, A2a/A2d (either branch is a Lean loop outcome: construction or kernel counterexample; neither impossibility nor possibility is proved, so both remain formalization, not open math); X4b (Williams step is known mathematics upstream, formalization only); B1e/B1f (constructions, formalization); H/C/S/R leaves (engineering). Refuted-permanent items (B0d prog global, C12 frozen beta, A2n fuel-uniformity, Sharp<->Psi-v5 identifications) are closed by refutation and are not blocked frontier; they must never be retried.
Non-gating external items verified in boundedquery_01, for completeness: Gasarch FQ definition PDFs EXISTS-NOT-OPENED (statement shape only) and OracleCallBound NOT VERIFIED at clone HEAD 4e305867 (pin-scoped budget fact, other pins searchable). Neither feeds a proof step on either critical path.
BLOCKED-ON-FRONTIER state, stated exactly: if every ENGINEERING, FORMALIZATION, and SCOPE-DECISION leaf in both trees discharges (under rulings B1d witness-sufficient, B0e on-image-sufficient, T1 Tier-A-sufficient, T14 named-hypothesis accepted), then Tree P closes conditional on the single named hypothesis Tc0OpenHyp (T5 skeleton, EXIT=0) plus, on the Tier-B branch only, the still-unopened B3b text T2. Tree C closes outright (its horizon set is empty). The residue that no Lean loop can close is then exactly {T6,T7,T8,T9,T10,T11,T13} as mathematics, carried as Tc0OpenHyp, and {T2} as access, removable only by opening the text. That residue, not a count of remaining loops, is the frontier.

## 9. SISTER STATUS AT FINISH TIME

Final git log check at finish: HEAD still c876da32 (loop_doppler_retro_01), unchanged from census start. No sister room landed during this room. git status at finish shows only unlanded sister work plus this record: lean/BothCollapseShadow.lean modified (collapse33 IN-FLIGHT), lean/BridgeCodingShadow.lean modified with lean/add19a.txt and lean/add19b.txt untracked (bridgecoding19 IN-FLIGHT), lean/SquaredBoundShadow.lean modified with lean/sq32_s1.txt, sq32_s2.txt, sq32_s3.txt untracked (sq32 IN-FLIGHT), papers/loop_frontierlockstep_02.md untracked (lockstep02 IN-FLIGHT, scaffold record only), lean/TransferDecompShadow.lean and papers/loop_transfer_decomp_01.md untracked (transfer_decomp_01 IN-FLIGHT). No papers/loop_frontierb3b_01.md exists (frontierb3b_01 not started or not yet written, IN-FLIGHT by absence). All six named sisters are therefore cited above as IN-FLIGHT, never as landed, and the landed state cited throughout is HEAD c876da32 and below.

## 10. DOPPLER FIELDS PER NODE (where loop_doppler_retro_01 data exists; N core counts, ESTIMATE basis there)

- A1 (Tree C node A1): N 2->3 at sq31, net core shift negative by count (spawns at sq29, sq31) with positive sub-closures; depth false-side essential stratum; error_named yes (consistent phi). Rate on dominant term 0 over 3 loops.
- A2: N 2->2 loops 28-32, net 0 recent window (+1 over loops 27-32 full window); depth guarded fuel-indexed budgets; error_named yes (snd=0 prevsum). One repair per loop.
- A3: core N ->0 by loop_16, residuals R1-R4 N=4 at loop_17 audit; net positive to completion in-file; error_named yes (R1-R4 verbatim).
- B1 coding room: N 3->3 in-room at loop_18 with progAll/fuelOf closures; bridgeequiv scope N=2 (V3 pair); error_named yes. Disagreement D-B1 located (scope of general).
- B3a/H: N 3->2 at lockstep_01, then 2->2 scaffold at lockstep_02; error_named NO at lockstep_02 (only such case in retro census); landing rate 0 in 1 loop.
- B3b/T2-T4: N=2 (acquisition, formalization); rate 0 over 8 cycles; error_named yes (ACM/ECCC verbatim).
- B3c/T6-T13: N 8->8->8 (C1-C8 primed each round), net 0 all rounds; error_named yes with dichotomies; survivor rate exactly 0.
- B4 core htierA+htransfer: N=2 since bridgeequiv_03, net 0; error_named yes (TierAPinHypV3 fields). htransfer rate 0 over 4 loops.
- boundedquery_01 control: N 4->4, net 0, error_named yes (two unverified items); corroborates A1/A2 list completeness once (shared pool discounted).

## VERDICT (per root, never averaged)

- Tree P distance: under the four scope rulings of loop 1, dominant chain X4 (htransfer hierarchy step) jointly with C3 (checker simulation) after the H bundle, 8-12 loops estimate-class E to S2; without those rulings, unbounded at current zooms on the ruled-against branches, and B3b acquisition unbounded-external on the Tier-B branch. Dominant term: htransfer (X4b), measured rate 0 inhabitations over bridgeequiv_01-04, no banked decomposition below X4b until loop 6 decomposes it (retro Part 4 single-term answer preserved).
- Tree C distance: gated by A1 consistent phi (A1a/A1h, rate 0 over 3 loops, unbounded at current zoom) and A2 sharp2 budgets (interval [12, unbounded], recent rate preferred). A3 contributes no gating distance. A4/A6 are downstream packaging.
- The two distances disagree in kind, as the instrument requires: Tree P is gated by external access plus one formalization step plus rulings; Tree C is gated by two solver constructions. No combined figure is computed.
Closures searched: full text of the six required records plus REMAINING_TASKS sections A/B; field text of BridgeEquivShadow AccThrSepTransferHyp/TierAPinHypV3, BridgeTransferShadow T1-T3/B0 table via bridgetransfer_05, FrontierPortShadow coding lemma, FrontierTierShadow Tier-B shapes; sister file TransferDecompShadow read read-only as IN-FLIGHT input. Not searched: any sister-room work after census HEAD c876da32 except the finish-time git log cited in Section 9; clone internals beyond banked scratch records; STOC primary text (banked fetch failures stand).
No P=NP or P!=NP claim. This map is a plan, not a proof. Estimates are instrument readings under stated assumptions.
