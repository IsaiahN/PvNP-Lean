# Loop synthesis_verdict_02: scoped P2 full test and VERDICT flip to ASSERTED (P VS NP scope only)

DECIDES: whether the scoped P2 full test at v4.37 pins passes in
full (16 critical-set builds, serialized via the build slot) and
whether bridge_equiv_prog_instance_v4 verifies as a zero-hypothesis
theorem; on both yes, the flip of the VERDICT-DRAFT-CONDITIONAL
section in papers/final_verdict_synthesis.md to VERDICT ASSERTED
(P VS NP scope only). Classification scope is explicitly not
asserted complete.
HOURS: verification greps, 16 serialized builds via
lean-build-slot.ps1 (owner synthesis-p2), HEAD grep inventory,
this record and the synthesis flip. No Lean source edited.
PRIOR CASE: papers/loop_synthesis_verdict_01.md (conditional
draft, T-PIN-BUMP/T-T4BIND/T-SYNTH triggers, P2 baselines);
papers/loop_synthesis_prep_02.md (classification fills/triggers);
REMAINING_TASKS.md PRIORITY note and scope rulings S1-S4.
ANALOGUE: n/a (integration pass over landed records; world
sources enter only through landed records).
LIMIT: the asserted verdict is exactly the five conjuncts of
bridge_equiv_prog_instance_v4 at HEAD 7ae61d9b. No claim beyond
those conjuncts; no unconditional P=NP/P!=NP statement beyond
what that theorem literally concludes; classification verdict
not claimed complete.

## WATSON framing

QUESTION: do the bump (25de0394), T4 binding (0514f07c) and final
instance (7ae61d9b) landings, re-verified under a fresh scoped P2
run at v4.37 pins, license flipping the conditional synthesis
draft to asserted in P VS NP scope?

DOMAIN CENSUS (actors, before any clause is flipped):
- v4 theorem room: actor lean/BridgeEquivShadow.lean; currency:
  kernel theorem with in-statement existentials; anchor: HEAD
  7ae61d9b lines 4889-4935.
- Bump/T4 rooms: actors lean/TransferT4BindShadow.lean,
  lean/TransferDecompShadow.lean, FrontierLockstep(2)Shadow,
  Hill spec/local files; currency: EXIT=0 builds at v4.37 pins.
- Synthesis record: actor papers/final_verdict_synthesis.md
  VERDICT-DRAFT-CONDITIONAL section (line 1108 at draft time);
  currency: conditional text preserved in
  loop_synthesis_verdict_01.md section 2.
- Classification rooms: actors SquaredBoundShadow,
  BothCollapseShadow, ClockFreePhiShadow; currency: open terms
  A1/A2/R1-R4/native chunk (Milestone-1 per PRIORITY note).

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
  else. Then the preference is refusable by the same test as
  everything else."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42.
TRIANGULATED. Use, per line: Fig 6 :32 the flip improves the
returning synthesis instrument (prep_01, prep_02, verdict_01)
rather than building a verdict from description. Fig 8 :40-42
the two former hypotheses were unreachable-at-budget terms (pin
bump machinery, T4 binding), now supplied by landed search, while
Tc0OpenHyp/CappThrThr12Hyp stay named outside-closure residue per
S1/S3. Fig 5 :65-66 every flip clause below is bound to a named
theorem, commit and build EXIT, refusable by the same grep/build
test.
WORLD: none opened this pass.

## 1. Verification first (grep quotes at HEAD 7ae61d9b)

v4 zero hypotheses, five conjuncts (lean/BridgeEquivShadow.lean):
- Line 4889-4892 header: "FINAL INSTANCE
  `bridge_equiv_prog_instance_v4`: the five conjuncts of
  `bridge_equiv_prog_instance_v3` at the post-bump clone
  instantiation, with the Tier A witness data existentially
  bound in the statement. Zero hypotheses."
- Lines 4894-4900: the statement begins `exists (eps : Real)
  (htierA : TierAPinHypV3 CircT9 Sigma.fst (fun c => cloneGuard9
  eps 0 c /\ evalRaw9 1 c) True True True) (htransfer :
  AccThrSepTransferHyp CircT9 Sigma.fst ... (Language Bool)
  clone-NQuasiP-lambda clone-ACC0Thr-lambda)`, i.e. eps, htierA,
  htransfer bound by exists inside the statement, no hypotheses.
- Conjuncts lines 4901-4912 in order: not exists O p with
  bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) =
  false; the same for bridgeCandidateSteps; ConsumedForcedShape
  bridgeCandidateConsumed; SepACC0Thr (Language Bool) with the
  two clone lambdas (NQuasiP encBits / ACC0Thr membership);
  forall S : SlotData, S.Qb = progMinBridgeOnImage.Qb ->
  TMConstructivePoly S. Proof lines 4913-4916 obtains eps and
  hpin from tierAPinHypV3_postBump and supplies
  accThrSepTransferHyp_clone_postBump through v3.

Trigger matches against loop_synthesis_verdict_01 section 3:
- T-PIN-BUMP pattern hit: `theorem tierAPinHypV3_postBump`
  (BridgeEquivShadow line 4803; also replayed
  TransferT4BindShadow line 907), from bump 25de0394 via
  0514f07c.
- T-T4BIND: pattern hits `theorem t4Bind_postBump` (line 728)
  and `t4Bind_postBump_cond` (line 748) in
  TransferT4BindShadow, plus the final no-hypotheses landing
  `theorem t4SepACC0Thr_postBump` (line 931, SepACC0Thr
  (Language Bool) clone-NQuasiP clone-ACC0Thr, NO
  PostBumpFields hypotheses per 0514f07c). Recorded honestly:
  the verdict_01 T-T4BIND regex `(t4Bind|hierarchyStep)` does
  not literally match the final name t4SepACC0Thr_postBump; the
  match is via t4Bind_postBump present at line 728 together
  with the quoted final theorem at line 931 whose statement
  carries no open hypotheses. The closer-grade condition (no
  DeciderToFastHyp/CloneSepCond/predicate-iff hypotheses open)
  is met by t4SepACC0Thr_postBump as landed, verified by its
  statement in 0514f07c and this pass's TransferT4BindShadow
  build (section 2).
- T-SYNTH pattern hit: `theorem bridge_equiv_prog_instance_v4`
  (line 4892), matching `prog_instance_v4`.

## 2. Scoped P2 full test (critical-set scope, serialized)

All builds via the wrapper, owner synthesis-p2, one at a time,
from lean/ (lakefile.toml and lean-toolchain at v4.37.0 pins).
SlotIIAtom first via `lake build SlotIIAtom`; shadows via
`lake env lean <file>`. Per-file EXIT as printed by the wrapper
BUILD-END line:

| # | File | Command form | EXIT |
| --- | --- | --- | --- |
| 1 | SlotIIAtom.lean | lake build SlotIIAtom (6731 jobs, completed successfully) | 0 |
| 2 | BridgeEquivShadow.lean | lake env lean | 0 |
| 3 | TransferT4BindShadow.lean | lake env lean | 0 |
| 4 | TransferDecompShadow.lean | lake env lean | 0 |
| 5 | BridgeCodingShadow.lean | lake env lean | 0 |
| 6 | BridgeTransferShadow.lean | lake env lean (loop_20 fix 61882f86 in HEAD) | 0 |
| 7 | FrontierTierShadow.lean | lake env lean | 0 |
| 8 | FrontierPortShadow.lean | lake env lean | 0 |
| 9 | FrontierB3bShadow.lean | lake env lean | 0 |
| 10 | FrontierLockstepShadow.lean | lake env lean | 0 |
| 11 | FrontierLockstep2Shadow.lean | lake env lean | 0 |
| 12 | HillAssemblySpec.lean | lake env lean | 0 |
| 13 | HillHardcoreLocal.lean | lake env lean | 0 |
| 14 | HillStatisticalLocal.lean | lake env lean | 0 |
| 15 | AcceptMatingSpec.lean | lake env lean | 0 |
| 16 | ArityAcceptSpec.lean | lake env lean | 0 |

P2 result: GREEN on the critical set (16/16 EXIT=0, no file
failed). Disclosure on method: files 1-6 were run with unfiltered
output (full logs captured by the harness); files 7-16 were run
with output piped to its last lines inside the wrapper command,
with the inner exit code captured explicitly (`exit
$LASTEXITCODE` after the pipe), so the wrapper EXIT values above
are the lean exit codes, not the filter's. One earlier filtered
BridgeEquivShadow run in this pass had its exit code masked by
host-side variable expansion; it was discarded and re-run
unfiltered (row 2 above is the clean re-run). No build log files
or scratch files were created by this pass; the one pre-existing
untracked artifact lean/FrontierB3bShadow.olean was deleted
(absent in final git status).

Final theorem axiom line (from the row-2 build log, in-file
#print axioms at BridgeEquivShadow line 4935; no temp check file
needed): `'BridgeEquivShadow.bridge_equiv_prog_instance_v4'
depends on axioms: [propext, Classical.choice, Quot.sound]`.
Standard trio only: no sorryAx, no Lean.ofReduceBool.

## 3. Grep inventory at HEAD 7ae61d9b

Commands at repo root against HEAD (git grep HEAD); working-tree
sister edits excluded by construction.

- sorryAx: `git grep -c "sorryAx" HEAD -- <20 critical/related
  files>` returns only SlotIIAtom:2 (lines 15, 8692),
  HillAssemblySpec:3 (lines 47, 436, 448), AcceptMatingSpec:2
  (lines 20, 266), ArityAcceptSpec:1 (line 381). Every hit is a
  comment/docstring stating "0 sorryAx" (verified by
  `git grep -n` on those four files). All other listed files: 0.
- sorry (word): `git grep -c -w sorry HEAD -- <18 files>`
  returns no output (0 in every file, grep exit 1).
- admit (word): `git grep -c -w admit HEAD -- <11 files>`
  returns no output (0 in every file).
- native_decide: `git grep -c "native_decide" HEAD -- <20
  files>` returns SquaredBoundShadow:1 and BothCollapseShadow:17;
  all other 18 files 0. Itemization unchanged from prep_02
  baselines at HEAD: SquaredBoundShadow sole tactic site at the
  sq1K64_table theorem (line 1353 at HEAD); BothCollapseShadow
  17 token lines = 12 tactic sites (prodK16_oracle 629,
  prodK24_oracle 641, prodK36_oracle 653, tower1_empty 1390,
  tower2_empty 1394, tower3_empty 1398, tower4_empty 1402,
  tower16_empty 1407, phi_counterexample_eval 1417,
  gated_empty 2319, EBonce_not_sound 15625 and 15627) plus 5
  doc mentions (30, 15219, 15614, 16612, 17004). Neither file is
  in the P2 critical set above and v4 has no dependency on
  either (axiom line section 2), so the native residue blocks
  nothing in this flip; it remains the named classification
  residue.
- Axiom prints for the final theorem: one print line,
  `#print axioms bridge_equiv_prog_instance_v4` (line 4935),
  executed in the row-2 build with the trio result quoted in
  section 2.

## 4. Flip summary (final_verdict_synthesis.md)

The VERDICT-DRAFT-CONDITIONAL section (appended by
loop_synthesis_verdict_01) is replaced in place by VERDICT
ASSERTED, preserving a history note that records the conditional
form, its HEAD (b87bb7e9) and where the conditional text stands
(loop_synthesis_verdict_01 section 2). The asserted P VS NP
scope states: bridge_equiv_prog_instance_v4 verbatim by name;
the five conjuncts in plain words (size emptiness, steps
emptiness, ConsumedForcedShape, SepACC0Thr at (Language Bool)
clone lambdas, B3 consequence progMinBridgeOnImage.Qb ->
TMConstructivePoly); the discharge chain bump 25de0394 ->
tierAPinHypV3_postBump -> t4SepACC0Thr_postBump 0514f07c ->
transfer_of_hierarchyStep -> v4 7ae61d9b; residue verbatim
(Tc0OpenHyp carried per S3, CappThrThr12Hyp named fields per
S1, eps0 evalSatT instantiation form `fun c => cloneGuard9 eps0
0 c /\ evalRaw9 1 c`). The CLASSIFICATION scope subsection
states honestly that classification is not claimed complete:
A1 succ depth at least 2, A2 numeric majorant, clockfree R1-R4
and the sq1K64_table native chunk remain open post-verdict
fill-ins under the prep_02 triggers. Scopes stay separate; no
conditional text above the flipped section was edited.

## 5. Doppler fields and PHASE-1-DONE assessment

- Synthesis flip leaf: N_before 2 (htierA hypothesis, htransfer
  hypothesis, at verdict_01 draft time) -> N_after 0 in P VS NP
  scope (both discharged by landed instances, verified section
  1). Net shift +2 closures. Zoom depth: synthesis/integration
  stratum. error_named yes throughout (each hypothesis named
  with its discharging commit). Rate: single integration pass,
  gated on the three landings.
- PHASE-1-DONE assessment: DONE in P VS NP scope, conditional
  exactly on the criteria named in the brief, both met: P2
  green (16/16 EXIT=0, section 2) and v4 verified (zero
  hypotheses, five conjuncts, trio axioms, sections 1-3). The
  BLOCKED-ON-FRONTIER endpoint of S3 is the form taken:
  Tc0OpenHyp carried named, CappThrThr12Hyp named fields, Tier
  B mint strengthening optional.
- Tree C (classification): unchanged by this flip. A1/A2/clockfree
  gauges stand as in prep_02 (A1 succ>=2 open, A2 numeric
  majorant open, R1-R4 residuals, native chunk); classification
  remains Milestone-1 fill-in per the PRIORITY note and is NOT
  complete here.

## VERDICT

Flip executed: papers/final_verdict_synthesis.md
VERDICT-DRAFT-CONDITIONAL section is now VERDICT ASSERTED in P
VS NP scope, stating bridge_equiv_prog_instance_v4 and its five
conjuncts with the full discharge chain and verbatim residue;
classification scope stated not-complete with its open fill-ins
named. Evidence: verification quotes section 1 (zero hypotheses
with eps/htierA/htransfer existentially bound, five conjuncts
lines 4901-4912, trigger hits T-PIN-BUMP/T-T4BIND/T-SYNTH with
the t4SepACC0Thr_postBump naming note), P2 table section 2
(16/16 EXIT=0 serialized via build slot at v4.37 pins; v4 axiom
line trio), grep inventory section 3 (sorryAx comments only,
sorry/admit 0, native Squared 1 + BothCollapse 17 itemized, off
the critical path). PHASE-1-DONE in P VS NP scope under S1-S4;
no claim beyond the five conjuncts; no circuit lower bound
beyond the SepACC0Thr conjunct.
