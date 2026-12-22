# Loop frontierlockstep_04 (B3a): R1 resolution — HillAssemblySpec imports at v4.37

DECIDES: where the two missing PaperLib modules went, the
priced resolutions for R1, the scratch-verified winner, and
the cause verdicts for the two pre-existing reds (B1,
BridgeTransferShadow). Repo HillAssemblySpec.lean and all
repo pins are UNTOUCHED in this loop; the resolution is
applied at bump time by main-session decision.
HOURS: symbol extraction, three tree searches, three priced
resolutions, one scratch verification build sequence through
the build slot, two repo triage builds through the build
slot, one shadow append, one compile pass.
PRIOR CASE: loop_frontierlockstep_02 (21f9438d): R1 =
HillAssemblySpec bad imports
PaperLib.Computability.Complexity.HardcoreLemma and
PaperLib.Computability.Complexity.StatisticalDifference at
v4.37.0, EXIT=0 at v4.36.0; cascades AcceptMatingSpec,
ArityAcceptSpec. loop_frontierlockstep_03 (6b5c1f35): bump
spec with R1 as start blocker.
ANALOGUE: loop_clockfreephi_16 contention precedent; build
slot wrapper discipline (single builds inside one wrapper
Run; no nested wrapper invocations).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim. Scratch verification only for the winner; repo triage
builds are read-only (no source edits).

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain
item B3a (frontier tier port, R1 resolution leg). This record
prices and verifies the R1 fix in scratch; it decides no
verdict item and applies no bump.

QUESTION (effect terms): HillAssemblySpec is the only genuine
bump-caused red measured in loop_02. If its two missing
upstream modules moved, an import rewrite unblocks the bump
for 2 lines. If they were deleted, the bump needs vendored
local replacements (priced in lines) or file exclusion
(priced in lost coverage). The bump loop cannot start until
this is priced and scratch-verified.

DOMAIN CENSUS (actors: HillAssemblySpec 479 lines, its 6 used
upstream declarations, 3 searched trees, 3 resolutions, 2
triage files; currencies: declaration searches with counts,
measured build EXITs):
- Used symbols (extracted from HillAssemblySpec.lean at HEAD,
  intersected with v4.36.0 declaration lists):
  from HardcoreLemma: PaperLib.Complexity.IsDenseMeasure
  (def, HillAssemblySpec:161,166,183), .sum_ge (:329),
  isDenseMeasure_uniform (:330). 3 declarations.
  from StatisticalDifference:
  PaperLib.Computability.Complexity.statisticalDistance_eq_dist
  (:320), .one_sub_exp_le_dist_iid (:313),
  .dist_iid_sandwich (:305). 3 declarations. Total 6.
- v4.36.0 sources (repo .lake/packages/FormalPapers):
  HardcoreLemma.lean 1474 lines, imports Mathlib only,
  namespace PaperLib.Complexity.
  StatisticalDifference.lean 546 lines, imports Cslib and
  CslibFrontier modules plus Mathlib, namespace
  PaperLib.Computability.Complexity.
- v4.37.0 search trees: PaperLib (7f255308, lake-cloned in
  scratch packages and depth-1 clone inspected) whole tree;
  TauCeti (8da081f3) whole tree; CslibFrontier
  (cslib-frontier-latest CslibFrontier/) whole tree.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Use, per line (carried from loop_01/02, re-read here): Fig 6
:32: the vendored-file resolution is an instrument improved
from the v4.36.0 files already returning EXIT=0, not a
description of where content ought to be. Fig 8 :40-42: the
missing modules turned out unreachable-in-tree at v4.37.0
(searched, absent): the remedy taken here is vendoring from
the banked v4.36.0 instrument (more search of the local
tree first, then local replacement), not a claim that the
mathematics is underivable.

## 1. LOCATE: where the modules went

Verdict: DELETED upstream. Not renamed, not merged.

Evidence (searches run in this loop, quoted counts):
- PaperLib v4.37.0 whole tree: 43574 .lean files searched
  for IsDenseMeasure, isDenseMeasure_uniform,
  statisticalDistance_eq_dist, one_sub_exp_le_dist_iid,
  dist_iid_sandwich, DenseMeasure, iid_sandwich: 0 hits.
- TauCeti v4.37.0 tree: same symbols: 0 hits.
- CslibFrontier (clone CslibFrontier/): 20705 files searched
  for IsDenseMeasure, dist_iid_sandwich: 0 hits.
- PaperLib/Computability/Complexity at v4.37.0 still
  contains Negligible.lean, PseudorandomFunction.lean and
  ComputationalIndistinguishability.lean (the other Hill
  imports resolve); HardcoreLemma.lean and
  StatisticalDifference.lean are simply absent.
- Every import target of the v4.36.0 StatisticalDifference
  file still exists at v4.37.0 (Cslib.Probability.
  StatisticalDistance; CslibFrontier.Probability.
  StatisticalDistance.{Event,Polarization,Product,XOR},
  .IID, Computability.Circuit.Boolean.Polarization,
  .OutputDistribution, .Replication: all present in the
  clone). The deletion is of the two PaperLib wrapper
  files themselves, not of their substrate.

## 2. PRICED RESOLUTIONS

(a) Import-rewrite (old to new module paths): IMPOSSIBLE.
   No module at v4.37.0 declares any of the 6 names (search
   evidence above). Edit count if it existed would be 2
   import lines in HillAssemblySpec.lean, 0 in cascades.
   Risk: n/a. Verification needed: none available.

(b) Symbol-local replacement (vendor from v4.36.0): WINNER,
   scratch-verified (section 3).
   b1 whole-file vendoring (chosen): copy
   HardcoreLemma.lean (1474 lines, namespaces preserved so
   Hill's qualified names resolve unchanged) as a local
   module, and StatisticalDifference.lean trimmed to its
   first 345 lines plus namespace ends (349 lines; drops
   the two exists_polyTime_polarize_* theorems at old lines
   346 to 546, which Hill does not use and which fail at
   v4.37.0 on the removed encPair identifier). Hill edits:
   2 import lines. Cascades: 0 edits (they import
   HillAssemblySpec only). Total bump-time edit surface:
   2 new local files (1823 vendored lines) + 2 import lines.
   Risk: vendored proofs ride on Mathlib/frontier APIs at
   v4.37.0; measured below (both vendored files compile;
   only deprecation warnings). Provenance: vendored text is
   upstream GPL-free? No: license of formal-papers is
   Apache-2.0 per its lakefile comment in loop_01 (upstream
   libraries Apache-2.0, Lean v4.36.0 lane); the bump loop
   must keep the upstream header/license notice when
   vendoring. (Recorded as an action for the bump loop, not
   verified legally here beyond the lakefile quote.)
   b2 block extraction (not chosen): the 6 direct
   declaration blocks total 52 lines (IsDenseMeasure def 4,
   sum_ge 5, isDenseMeasure_uniform 6;
   statisticalDistance_eq_dist 7, one_sub_exp_le_dist_iid
   17, dist_iid_sandwich 13), but their proofs depend on
   intra-file helpers (measureExpect family in
   HardcoreLemma; sdInstance/dist lemmas in
   StatisticalDifference), so the true vendored closure is
   unmeasured and plausibly several hundred lines with
   extraction-error risk. Priced as fallback only.

(c) File-exclusion at bump: drop HillAssemblySpec and its
   import closure from the v4.37 build. Direct importers in
   repo (scratch import graph from loop_02): AcceptMatingSpec,
   ArityAcceptSpec, DefaultChainSpec, MetaComplexitySpec,
   WorldWebSpec (5). Depth-2 via ArityAcceptSpec:
   ExactCharacterization, PrfKill2Converse,
   PrgKill2Converse. Total excluded: up to 8 top-level
   files plus HillAssemblySpec itself. Edit count: 0 lines
   (build exclusion only). Risk: loses the Hill assembly
   interface and its downstream specs at v4.37; any file
   importing the excluded set fails bad-import if still
   built. Verification needed: none (absence is the point).
   Priced as fallback if (b) is rejected on provenance
   grounds.

## 3. SCRATCH VERIFICATION OF THE WINNER (b1)

Scratch-only application in lockstep-test: vendored copies
HillHardcoreLocal.lean (verbatim v4.36.0 HardcoreLemma) and
HillStatisticalLocal.lean (v4.36.0 StatisticalDifference
trimmed as above) added as scratch libs; scratch
HillAssemblySpec.lean import lines 3 and 6 pointed at the
local modules (byte-exact copy otherwise; an earlier
text-mode edit corrupted UTF-8 and was redone byte-exact,
recorded here because it cost two build cycles). Builds
through the wrapper (owner frontierlockstep, single lake
build command per Run):

- Attempt 1 (whole vendored StatisticalDifference):
  EXIT=1. HillHardcoreLocal Built (136s). Failures quoted:
  "HillStatisticalLocal.lean:353:30: error: Function
  expected at encPair" and ":385:30: same", in
  exists_polyTime_polarize_statisticalDifference (old line
  350) and exists_polyTime_polarize_mapsTo_statisticalDifference
  (old line 382) only. The 3 declarations Hill uses
  (lines 108, 137, 154) compiled. Cause: encPair identifier
  gone or renamed in a v4.37.0 dependency (unknown
  identifier, autoImplicit bound it as a variable).
  Fallback applied in scratch: trim those 2 theorems.
- Attempt 2 (trimmed, first ends): EXIT=1,
  "HillStatisticalLocal.lean:347:0: error: Invalid name
  after end: Expected Polarization, but found Witnesses"
  (scratch trim error, namespace stack at the cut is
  PaperLib.Computability.Complexity.Polarization).
- Attempt 3 (trimmed, corrected ends Polarization +
  PaperLib.Computability.Complexity): EXIT=0.
  "Built HillStatisticalLocal (3.4s)" (replay-fast; full
  compile in attempt 1 reached line 353 with errors only
  in the trimmed theorems), "Built HillAssemblySpec
  (538s)", "Built AcceptMatingSpec (18s)", "Built
  ArityAcceptSpec (190s)", "Build completed successfully
  (9098 jobs)", BUILD-END EXIT=0. Warnings only otherwise
  (module-system import note; Real.exp_nat_mul deprecation
  in the vendored file, warning only).

Winner statement: resolution (b1) as trimmed makes
HillAssemblySpec and both cascades compile at v4.37.0 in
scratch with 2 import-line edits plus 2 vendored local
files at bump time. UNAPPLIED in the repo (repo
HillAssemblySpec.lean untouched, verified by git status in
the room report).

## 4. PRE-EXISTING REDS TRIAGE

Method: fresh repo builds at current pins through the build
slot (one wrapper Run, owner frontierlockstep:
lake env lean BridgeTransferShadow.lean, then B1.lean, in
PvNP-Lean/lean, read-only, no edits). Both files are
unchanged in git since before loop_02 (BridgeTransferShadow
last touched by 3653e3da bridgetransfer_05; imports
SlotIIAtom only), so loop_02's spot-checks and these fresh
builds measure the same source.

BridgeTransferShadow.lean: GENUINE REPO RED at HEAD, not a
scratch artifact. Fresh repo build: 1 error line,
"BridgeTransferShadow.lean:3260:12: error: unsolved goals"
with goal state (quoted from the fresh log, identical to
loop_02 and to the scratch v4.37.0 log):
  c : CircApp.Circ, O : Nat -> Bool, acode F : Nat,
  hz : CircApp.leakZeroAt O (CircApp.assign acode) c,
  hF : OEvalnQ O F (CircApp.progL acode c) 0 =
    some (if (CircApp.evalC O (CircApp.assign acode) c).1
      = true then 1 else 0,
      (CircApp.evalC O (CircApp.assign acode) c).2.1)
  |- (match some (if (CircApp.evalC O (CircApp.assign
      acode) c).1 = true then 1 else 0,
      (CircApp.evalC O (CircApp.assign acode) c).2.1) with
    | some (_y, q) => (F, q) | none => (F, 0))
    = (F, CircApp.queriesOf O (CircApp.assign acode) c)
Cause: the proof at line 3260, `exact ⟨F, by rw [tmCost,
hF]⟩` in b1_lazy_tmCost_at_leakZeroAt, rewrites with hF but
leaves the match goal above unclosed (needs match reduction
and the queriesOf identification). Discrepancy flagged, not
resolved here: bridgetransfer_05 (3653e3da, the commit that
introduced this theorem) claims EXIT=0 for the file; two
independent fresh repo builds (loop_02 spot-check and this
loop, both lake env lean at v4.36.0 through the wrapper)
give EXIT=1 with the identical single error. Owner:
bridge room. Not fixed in this loop, per task.

B1.lean: GENUINE REPO RED at HEAD, not a scratch artifact.
Fresh repo build: "B1.lean:12:0: error: Not a definitional
equality: the conclusion should be an equality, but is
allW12 11 0 = true and allW12 11 2048 = true and ..."
(18-way conjunction over allW12 11 *) and
"B1.lean:12:37: error: Type mismatch rfl has type ?m.2 =
?m.2 but is expected to have type ReceiptRung12w".
Cause: ReceiptRung12w no longer unfolds to the single
equality the run-299 probe comment assumes (comment:
ReceiptRung12w = allW12 10 0 = true; actual form is the
allW12 11 conjunction), so the rfl term cannot elaborate.
Statement.olean dependency is present in both repo and
scratch; the error is identical at v4.36.0 and v4.37.0.
Owner: B1 probe lineage (run 299); no active owner room
named in repo. Fix price: 1 site (prove the conjunction or
retire the probe). Not fixed in this loop, per task.

## 5. UPDATED READINESS

R1: RESOLVED in scratch (winner (b1) verified EXIT=0,
section 3), UNAPPLIED in repo pending the bump loop's
main-session decision (vendored files enter the repo at
bump time with upstream license headers, per section 2).
R2/R3 (loop_03 numbering): B1 and BridgeTransferShadow
remain genuine reds at HEAD at both pins; they gate any
whole-repo EXIT=0 claim but are not bump-caused. The bump
loop must fix or explicitly waive them (waiving
BridgeTransferShadow waives its bridge claims, per loop_03).
R4 (coverage): unmeasured remainder from loop_02 stands
until the loop_05 rehearsal / loop_06 bump rebuild measures
it file by file.
Ready-to-bump assessment: READY TO REHEARSE (loop_05
scratch full rebuild with the R1 winner applied in scratch),
NOT ready to bump the real repo until main GO (quiet
window) and R2/R3 fix-or-waive decisions are recorded.

## SYNTHESIS

Commits: this record, plus the FrontierLockstep2Shadow.lean
R1 append if made, land in one commit in this loop. Scratch
files (HillHardcoreLocal.lean, HillStatisticalLocal.lean,
edited scratch HillAssemblySpec.lean, logs) are not
committed.
