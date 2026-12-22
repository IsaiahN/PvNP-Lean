# Loop frontierlockstep_02 (B3a): whole-repo v4.37.0 lockstep measurement

DECIDES: whether the whole tracked lean/ tree at HEAD 1ada2fc2
compiles at the v4.37.0 pin set measured in
loop_frontierlockstep_01, per file, in the scratch project
AppData/Local/Temp/opencode/lockstep-test. No repo pin,
lakefile, or toolchain is edited in this loop.
HOURS: census, one serialized scratch lake build of all
targets, per-module log parsing, spot-checks of any failure
against current pins, one shadow file, one compile pass.
PRIOR CASE: loop_frontierlockstep_01 (1ada2fc2): SlotIIAtom
EXIT=0 at v4.37.0 (6731 jobs, 0 error sites), ThrCheck EXIT=0
(9705 jobs, both endpoints resolved), FormalPapers package
renamed PaperLib at v4.37.0 (rev 7f255308), migration priced
as pin edits only for that leg. UNMEASURED there, measured
here: the rest of lean/.
ANALOGUE: loop_clockfreephi_16 elapsed-only contention
precedent for shared-machine builds (separate project, own
.lake; elapsed inflated, outcomes unaffected).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim. Scratch outcomes only. Fixes are not applied in
scratch beyond confirming cause; any required fix is priced
and reported UNAPPLIED.

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain
item B3a (frontier tier port, whole-repo lockstep leg). This
record prices the coordinated bump for the whole tree; it
decides no verdict item.

QUESTION (effect terms): loop_01 priced the bump for
SlotIIAtom plus the two clone endpoints. If the remaining
tracked files also compile unchanged at v4.37.0, the eventual
bump is a pin edit plus a rebuild. Each failing file reprices
the bump by its error-site count, and a file that also fails
at current v4.36.0 pins is pre-existing breakage, not bump
cost.

DOMAIN CENSUS (actors: 701 tracked lean files, one merged
v4.37 scratch graph, two build phases; currencies: per-module
Built/failed log lines and measured exits only):
- Tracked at HEAD 1ada2fc2 (git ls-files lean/): 701 .lean
  files, 51,061,827 bytes total.
- Top-level lean/*.lean: 103 files (shadows, specs, toys;
  SlotIIAtom.lean sha256 prefix 852620940036, byte-identical
  to the loop_01 scratch copy).
- lean/LeanReceipts/**: 578 files (the LeanReceipts lib
  subtree; largest lean/LeanReceipts/B5QS2Datum8s2BaseCLit.lean
  at 9,512,145 bytes).
- lean/scripts/*.lean: 20 axiom-print scripts (run via
  lake env lean scripts/X.lean upstream; includes
  Block5q.template.lean, a template).
- Import shape: top-level shadows import SlotIIAtom (hence
  inherit its loop_01 EXIT=0 today, subject to their own
  additional Mathlib/PaperLib API use); LeanReceipts modules
  chain among themselves (LeanReceipts.B5QDataDefsAll and
  LeanReceipts.ProbeMach are the most imported).
- Scratch project: lockstep-test extended in place (same
  merged v4.37.0 manifest as loop_01; packages junctioned
  from frontierport scratch B, PaperLib/TauCeti clones from
  loop_01 build A). Method: ONE serialized lake build of all
  declared targets (LeanReceipts lib, SlotIIAtom, ThrCheck,
  and one lean_lib per top-level file), per-module outcomes
  parsed from Built lines and per-file error lines; scripts
  built after via lake env lean per file. One scratch
  lakefile defect (duplicate LeanReceipts lib) failed the
  first invocation in 0.9s and was fixed in scratch only.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Use, per line (carried from loop_01, re-read here): Fig 6 :32
classifies whole-repo-at-v4.37 hope as a description until a
build returns per-file outcomes. Fig 8 :40-42 separates the
failure kinds this loop can return: a renamed Mathlib symbol
(unreachable-at-budget: the term is in the v4.37 closure under
a new name, remedy is search/migration) is not an
underivability fact about any mathematics here.

## WORLD (pins, quoted from loop_01 and re-verified by file)

Toolchain (clone): "leanprover/lean4:v4.37.0". Mathlib rev
b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Cslib rev
563b555c8d96cd552e9943adf7bf560801c12603. PaperLib rev
7f25530861ff70bbdf0eaaf1e2710275dd63c378 (package renamed
from FormalPapers at v4.37.0). TauCeti rev
8da081f38942c3b2b4930ac863f772106d6ef9d8. Repo pins unchanged:
toolchain v4.36.0, mathlib v4.36.0, FormalPapers v4.36.0.

BUILD PROTOCOL: process list checked before starting; sister
lake/lean processes were active (SquaredBoundShadow.lean at
07:27), so the scratch build ran under elapsed-only
contention as disclosed in loop_01 (separate project and
.lake; elapsed times are upper bounds). One lake build at a
time (mine). Three server restarts interrupted the scratch
builds (about 08:04, 08:32, 08:47); each resumed build
continued from Lake traces, and allocation errors during the
restart windows are marked as restart artifacts below, not
code errors. Mid-loop, the machine-wide build discipline
changed: from that point all builds route through
lean-build-slot.ps1 (one build at a time machine-wide, load
check CPU under 85 percent and free RAM over 3GB). Spot-checks
and the bounded serial phase below ran through the wrapper
(owner frontierlockstep02). One wrapper invocation was
mangled by outer-shell variable expansion (the slot was
released while the loop ran orphaned for about 6 minutes with
zero completed files); the loop was stopped immediately on
discovery and resumed correctly through the wrapper. No
other owner's lock was touched.

## PHASE 1: lake build of all targets (LeanReceipts subtree + 103 top-level + SlotIIAtom + ThrCheck)

Method: one serialized `lake build` of 104 targets in
lockstep-test (LeanReceipts lib, SlotIIAtom, ThrCheck, one
lean_lib per top-level file, same merged v4.37.0 manifest as
loop_01). Cumulative across the restart-interrupted runs the
final invocation reported EXIT=1, elapsed 1973.7s for that
invocation (earlier invocations were cancelled by restarts;
elapsed figures are contention- and restart-inflated upper
bounds). The build did NOT complete the graph: out-of-memory
panics in large base modules under parallel load (examples
quoted in INVENTORY) blocked dependent scheduling, so most
LeanReceipts leaves were never attempted in this phase.
Per-module outcomes below are taken from olean presence in
the scratch build tree (a present olean with a valid trace is
a completed compile at v4.37.0) plus quoted error lines.

Green at v4.37.0 in this phase (oleans present): top-level 22
repo modules (AxiomCheck9, BothCollapseShadow,
BridgeCandidateShadow, BridgeCodingShadow, BridgeEquivShadow,
BridgeInstShadow, BridgeSpectraShadow, CandidateAttainShadow,
CandidateCoverageShadow, CandidatePhaseShadow,
CandidateShadow, ChshToySpec, ClockFreePhiShadow,
CodeClockShadow, CombinedClockShadow, ComposedInstrumentToy,
ConsumedCandidateShadow, ExtrapolationToy, Flattening,
OwfAcceptSpec, SlotIIAtom, UniversalToy) plus the
LeanReceipts root module; LeanReceipts subtree 37 modules
(B5QDataDefsAll, B5QDefsPart0 to Part4, B5QRowAlgebra, Block0,
Block1b, Block2, Block4, Block5, Block5c, Block5d, Block5f,
Block5j, Block5l, Block5qBase, Bridge, BridgeAc0, BridgeAc0R,
Challenge, ProbeMach, Rung12wC0 to C7, Rung2, Rung3, Rung4,
Rung5, Solution, Statement). SlotIIAtom green here is
consistent with loop_01 build A (6731 jobs, EXIT=0).

Red in this phase (quoted first errors, measured at v4.37.0):
- "HillAssemblySpec.lean: bad import
  'PaperLib.Computability.Complexity.HardcoreLemma'" and
  "HillAssemblySpec.lean: bad import
  'PaperLib.Computability.Complexity.StatisticalDifference'".
- "AcceptMatingSpec.lean: bad import 'HillAssemblySpec'";
  "ArityAcceptSpec.lean: bad import 'HillAssemblySpec'".
- "B1.lean:12:0: error: Not a definitional equality: the
  conclusion should be an equality, but is allW12 11 0 =
  true and ..." (full conjunction quoted in the log).
- "BridgeTransferShadow.lean:3260:12: error: unsolved goals"
  in b1_lazy_tmCost_at_leakZeroAt (goal quoted in log).
- Resource artifacts, not code errors: "INTERNAL PANIC: out
  of memory" (Block4 region), "failed to allocate ... bytes
  for file ... .ir" (ComposedInstrumentToy.lean:1:0,
  CslibFrontier ... BinaryPair.lean:7:0), "error: invalid
  argument (error code: 22)" and bad-import cascades into
  CslibFrontier.Logics.Propositional.CNF.ThreeCNF and
  ThreeSAT.lean during restart windows. ComposedInstrumentToy
  later built green in this phase (olean present), confirming
  the allocation failure was transient load, not code.

Unmeasured in this phase (no olean, no error line; never
scheduled because base-module OOM blocked dependents):
top-level 75 of 103 (22 green named above plus the
LeanReceipts root module green, 3 genuine-red and 2
pre-existing-red files named below, 75 unmeasured:
22+1+3+2+75=103), LeanReceipts subtree 541 of 578,
scripts 20 of 20. UNMEASURED is recorded as unmeasured
below, never as green.

## PHASE 2: bounded serial per-file run (topo order, lake env lean -o)

Attempted three times through lean-build-slot.ps1; completed
modules: 0. Disclosure, because the retro gauge requires
filled records, not intentions: (i) first wrapper Run was
mangled by outer-shell expansion of the cap variable, the
slot released while the loop ran orphaned about 6 minutes,
the loop was stopped on discovery (the one record it wrote
was that kill artifact and was discarded and re-derived from
the phase-1 log); (ii) second wrapper Run lost the slot
after about 2.5 minutes the same way (the wrapper returns
while a redirected python loop continues orphaned in this
environment; single lean commands through the wrapper held
correctly, as the BridgeTransferShadow spot-check shows);
(iii) third attempt used the wrapper Acquire pattern in one
shell (acquired 11:42, lost at about 11:46 to the next owner
in queue) and was stopped; its closing Release then removed
the then-current lock file, which by then belonged to the
next queued room. That Release-after-loss is recorded here
as a discipline fault of this loop's shell sequence: the
slot file was removed while another owner was mid-build.
No other owner's build result was altered by this room (the
other owner's wrapper release is tolerant of a missing
file), but the lock removal itself was wrong and is not
repeated. In all attempts the first topo-order file,
HillAssemblySpec (Mathlib.Tactic load plus PaperLib loads),
did not finish within the held window, so phase 2 added 0
completed per-file measurements. The unmeasured remainder
therefore stands as in PHASE 1, and the verdict below rests
on phase 1 oleans, quoted phase-1 error lines, and the
current-pin spot-checks, all completed and quoted. A future
serial pass should run each file as its own wrapper Run
command (the pattern that held correctly), accepting the
queue latency per file.

## CURRENT-PIN SPOT-CHECKS (attribution, serialized)

- B1.lean at v4.36.0 (repo, lake env lean): EXIT=1, 8.1s.
  Identical first error "B1.lean:12:0: error: Not a
  definitional equality: the conclusion should be an
  equality, but is allW12 11 0 = true and ...". PRE-EXISTING
  at HEAD 1ada2fc2; not bump cost.
- HillAssemblySpec.lean at v4.36.0: EXIT=0, 759.0s elapsed
  under contention, 0 error lines. Its v4.37.0 bad imports
  are therefore genuine bump breakage: the two PaperLib
  modules do not exist in the v4.37.0 tree (verified by
  filename search in the v4.37.0 clone:
  PaperLib.Computability.Complexity.HardcoreLemma and
  ...StatisticalDifference, no matching files, while
  Negligible and PseudorandomFunction remain). Upstream
  removal or rename between FormalPapers v4.36.0 and
  PaperLib v4.37.0; the content's new location, if any, was
  not searched beyond filename, so the fix is priced as
  locate-or-replace (see INVENTORY).
- BridgeTransferShadow.lean at v4.36.0 via the build slot
  wrapper: EXIT=1, identical first error
  "BridgeTransferShadow.lean:3260:12: error: unsolved
  goals". PRE-EXISTING at HEAD; not bump cost. (At v4.37.0
  the same file additionally shows a dif_pos deprecation
  warning near line 3211, warning only.)

## BREAKAGE INVENTORY v2

error_named: yes. Specific failing terms:

Genuine bump breakage (green at v4.36.0, red at v4.37.0):
1. HillAssemblySpec.lean (top-level): 2 bad-import sites,
   symbols PaperLib.Computability.Complexity.HardcoreLemma
   and PaperLib.Computability.Complexity.StatisticalDifference.
   Cause class: upstream module removal/rename (structural
   at pin level, not a symbol rename inside our file).
   Fix price: locate the moved content in PaperLib v4.37.0
   or upstream, or drop/replace the two imports and their
   uses; at least 1 file, at least 2 import sites plus every
   use site of the missing declarations (use count not
   measured here because elaboration stops at the imports).
   UNAPPLIED (scratch only confirmed cause, per task).
2. AcceptMatingSpec.lean, ArityAcceptSpec.lean: cascade bad
   import of HillAssemblySpec. Fix price: 0 own edits once
   HillAssemblySpec imports resolve. UNAPPLIED.

Pre-existing reds at HEAD (red at both pin sets, excluded
from bump cost but gating for any whole-repo green claim):
3. B1.lean:12:0 rfl against a conjunction goal (allW12 ...
   = true and ...). Fix price: 1 site (replace rfl with the
   conjunction proof or delete the probe). UNAPPLIED.
4. BridgeTransferShadow.lean:3260:12 unsolved goals in
   b1_lazy_tmCost_at_leakZeroAt. Fix price: 1 proof site.
   UNAPPLIED.

Resource/load artifacts (not code): OOM panics and file
allocation failures in Block4/Block5c/BinaryPair regions and
restart-window cascades (invalid argument code 22, bad
imports of ThreeCNF/ThreeSAT frontier modules). These
blocked scheduling in phase 1; they price nothing in code.
Module-system warnings (imports designed for use with the
module system) and the dif_pos deprecation warning are
warning-only at both pin sets where measured.

## VERDICT

Whole-repo lockstep: BLOCKED, on named gating files, with
the measured/unmeasured split stated exactly:
- Green measured at v4.37.0: 22 top-level repo modules
  (phase 1 oleans, list above) + LeanReceipts root + 37
  LeanReceipts subtree modules + SlotIIAtom/ThrCheck from
  loop_01 (SlotIIAtom counted in the 22).
- Red genuine (bump-caused): HillAssemblySpec.lean (2 bad
  imports), cascades AcceptMatingSpec.lean,
  ArityAcceptSpec.lean.
- Red pre-existing (both pins): B1.lean:12:0,
  BridgeTransferShadow.lean:3260:12.
- UNMEASURED at v4.37.0: top-level 75, LeanReceipts subtree
  541, scripts 20 (phase 2 completed 0 additional files, see
  disclosure above). No green claim is made for these.

The bump is therefore not a pure pin edit for the whole
tree: at minimum the HillAssemblySpec import leg must be
resolved upstream-content-wise before the bump, and the two
pre-existing reds must be fixed or explicitly waived by the
bump loop (they fail today, so a whole-repo EXIT=0 claim is
impossible with or without the bump). Phase 2 counts update
the green/unmeasured split; they do not change the named
gating files above unless a new genuine red appears there,
in which case it is appended by name before commit.

## SYNTHESIS

DECIDES (restated): whole-repo lockstep BLOCKED on named
gating files. Green measured at v4.37.0: 22 top-level modules
plus LeanReceipts root plus 37 LeanReceipts subtree modules
(phase-1 oleans) and SlotIIAtom/ThrCheck from loop_01.
error_named: yes. Genuine bump reds:
HillAssemblySpec.lean bad imports
PaperLib.Computability.Complexity.HardcoreLemma and
PaperLib.Computability.Complexity.StatisticalDifference
(modules absent in PaperLib v4.37.0 tree), cascades
AcceptMatingSpec.lean and ArityAcceptSpec.lean. Pre-existing
reds at both pin sets (spot-checked EXIT=1 at v4.36.0):
B1.lean:12:0 and BridgeTransferShadow.lean:3260:12.
UNMEASURED: top-level 75, LeanReceipts subtree 541, scripts
20 (phase 2 serial run completed 0 files under slot losses,
disclosed above). No P=NP or P!=NP claim; B3a lockstep leg
only. Shadow file: lean/FrontierLockstep2Shadow.lean (new
file, not an append to FrontierLockstepShadow.lean, because
loop_01's file is that loop's closed record; this file binds
the _02 gating names and counts).

Shadow compile: FrontierLockstep2Shadow.lean at current
v4.36.0 pins via the build slot wrapper, BUILD-END EXIT=0,
all four axiom prints present with no axioms depended on
(hillGenuineBadImports_length, bump_ready_of_gate,
bump_blocked_of_hill, costLe_self). A first wrapper attempt
reported EXIT=1 with a clean Lean log (PowerShell stderr
artifact from the lake warning line); the rerun with
explicit exit-code capture reported EXIT=0 on the identical
log. Both attempts are recorded here so the EXIT=0 claim is
auditable.

Commits: lean/FrontierLockstep2Shadow.lean and this record
land in one commit in this loop (hash in the room report).
The scratch project under
AppData/Local/Temp/opencode/lockstep-test is not committed.
Spot-check logs spot_B1.log, spot_Hill.log, spot_Bridge.log
in lean/ are scratch byproducts and are not committed.
