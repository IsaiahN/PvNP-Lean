# Loop frontierlockstep_05 (B3a): scratch bump rehearsal, critical set

DECIDES: whether the v4.37.0 bump, rehearsed in scratch with
the R1 winner applied, is green on the verdict-critical file
set, under the revised GO conditions recorded below. The real
repo bump (loop_06) waits for main-session GO. No repo pin,
lakefile, toolchain, or .lean file is edited in this loop.
HOURS: one scratch refresh, one serialized critical-set
build sequence through the build slot, per-file log parsing.
PRIOR CASE: loop_frontierlockstep_01 (SlotIIAtom+ThrCheck
green at v4.37.0), loop_frontierlockstep_02 (21f9438d,
whole-repo measurement, R1 gating), loop_frontierlockstep_03
(6b5c1f35, bump patch spec), loop_frontierlockstep_04
(d7ce8f42, R1 winner vendoring scratch-verified EXIT=0,
BridgeTransferShadow and B1 genuine pre-existing reds).
ANALOGUE: loop_clockfreephi_16 contention precedent (now
superseded by the build slot wrapper: all builds here ran
through lean-build-slot.ps1, owner frontierlockstep, single
commands inside one wrapper Run, no nested wrapper calls).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim. Scratch rehearsal only; the real bump is loop_06 on
main GO.

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain
item B3a (frontier tier port, bump rehearsal leg). This
record rehearses the bump on the critical set; it decides no
verdict item and applies no bump.

SCOPE TRIM (quoted instruction, user 2026-12-22): "whole-tree
rehearsal measurement is wasting verdict time; verdict ASAP...
Rehearsal loop_05 scope is now ONLY the verdict-critical
file set at v4.37 in scratch (with vendored R1 winner
applied): SlotIIAtom.lean, BridgeEquivShadow.lean,
BridgeTransferShadow.lean (note: genuine red at HEAD, fix
loop_20 running in sister session  -  if still red in scratch
copy, record RED-DEFERRED-TO-FIX20 with exact error, do not
fix sister file here), BridgeCodingShadow.lean,
TransferDecompShadow.lean, TransferT4BindShadow.lean,
FrontierTierShadow.lean, FrontierPortShadow.lean,
FrontierB3bShadow.lean, FrontierLockstepShadow.lean,
FrontierLockstep2Shadow.lean, HillAssemblySpec.lean,
AcceptMatingSpec.lean, ArityAcceptSpec.lean (+ the 2 vendored
local files). Everything else: record UNMEASURED-DEFERRED-
POSTVERDICT by name/count, no builds."

GO-CONDITION REVISION (quoted, main session audit): "the bump
exclusion zone is shrunk to the import closure of the verdict
files only: lean/SlotIIAtom.lean, lean/BridgeEquivShadow.lean,
lean/TransferT4BindShadow.lean (verified: these import only
SlotIIAtom/Mathlib/PaperLib.Oracle; lakefile
defaultTargets=[LeanReceipts] only). During loop_06 bump
execution, no room edits those three files; ALL other files
(incl BridgeTransferShadow fix room, TransferDecompShadow/
T7sim, classification leftovers) may edit freely  -  wrapper
slot serializes builds anyway, and per-file builds are
independent. Hill vendoring stays in the bump patch (already
scratch-verified EXIT=0; keeps default LeanReceipts target
green at new pins). Revised GO for loop_06 bump: (1)
rehearsal loop_05 critical-set green EXCEPT BridgeTransferShadow
may record RED-PREEXISTING-WAIVED (fix loop_20 running in
sister session, one-token repair identified; if green by
rehearsal time, record green), (2) B1.lean UNMEASURED-WAIVED
(tracked but off critical set, post-verdict triage), (3) no
quiet-window requirement beyond slot acquisition at execution
(wrapper serializes; classification rooms finishing in
parallel fine  -  they do not edit critical-set files).
Rollback rule rescoped: rollback only on critical-set file
EXIT!=0 attributable to bump (non-trivial-rename), waived
pre-existing reds excluded by name."

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Use, per line (carried from loop_01/02/04, re-read here): Fig
6 :32: this rehearsal is the worse instrument (scratch copy
at v4.37 pins with the vendored winner) returning per-file
EXITs before the real bump describes it. Fig 8 :40-42: the
only red in the critical set is unreachable-at-budget at
HEAD itself (pre-existing proof gap, sister fix loop_20),
not an underivability fact and not bump-caused.

## REHEARSAL SETUP

Scratch: lockstep-test refreshed to tracked lean files at
current HEAD (707 tracked .lean: copy via git ls-files;
6 new, 6 changed vs loop_02 copy; top-level 109). Merged
v4.37.0 manifest from loop_01 unchanged (mathlib b19a33db,
cslib 563b555c via frontier path 4e305867, PaperLib
7f255308, TauCeti 8da081f3). R1 winner applied in scratch
only: HillHardcoreLocal + HillStatisticalLocal vendored
libs, scratch HillAssemblySpec import lines pointed at them
(byte-exact, loop_04 verified). Build method: ONE wrapper
Run (owner frontierlockstep) executing lake build for
SlotIIAtom plus the vendored Hill trio and cascades, then
lake env lean per remaining critical file, serialized.
The earlier full-tree loop05.ps1 rehearsal was stopped
under the scope trim after 8 recorded rows (7 measured:
OwfAcceptSpec, HillAssemblySpec, AcceptMatingSpec,
ArityAcceptSpec, AxiomCheck9 green; AxiomCheck red as a
dependency-order artifact missing LeanReceipts.Chunk12
olean; B1 red pre-existing; B2 restart-interrupted at
1062.5s with 0 errors, superseded by this critical-set
scope). Stopping disclosed: the in-flight loop was killed
in scratch only; no repo file was touched by the rehearsal.

## PER-FILE RESULTS (critical set, scratch at v4.37.0)

| File | Result | Evidence (quoted) |
| lean/SlotIIAtom.lean | GREEN EXIT=0 | lake build in crit_hill.log: "Build completed successfully (9119 jobs)" covering SlotIIAtom+Hill trio+cascades; also loop_01 EXIT=0 (6731 jobs) |
| lean/HillHardcoreLocal.lean (vendored, scratch) | GREEN | Built (136s) in loop_04 verify1; included in crit_hill 9119-job success |
| lean/HillStatisticalLocal.lean (vendored, scratch) | GREEN | Built in loop_04 verify4; included in crit_hill success |
| lean/HillAssemblySpec.lean | GREEN EXIT=0 | Built (538s) loop_04 verify4; crit_hill success on refreshed copy; also loop05 row 13.7s EXIT=0 |
| lean/AcceptMatingSpec.lean | GREEN EXIT=0 | Built (18s) loop_04; crit_hill success |
| lean/ArityAcceptSpec.lean | GREEN EXIT=0 | Built (190s) loop_04; crit_hill success |
| lean/BridgeEquivShadow.lean | GREEN EXIT=0 | crit_bridgeequiv.log: 0 errors, axiom prints to EOF (52 prints) |
| lean/BridgeTransferShadow.lean | RED-PREEXISTING-WAIVED | crit_bridgetransfer.log: 1 error, "BridgeTransferShadow.lean:3260:12: error: unsolved goals" (goal quoted in loop_04 section 4); identical at v4.36.0 in repo (loop_02 + loop_04 triage); fix loop_20 in sister session; excluded from rollback rule by name per revised GO |
| lean/BridgeCodingShadow.lean | GREEN EXIT=0 | crit_bridgecoding.log: 0 errors, 228 axiom prints |
| lean/TransferDecompShadow.lean | GREEN EXIT=0 | crit_transferdecomp.log: 0 errors, 49 prints |
| lean/TransferT4BindShadow.lean | GREEN EXIT=0 | crit_transfer.log: 0 errors, 32 prints |
| lean/FrontierTierShadow.lean | GREEN EXIT=0 | crit_tier.log: 0 errors, 12 prints |
| lean/FrontierPortShadow.lean | GREEN EXIT=0 | crit_port.log: 0 errors, 6 prints |
| lean/FrontierB3bShadow.lean | GREEN EXIT=0 | crit_b3b.log: 0 errors, 10 prints |
| lean/FrontierLockstepShadow.lean | GREEN EXIT=0 | crit_lock1.log: 0 errors, 4 prints |
| lean/FrontierLockstep2Shadow.lean | GREEN EXIT=0 | crit_lock2.log: 0 errors, 7 prints (includes loop_04 R1 append) |

Wrapper sequence BUILD-END EXIT=0 (exit of the final
FrontierLockstep2Shadow command; per-file EXITs above are
from each file's own log error counts, not the sequence
aggregate).

Freeze zone (revised GO): SlotIIAtom.lean,
BridgeEquivShadow.lean, TransferT4BindShadow.lean  -  all
GREEN above. No room edits those three during loop_06.

## UNMEASURED-DEFERRED-POSTVERDICT

By count at rehearsal refresh (707 tracked .lean):
- Top-level deferred: 95 of 109 (109 top minus 14 critical
  repo files; includes B1.lean recorded UNMEASURED-WAIVED
  per revised GO item (2), triaged genuine pre-existing red
  in loop_04, post-verdict triage).
- LeanReceipts subtree deferred: 578 of 578.
- Scripts deferred: 20 of 20.
Total deferred: 693. No green claim is made for any deferred
file. Post-verdict P2 measures the rest (per trim
instruction); the rescoped rollback rule covers only the
critical set above.

## VERDICT

READY-FOR-GO under the revised GO conditions: critical set
green except BridgeTransferShadow RED-PREEXISTING-WAIVED
(exact error above, fix loop_20 running in sister session,
not fixed here); B1 UNMEASURED-WAIVED off-set; freeze-zone
3 files green. Real bump loop_06 waits for main-session GO
in-session. Rollback rule (rescoped): rollback loop_06 only
on a critical-set EXIT!=0 attributable to the bump
(non-trivial-rename), waived pre-existing reds excluded by
name (BridgeTransferShadow.lean, B1.lean).

## SYNTHESIS

Commits: this record lands in one commit in this loop. No
repo pin, lakefile, toolchain, manifest, or .lean file is
changed by this loop; all rehearsal edits live in the
scratch project (vendored Hill locals, scratch Hill imports,
logs), which is not committed.
