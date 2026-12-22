# Loop frontierlockstep_03 (B3a): v4.37.0 bump patch spec (preparation only)

DECIDES: the exact patch, sequence, and risk register for the
eventual coordinated v4.37.0 lockstep bump, so the bump loop
itself is a mechanical application with pre-named rollback
conditions. This loop edits NO Lean file and NO pin; it is a
record only. The actual bump runs only after sq32, collapse33,
and bridgecoding19 have landed and the main session confirms
a quiet window (no sister lean/lake running).
HOURS: one patch spec, one sequence, one risk register.
PRIOR CASE: loop_frontierlockstep_01 (1ada2fc2, SlotIIAtom and
ThrCheck green at v4.37.0 in scratch, PaperLib rename found);
loop_frontierlockstep_02 (whole-repo measurement: green
oleans 22 top-level plus root plus 37 subtree, HillAssemblySpec
genuine red, B1 and BridgeTransferShadow pre-existing reds,
remainder unmeasured).
ANALOGUE: loop_clockfreephi_16 slot/contention disclosure
precedent; the machine-wide build slot wrapper
(lean-build-slot.ps1) now serializes builds by construction.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim. No pin is changed by this record.

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain
item B3a (frontier tier port, bump preparation leg). This
record prepares the bump; it decides no verdict item and
performs no bump.

## QUESTION (effect terms)

When the quiet window comes, the bump loop should not have to
re-derive the pin set, the edit locations, or the rollback
rule. This record fixes all three from the measured scratch
graph of loop_01 and loop_02, with every expected rev quoted.

## DOMAIN CENSUS

- Edit surface (repo): lean/lean-toolchain, lean/lakefile.toml,
  lean/lake-manifest.json (regenerated, never hand-edited).
- Measured graph (scratch lockstep-test, loop_01): toolchain
  leanprover/lean4:v4.37.0; mathlib b19a33db; cslib 563b555c
  via frontier path at clone 4e305867; PaperLib 7f255308;
  TauCeti 8da081f3 transitive.
- Gating files (loop_02): named in the risk register below.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Use, per line (carried from loop_01 and loop_02, re-read
here): Fig 6 :32: this spec is a description built from the
scratch instrument already returning measured outcomes; the
bump loop must still run the real build. Fig 8 :40-42:
HillAssemblySpec's missing PaperLib modules are
unreachable-at-this-budget in the v4.37 graph (the content
may exist under a new name or module; remedy is search of
the PaperLib v4.37 tree before the bump, not a new atom),
while nothing in loop_02 showed an underivability fact.

## 1. EXACT BUMP PATCH SPEC (per file)

lean/lean-toolchain (1 line):
- from: leanprover/lean4:v4.36.0
- to: leanprover/lean4:v4.37.0
- expected diff: 1 line changed.

lean/lakefile.toml: current requires are mathlib rev
"v4.36.0" and FormalPapers rev "v4.36.0". Edits:
(a) mathlib: rev "v4.36.0" to rev "v4.37.0" (resolves to
    b19a33db3379b26e9dd8e640ee93c4f0548fca0a, verified in
    clone manifest, FormalPapers v4.37.0 manifest, and
    TauCeti v4.37.0 manifest, all byte-identical).
    Expected diff: 1 line.
(b) FormalPapers require: REPLACE name "FormalPapers" with
    name "PaperLib" AND rev "v4.36.0" with rev "v4.37.0"
    (upstream package rename at v4.37.0; resolves to
    7f25530861ff70bbdf0eaaf1e2710275dd63c378). The v4.36.0
    lockstep comment block above this require must be
    updated or removed in the same edit (it names the old
    pin). Expected diff: 2 lines plus comment lines touched
    (about 6 lines region).
(c) ADD frontier require (new, about 5 lines): name
    "cslib-frontier", git
    "https://github.com/cslib-community/cslib-frontier.git",
    rev at the clone state measured here (HEAD
    4e3058677529fddd9cbef66184387b976c00e4b0) or the matching
    release branch once cut. This drives cslib rev
    563b555c8d96cd552e9943adf7bf560801c12603 transitively
    (frontier lakefile comment: Mathlib comes through
    cslib's pin; bump SHA with toolchain). Do NOT pin cslib
    or mathlib separately beyond (a); do NOT path-depend in
    the repo bump (path was scratch-only).
(d) TauCeti: NO direct require expected. PaperLib v4.37.0
    itself requires TauCeti v4.37.0, resolving to
    8da081f38942c3b2b4930ac863f772106d6ef9d8 in the merged
    manifest (as in scratch). Add a direct require only if
    manifest regeneration resolves TauCeti differently;
    that deviation is a rollback-review trigger (below).
    Expected diff: 0 lines.
Total lakefile diff: about 8 to 14 lines including comments.

lean/lake-manifest.json (regenerated, never hand-edited):
Regeneration steps for the bump loop, in order:
1. Apply the toolchain and lakefile edits above.
2. In lean/, run lake update (through the build slot
   wrapper; this fetches PaperLib and TauCeti checkouts and
   rewrites the manifest).
3. Verify the regenerated manifest pins, by grep: mathlib
   rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a; cslib rev
   563b555c8d96cd552e9943adf7bf560801c12603; PaperLib rev
   7f25530861ff70bbdf0eaaf1e2710275dd63c378; TauCeti rev
   8da081f38942c3b2b4930ac863f772106d6ef9d8. Any mismatch is
   a stop-and-review, not a silent accept. (Transitive
   main-branch pins such as plausible, batteries, aesop may
   legitimately differ from scratch if upstream mains moved;
   the four named revs may not.)
4. Run lake exe cache get for mathlib (cache speed build,
   the Run 1394 precedent), then the full serialized rebuild
   (sequence below).
Expected diff: manifest entries for mathlib, PaperLib
(replacing FormalPapers), TauCeti (new), cslib and frontier
(rev bumps), plus transitive rev updates; on the order of
100 to 300 changed lines in JSON (exact count depends on
transitive main movement during step 2; the four named revs
are the contract, not the line count).

No .lean file is edited by the pin patch itself. Code edits
belong to the gating register below and are separate,
reviewable changes, not part of the pin commit unless the
bump loop explicitly bundles a trivial rename (see rollback
rule).

## 2. SEQUENCE FOR THE BUMP LOOP ITSELF

Preconditions (all required, checked by main session):
- sq32, collapse33, bridgecoding19 landed on main.
- Quiet window confirmed: no sister lean/lake process running
  and the build slot free (wrapper owner none).
- Hill leg resolved or explicitly waived in writing by the
  bump loop owner (risk register R1). Without this the bump
  does not start.

Steps:
1. Acquire the build slot for the whole bump (wrapper,
   owner named for the bump loop). All builds in steps 2 to
   5 run through the wrapper, one at a time, machine-wide.
   (Nested python loops under wrapper Run lost the slot in
   loop_02; run each lake/lean invocation as its own wrapper
   Run command, or hold the slot via Acquire with heartbeat
   touches and a single foreground loop shell.)
2. Apply the pin patch (section 1) in one commit-sized edit
   set: toolchain, lakefile, regenerated manifest (steps
   2 to 3 of the manifest procedure). Verify the four revs.
3. Serialized rebuild: lake exe cache get; then build
   SlotIIAtom first (the import root), then every top-level
   lean file, then the LeanReceipts subtree, then scripts,
   each as its own wrapper Run invocation (lake build per
   target or lake env lean per file), recording EXIT and
   first error lines per file. Order within the subtree by
   dependency (bases first) to surface base failures early.
4. Compare per-file outcomes against the loop_02 register:
   green must stay green; unmeasured files become measured;
   any new red is named with file, line, and message.
5. Land the bump as one commit (pins plus any trivial-rename
   fixes explicitly listed), pull --rebase --autostash,
   push, through the slot discipline for any verification
   build after landing.

Rollback condition: ANY file EXIT=1 that is not fixed by a
trivial rename (single-symbol rename with the replacement
quoted from the v4.37.0 tree) stops the bump: revert the pin
commit (toolchain, lakefile, manifest back to v4.36.0 set),
keep the per-file logs as the priced fix list, and do not
land a partial bump. A second rollback trigger is any
manifest rev mismatch in step 3 of the manifest procedure.

## 3. RISK REGISTER (gating files from loop_02 measurement)

R1 (BLOCKER, genuine): lean/HillAssemblySpec.lean. At
   v4.37.0: bad import
   PaperLib.Computability.Complexity.HardcoreLemma and
   PaperLib.Computability.Complexity.StatisticalDifference
   (both absent from the PaperLib v4.37.0 tree; verified by
   filename search). At v4.36.0: EXIT=0 (spot-checked,
   759.0s under contention). Cascades:
   lean/AcceptMatingSpec.lean and lean/ArityAcceptSpec.lean
   (bad import HillAssemblySpec, 0 own edits once R1 clears).
   Bump gate: resolve the content location in PaperLib
   v4.37.0 (search declarations, not filenames) or replace
   the two imports and their uses, priced in loop_02 as at
   least 2 import sites plus unmeasured use sites. Until
   R1 is resolved or waived, the bump does not start.

R2 (pre-existing, waiver or fix required): lean/B1.lean:12:0
   rfl against conjunction goal. EXIT=1 at BOTH pin sets
   (spot-checked at v4.36.0, 8.1s). Not bump cost, but blocks
   any whole-repo EXIT=0 claim. Fix price: 1 site.

R3 (pre-existing, waiver or fix required):
   lean/BridgeTransferShadow.lean:3260:12 unsolved goals in
   b1_lazy_tmCost_at_leakZeroAt. EXIT=1 at BOTH pin sets
   (spot-checked at v4.36.0 through the wrapper, identical
   first error). Fix price: 1 proof site. Note: this file is
   the B1/B3 bridge carrier; waiving it waives those bridge
   claims explicitly, which the bump loop record must state.

R4 (coverage risk): UNMEASURED at v4.37.0 after loop_02:
   top-level 75 files, LeanReceipts subtree 541 files,
   scripts 20 files. Green measured: 22 top-level plus
   LeanReceipts root plus 37 subtree (phase-1 oleans).
   Any of the unmeasured files may contain further genuine
   reds (renames such as dif_pos class, removed PaperLib or
   Mathlib modules, module-system hard failures). The bump
   loop's serialized rebuild (sequence step 3) is the
   measurement; R4 is discharged only by that rebuild's
   per-file table, not waived by this spec.

R5 (load risk): large base modules OOM-panicked under
   parallel load in loop_02 phase 1 (Block4 region,
   allocation failures). Mitigation is procedural: the
   wrapper runs one build at a time with CPU and free-RAM
   load checks; per-file wrapper invocations in sequence
   step 3 avoid parallel lean workers on the big bases.
   An OOM abort (0xC0000409 class) during the bump is a
  wait-and-retry event through the wrapper, recorded, not a
   rollback trigger by itself; a repeated OOM on the same
   file run alone is a rollback-review trigger.

## VERDICT (preparation)

READY-TO-BUMP: NO, not yet. The patch spec and sequence are
complete and mechanical, but R1 (HillAssemblySpec genuine
red) blocks the start, R2 and R3 require fix-or-waive
decisions, and R4 requires the bump loop's own rebuild to
discharge. When sq32, collapse33, and bridgecoding19 have
landed, R1 is resolved in scratch (content located or
imports replaced, measured EXIT=0 at v4.37.0), and main
confirms a quiet window, this spec is ready to execute as
written. No Lean edits were made in this loop; this record
is the only output.

## SYNTHESIS

Commits: this record lands in one commit in this loop
(hash in the room report), after loop_frontierlockstep_02.
No repo pin, lakefile, toolchain, manifest, or .lean file is
changed by this loop.
