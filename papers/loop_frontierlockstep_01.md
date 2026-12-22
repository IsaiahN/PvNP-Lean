# Loop frontierlockstep_01 (B3a): coordinated v4.37.0 lockstep bump assessment

DECIDES: whether a coordinated lockstep bump to v4.37.0 is feasible
for PvNP-Lean, measured in a scratch project outside the repo:
does SlotIIAtom.lean compile at the v4.37.0 pin set, and are the
clone endpoints importable in the same Lake graph.
HOURS: census of both pin sets, one scratch project build of
SlotIIAtom alone at v4.37.0, one scratch ThrCheck build
(both endpoints) in the same project, one shadow file, one
compile pass at current pins.
PRIOR CASE: loop_frontierport_01 (d511c444): at current v4.36.0
pins the import is INFEASIBLE (scratch A EXIT=1, 339s, mixed-pin
cache fail); upstream-aligned v4.37.0 is feasible as a pin set
(scratch B EXIT=0, 8517 jobs, 3679.6s cold, ThrSAT built,
exists_accThrSAT_decider resolved; SlotIIAtom and FormalPapers
at v4.37.0 untested; local FormalPapers checkout had no v4.37
tag). This loop tests exactly those two untested legs.
ANALOGUE: the FormalPapers wholesale-copy lockstep onto the
v4.36.0 lane (Run 1394) is the local precedent for the bump
cost form; it corroborates the shape, it is not evidence for
any compile outcome here.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim. Scratch build outcomes only; no repo lakefile, toolchain,
or pin is edited in this loop.

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain
item B3a (frontier tier port, lockstep leg). This record prices
the coordinated bump; it decides no verdict item.

QUESTION (effect terms): if SlotIIAtom compiles unchanged at
v4.37.0 and both clone endpoints resolve in the same graph,
then the lockstep bump is a pin edit plus a rebuild, and the
B3 endpoints can be cited as proved upstream theorems after
the bump. If SlotIIAtom breaks, the breakage inventory (error
sites by symbol, renames vs structural) prices the migration.
If the merged graph fails resolution, the bump is blocked on
the upstream pin graph, not on our code.

DOMAIN CENSUS (actors: two pin sets, one merged scratch graph,
two scratch builds, three named hypothesis legs; currencies:
opened text, ls-remote tags, measured build outcomes only):
- PvNP-Lean pins: lean/lakefile.toml, lean/lean-toolchain,
  lean/lake-manifest.json (v4.36.0 lane).
- Clone pins: cslib-frontier-latest/lakefile.toml,
  lean-toolchain, lake-manifest.json at HEAD 4e305867.
- FormalPapers v4.37.0 upstream: lakefile.toml and
  lake-manifest.json at tag v4.37.0 (fetched by URL in-room).
- TauCeti v4.37.0: lake-manifest.json at tag v4.37.0.
- SlotIIAtom.lean: 8875 lines, imports Mathlib.Tactic,
  Mathlib.Computability.PartrecCode,
  Mathlib.Computability.TuringMachine.ToPartrec,
  PaperLib.Computability.CountingComplexity.Oracle.
- Scratch project: AppData/Local/Temp/opencode/lockstep-test
  (outside repo, not committed), toolchain v4.37.0, path
  dependency on the clone, merged manifest (see WORLD).
- Shadow file: lean/FrontierLockstepShadow.lean (this commit,
  import SlotIIAtom only, compiled at current pins).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line (carried from loop_frontierport_01, same lines,
re-read in this room): Fig 6 :32 classifies the direct-import
hope as a description; the scratch builds are the worse
instrument returning something (a measured outcome per leg).
Fig 8 :40-42 separates the failure kinds this loop can return:
a resolution failure is a pin-graph (budget) fact, a renamed
symbol is a search/migration fact, and neither is an
underivability fact about the mathematics. Fig 5 :65-66
licenses binding each leg (slotOk, thrOk, fpOk) as an ordinary
named term in FrontierLockstepShadow.lean so each leg is
refusable by name against the scratch log.

## WORLD (pins opened and tags fetched in-room, quoted)

Clone: C:\Users\Admin\Desktop\decode\cslib-frontier-latest,
HEAD 4e305867 ("chore(results): record the outside-fleet source
check of the two Nisan entries (#20482)"), clean tree.
Toolchain verbatim: "leanprover/lean4:v4.37.0". Lakefile require
verbatim: name "cslib", git "https://github.com/leanprover/cslib",
rev "563b555c8d96cd552e9943adf7bf560801c12603", comment: "Mathlib
comes transitively through cslib's own pin; never pin it
separately. Bump this SHA together with lean-toolchain (which
must equal cslib's at the SHA)." Clone manifest: mathlib rev
b19a33db3379b26e9dd8e640ee93c4f0548fca0a, inputRev "v4.37.0";
cslib rev 563b555c8d96cd552e9943adf7bf560801c12603.

This repo: HEAD 54e4d0b7 (after d511c444). Toolchain verbatim:
"leanprover/lean4:v4.36.0". Lakefile pins: mathlib rev
"v4.36.0", FormalPapers rev "v4.36.0". Manifest revs: mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, FormalPapers
73c76b4ba5589d4214cc55baeacc7d3984d29c86, cslib inherited
22b39634cb3dc80d829683ad1f65c5680b722309.

FormalPapers upstream (ls-remote in-room, this loop):
"7bc5c09a6a3d1c84df9d1164b1f196c70a19aba0 refs/tags/v4.37.0",
"7f25530861ff70bbdf0eaaf1e2710275dd63c378 refs/tags/v4.37.0^{}".
So a v4.37.0 tag DOES exist upstream; the local checkout in
lean/.lake/packages/FormalPapers is detached at the v4.36.0
commit 73c76b4ba ("Project import generated by Copybara") with
toolchain "leanprover/lean4:v4.36.0", which is why no v4.37 tag
was visible locally in loop_frontierport_01. At v4.37.0 the
upstream lakefile.toml declares name = "PaperLib" (package
renamed from "FormalPapers" at v4.36.0) and requires mathlib
rev "v4.37.0" plus TauCeti rev "v4.37.0"; it no longer requires
cslib or cslib-frontier directly. Its lake-manifest at v4.37.0
pins: TauCeti 8da081f38942, mathlib b19a33db3379, plausible
a8bf4891aaf6, batteries 18769424d1fb, Cli 34f029c3662d. Every
one of those revs is byte-identical to the corresponding rev
in the clone manifest and in scratch B's manifest
(frontierport_b3a_scratch/B437/lake-manifest.json, name
"scratchB437": cslib 563b555c, mathlib b19a33db inputRev
v4.37.0, plausible a8bf4891, batteries 18769424, Cli
34f029c3). TauCeti v4.37.0 manifest likewise pins mathlib
b19a33db. The three v4.37 pin sets are therefore one pin set,
not three near-misses.

Endpoints re-opened in-room: ThrSAT.lean:91 "namespace
Cslib.Circuits.Boolean.SymAnd"; :761 "theorem
exists_accThrSAT_decider (m d : Nat)". NQuasiPNotACC0Thr.lean:109
same namespace; :203-204 "theorem
not_forall_NQuasiP_mem_ACC0Thr : Not (forall L : Language Bool,
(L : Set (List Bool)) in NQuasiP encBits -> L in ACC0Thr)".

Scratch project construction (lockstep-test): toolchain file
"leanprover/lean4:v4.37.0" (exact clone string); lakefile with
SlotIIAtom and ThrCheck libs, path require "cslib-frontier" on
the clone, require name "PaperLib" git formal-papers rev
"v4.37.0" (name corrected for the upstream rename), mathlib
rev "v4.37.0" last; lake-manifest.json merged from scratch B's
manifest (all v4.37 revs byte-identical as above) plus PaperLib
rev 7f25530861ff70bbdf0eaaf1e2710275dd63c378 and TauCeti rev
8da081f38942c3b2b4930ac863f772106d6ef9d8, both inputRev
"v4.37.0"; SlotIIAtom.lean copied verbatim from
PvNP-Lean/lean/SlotIIAtom.lean (372888 bytes). The .lake/packages
directory is a junction to scratch B's packages directory
(mathlib/cslib/etc. at the identical v4.37 revs, with scratch
B's fetched caches); Lake clones PaperLib and TauCeti into it
during the build. This seeding is disclosed: mathlib cache
fetch time is not re-measured, but every PaperLib, TauCeti,
SlotIIAtom, and ThrCheck job is built and counted by Lake in
this build.

BUILD PROTOCOL: one lake build at a time (mine); process list
checked before starting (sister rooms share this machine).
Sister builds were running at first check (lake/lean from
06:34, SquaredBoundShadow.lean, then BridgeCodingShadow.lean
and others cycling) and no quiet window came during about
9 minutes of polling (06:34 to 06:43). The scratch builds were
then run under elapsed-only contention, the loop_clockfreephi_16
precedent: the scratch project is wholly outside the repo with
its own .lake, so sister CPU contention inflates elapsed times
only; job counts, errors, and resolutions are unaffected.
Elapsed times below are therefore upper bounds, and most of
build A elapsed was package cloning (PaperLib, then TauCeti),
not compilation. Two initial scratch invocations failed in
under a second on manifest construction artifacts of this
loop (a hyphenated project name, which Lake's Name syntax
rejects, and a double-encoded guillemet in the copied frontier
manifest entry); both were scratch-only defects, fixed in the
scratch manifest, and neither touches any repo pin (the repo
project name is LeanReceipts, no hyphen).

## SCRATCH BUILD A: SlotIIAtom alone at v4.37.0

Command: lake build SlotIIAtom in lockstep-test (scratch B437
packages junctioned, PaperLib and TauCeti cloned by Lake at
the merged-manifest revs). Outcome: EXIT=0, elapsed 925.3
seconds under the contention disclosed above, most of it the
two package clones. Verbatim log lines: "info: PaperLib:
fetching revision '7f25530861ff70bbdf0eaaf1e2710275dd63c378'
from https://github.com/google-deepmind/formal-papers";
"info: TauCeti: fetching revision
'8da081f38942c3b2b4930ac863f772106d6ef9d8'"; "[6730/6731] Ran
SlotIIAtom:irArts"; "Build completed successfully (6731
jobs)"; "EXIT=0 ELAPSED_S=925.3459505".

SlotIIAtom compiles unchanged against mathlib rev b19a33db
(inputRev v4.37.0) and PaperLib v4.37.0 (Oracle module at
PaperLib/Computability/CountingComplexity/Oracle.lean,
module-system imports, present upstream). Error count in the
UTF-16-decoded log: 0. Warning count: 218 total, 192 of them
referencing SlotIIAtom.lean; categories include the
module-system import suggestions ("imports `Mathlib.Tactic`
from package `mathlib`, which is designed for use with the
module system; consider adding `module`"), linter variable
and unused-simp-argument warnings. All warnings are
non-blocking style/module-system notes of the same kinds the
file already carries; none is an API breakage.

## SCRATCH BUILD B: ThrCheck in the same project

Command: lake build ThrCheck in the same lockstep-test
project, ThrCheck.lean importing ThrSAT and
NQuasiPNotACC0Thr and checking both endpoints. Outcome:
EXIT=0, elapsed 1123.3 seconds (the NQuasiP closure modules
beyond ThrSAT's were built from source into the clone's
build tree). Verbatim log lines: "info: ThrCheck.lean:5:0:
Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr :
Not (forall L in Cslib.Complexity.NQuasiP
Cslib.Encoding.encBits, L in Cslib.Circuits.Boolean.ACC0Thr)"
(the log prints the membership form); the
exists_accThrSAT_decider signature printed in full (the
decideSAT existential, encoding-length guard, correctness
iff, and runtime bound as quoted in loop_frontierport_01);
"Build completed successfully (9705 jobs)"; "EXIT=0
ELAPSED_S=1123.3114438"; error count 0.

## BREAKAGE INVENTORY

Distinct error sites in SlotIIAtom at v4.37.0: 0. By symbol:
none. Categorized: renames 0, structural breaks 0, instance
or arity failures 0. The only migration items surfaced are
pin-graph edits, not code edits:

1. Package rename: at v4.37.0 the formal-papers package
   declares name "PaperLib", not "FormalPapers" (verified in
   the v4.37.0 lakefile.toml by URL and in the cloned tree).
   A bumped PvNP lakefile must change the require name as
   well as the rev. This is the one non-obvious bump edit.
2. Transitive graph change: FormalPapers v4.37.0 no longer
   requires cslib or cslib-frontier directly (its v4.36.0
   lakefile did). In the bumped graph the cslib rev arrives
   via the frontier require (563b555c here) and TauCeti;
   manifest regeneration, not hand editing, is the route.
3. Warnings only: module-system import suggestions and
   linter warnings (192 in SlotIIAtom.lean) ride along; they
   do not block EXIT=0 and need no migration.

Scope limit of this inventory, stated plainly: it covers
SlotIIAtom.lean (8875 lines, the repo's largest single
dependency root) and the PaperLib Oracle closure it imports.
The other lean/ files of the repo were not compiled at
v4.37.0 in this loop (task scope). A whole-repo bump still
needs a full rebuild pass over them; SlotIIAtom passing
unchanged bounds the risk but does not prove them.

## VERDICT

- SlotIIAtom compiles at v4.37: YES. EXIT=0, 6731 jobs,
  925.3s elapsed under disclosed contention (clones
  dominated), 0 error sites, 0 edits to SlotIIAtom.lean.
- ThrSAT importable in the same graph: YES. ThrCheck EXIT=0,
  9705 jobs, 1123.3s; both #checks resolved in the merged
  graph (mathlib b19a33db, cslib 563b555c, PaperLib
  7f255308, TauCeti 8da081f3, frontier path at 4e305867).
  This extends scratch B of loop_frontierport_01 (ThrSAT
  only) to both endpoints in one graph with SlotIIAtom.
- FormalPapers lane at v4.37: YES, under its new package
  name PaperLib (tag v4.37.0 exists upstream; the local
  checkout's missing tag was a detached-fetch artifact).

Estimated migration size for the bump (this leg): pin edits
only. Toolchain v4.36.0 to v4.37.0; mathlib rev to v4.37.0;
FormalPapers require renamed to PaperLib at rev v4.37.0;
frontier required at the clone rev or its release branch;
manifest regenerated. Measured graph size for the union
(SlotIIAtom plus both endpoints): 9705 jobs. Against that,
the backport alternative priced in loop_frontierport_01
ports 88 absent local modules for the ThrSAT closure alone
(670 local plus 292 external) and 194 absent for the
NQuasiP closure (1119 plus 384), plus unmeasured cslib API
drift. Recommendation: schedule the coordinated lockstep
bump; do not backport. The bump's remaining unknown is the
rest of lean/ at v4.37.0 (unmeasured here), plus the
module-system warnings, which are cosmetic.

Reversal evidence for this verdict: a v4.37.0 compile of any
other repo file that SlotIIAtom's passing does not cover
failing on a renamed Mathlib symbol would reprice the bump
from pin-edit to pin-edit-plus-file-fixes, file by file; it
would not revive the backport, whose 88/194-module cost is
independent of our file count.

Shadow file: lean/FrontierLockstepShadow.lean (import
SlotIIAtom only), compiled at current pins in this loop:
EXIT=0, 15.5s, elapsed-only contention disclosed above.
Axiom prints: bump_feasible_of_hyp and
bump_blocked_of_missing_slot depend on no axioms;
tmConstructivePoly_of_checkerOf and
tmConstructivePoly_of_bump_and_checker depend only on
[propext, Classical.choice, Quot.sound]. No P=NP or P!=NP
claim anywhere in this record or the shadow file.

## SYNTHESIS

Commits: lean/FrontierLockstepShadow.lean and this record land
in one commit in this loop. The scratch project under
AppData/Local/Temp/opencode/lockstep-test is not committed.
