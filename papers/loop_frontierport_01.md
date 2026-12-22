# Loop frontierport_01 (B3a): frontier ACC0-THR tier port assessment

DECIDES: whether PvNP-Lean at its current pins can depend on the
ACC0-THR decision tier of cslib-frontier-latest (clone commit
4e305867), and, independently of that verdict, binds the two
endpoint statements as named conditional hypotheses in
lean/FrontierPortShadow.lean with the exact BridgeData mapping.
HOURS: one dependency assessment (static pin comparison,
transitive import closure count, two scratch builds outside the
repo, time-boxed), one shadow file, one compile pass.
PRIOR CASE: loop_frontiertier_01 (Tier A clone signatures quoted,
FrontierTierShadow.lean AccThrDeciderHyp port shape),
loop_bridgetransfer_01 to _05 (BridgeData fields B0 to B4,
CheckerOf replay), SlotIIAtom section 25 (TMConstructivePoly).
ANALOGUE: the FormalPapers lockstep pin (Run 1394 wholesale copy
on the v4.36.0 lane) is the local precedent for a coordinated
pin bump; it corroborates the cost form, it is not evidence for
any endpoint statement.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim of ours. Upstream theorems are cited conditional only,
through the named hypothesis shapes in the shadow file.

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain
item B3a (frontier tier port). This record assesses import
feasibility and binds statements; it decides no verdict item.

QUESTION (effect terms): a sister room verified that the clone
contains a formalized ACC0-THR decision decider and a
NQuasiP-versus-ACC0Thr separation. If PvNP-Lean could import
those modules directly, the B3 checker field and the B1
grounding fragment could cite proved upstream theorems instead
of named hypotheses. If the import is infeasible at current
pins, citing them as proved would be a provenance error, and
the honest binding is the replay skeleton.

DOMAIN CENSUS (actors: two pin sets, one transitive closure,
two scratch builds, three named hypotheses; currencies: opened
text and measured build outcomes only):
- PvNP-Lean pins: lean/lakefile.toml plus lean/lean-toolchain.
- Clone pins: cslib-frontier-latest/lakefile.toml plus its
  lean-toolchain, at commit 4e305867.
- Transitive import closure of the ThrSAT and
  NQuasiPNotACC0Thr modules, counted statically.
- Scratch A (v4.36.0, this repo's pins) and scratch B (v4.37.0,
  upstream pins), both under
  AppData/Local/Temp/opencode/frontierport_b3a_scratch, outside
  the repo, path-depending on the clone.
- BridgeData fields B0 to B4 as replayed in
  BridgeTransferShadow.lean.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the direct-import hope as a
description; the scratch builds are the worse instrument already
returning something (a measured resolution failure), improved
here into a priced proposal. Fig 8 :40-42 separates the failures:
the v4.36 import failure is a budget/pin fact (remedy: a
scheduled lockstep bump, more search of the pin space), not an
underivability fact about the mathematics; the B3 coding lemma
is underivable-from-slot (go outside: it must be proved against
the clone machine model, not found inside SlotIIAtom).
Fig 5 :65-66 licenses binding each endpoint as an ordinary
named term (AccThrDeciderHyp, NQuasiPSeparationHyp,
AccThrDeciderToCheckerCoding) so a transfer room can refuse or
discharge each field by name.

## WORLD (clone files opened in-room, quoted)

Clone: C:\Users\Admin\Desktop\decode\cslib-frontier-latest,
HEAD 4e3058677529fddd9cbef66184387b976c00e4b0, clean tree.
Toolchain file verbatim: "leanprover/lean4:v4.37.0". Lakefile
require verbatim: name "cslib", git
"https://github.com/leanprover/cslib", rev
"563b555c8d96cd552e9943adf7bf560801c12603", with the lakefile
comment: "Mathlib comes transitively through cslib's own pin;
never pin it separately. Bump this SHA together with
lean-toolchain (which must equal cslib's at the SHA)." Clone
manifest: mathlib rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a,
inputRev "v4.37.0".

This repo: HEAD 0d98016a (after 4be3d7c5). Toolchain file
verbatim: "leanprover/lean4:v4.36.0". Lakefile pins verbatim:
mathlib scope "leanprover-community" rev "v4.36.0"; FormalPapers
rev "v4.36.0", with the lockstep comment naming the
toolchain-matched Mathlib tag. No cslib-frontier require is
declared in the lakefile. The committed lake-manifest.json does
list cslib rev 22b39634cb3dc80d829683ad1f65c5680b722309
(inputRev "v4.36.0", inherited) and a cslib-frontier entry rev
3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c (inputRev
"release-v4.36.0", inherited), residue of the Run 1394 wholesale
copy (commit b4fb3498). That v4.36.0 frontier checkout
(lean/.lake/packages/cslib-frontier, toolchain
"leanprover/lean4:v4.36.0") contains no ThrSAT.lean and no
NQuasiPNotACC0Thr.lean file (searched in-room).

Endpoint 1, ThrSAT.lean lines 761-771 (namespace
Cslib.Circuits.Boolean.SymAnd, line 91), quoted in ASCII in the
shadow file header. Load-bearing quoted fragments: "theorem
exists_accThrSAT_decider (m d : Nat)", "0 < eps /\ eps < delta
/\ delta < 1 /\ 0 < c0", "ComputableInOWithOutput decideSAT
(encAccThrCircuit 1) encBool T S", guard
"((encAccThrCircuit 1 c).length : Real) <= (2 : Real) ^
((c.1 : Real) ^ eps)", correctness "decideSAT c = true <->
Exists x : BitString c.1, c.2.eval m x 0 = true", runtime
"(T c : Real) <= M * (2 : Real) ^ ((c.1 : Real) - c0 * (c.1 :
Real) ^ delta) + M". Scope note at lines 26-36: decision (SAT)
form only; the counting (#SAT) form "remains open". Direct
imports (lines 8-19): CslibFrontier.Init,
...ACC0.Threshold, ...MultiTape.Complexity.BigO,
Mathlib.Analysis.SpecialFunctions.Pow.Real, plus private
imports including ThrSAT.Expand and DepthPolyTime.

Endpoint 2, NQuasiPNotACC0Thr.lean line 203 (same namespace,
line 109): "theorem not_forall_NQuasiP_mem_ACC0Thr : Not
(forall L : Language Bool, (L : Set (List Bool)) in NQuasiP
encBits -> L in ACC0Thr)", the kappa = 1 case of line 177
"not_forall_NQuasiP_quasiPoly_ACC0Thr". ACC0Thr itself,
ThresholdClass.lean line 190: "def ACC0Thr : Set (Language
Bool) := union over m <= 2 of AC0ModThr m" (the file writes
the iUnion form), with AC0ModThr defined over
RealAccThrCircuit. The ThrEval barrel file exists at
SymAnd/ACC0/ThrEval.lean in the clone.

Bridge fields (BridgeTransferShadow.lean, read-only sister):
B1 primary "tm_grounded" (lines 212-214): costO O A equals
tmCost of the decode-transported oracle at beta (encode A).
B3 "checker" (lines 226-230) and its replay "CheckerOf"
(lines 940-945): exists chk p, for all c exists out q,
OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk
(Nat.pair c.1 c.2) = some (out, q) and (out = 0 <-> Qb c =
true). SlotIIAtom TMConstructivePoly (line 3055) is the same
existential over a SlotData.

## DEPENDENCY ASSESSMENT (item 1)

Static closure (scripted walk of public and private imports
from the two endpoint modules, in-room): ThrSAT closure is 670
local CslibFrontier modules plus 292 external modules (962
total); NQuasiPNotACC0Thr closure is 1119 local plus 384
external (1503 total). Of the ThrSAT closure, 88 local modules
are absent from the v4.36.0 frontier checkout already in
.lake/packages (including Threshold, ThrEval and its seven
submodules, ThrSAT.Expand, IntThreshold); of the
NQuasiPNotACC0Thr closure, 194 are absent (including
ThresholdClass, NQuasiP, ThrWitnessVerifier). So no v4.36
frontier release containing these endpoints exists in the
local tree, and a backport is an 88-module port for the decider
alone, before any API drift between cslib at rev 563b555c
(upstream) and cslib at rev 22b39634 (here).

Scratch A (this repo's pins, path dependency on the clone):
lakefile mirrored from lean/lakefile.toml (mathlib v4.36.0
declared first) plus a path require on
cslib-frontier-latest; toolchain v4.36.0; one library importing
ThrSAT and checking exists_accThrSAT_decider under its clone
namespace Cslib.Circuits.Boolean.SymAnd. Outcome: EXIT=1 after
339 seconds, during dependency materialization. Lake resolved
the transitive pins of the v4.37.0 line (plausible a8bf4891,
batteries 18769424, Cli 34f029c3, and siblings at their
v4.37.0-line revs) against the declared mathlib v4.36.0, warned
"your project pins different versions of some dependencies than
Mathlib. This will cause lake exe cache get to compute wrong
hashes", suggested putting require mathlib last, and then
failed verbatim: "error: mathlib: failed to fetch cache". The
build never reached compilation of any frontier module. This
is the exact blocker for the as-is path dependency: one
toolchain and one Mathlib per project, and the clone's
transitive pin set is the v4.37.0 set, not this repo's v4.36.0
lockstep set (mathlib v4.36.0 plus FormalPapers v4.36.0; the
local FormalPapers checkout carries no v4.37 tag).

Scratch B (upstream pins): toolchain v4.37.0, no direct
mathlib require (inherited v4.37.0 set through cslib), path
require on the same clone, one library importing ThrSAT and
checking the endpoint. Outcome: success. Verbatim tail:
"[8513/8517] Built
CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT",
"[8515/8517] Built ScratchB437", "#check resolved
Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider" with
the full signature printed (Turing.MultiTapeTM.ComputableInOWithOutput
decideSAT (Cslib.Circuits.Boolean.encAccThrCircuit 1)
Cslib.Encoding.encBool T S, the same guards, correctness iff,
and runtime bound as quoted above), "Build completed
successfully (8517 jobs)", EXIT=0, elapsed 3679.6 seconds
cold (package clones, cache fetches, and the frontier build
included; the scratch library file itself took 369s of the
job trace). Scope of this probe, stated plainly: it imports
ThrSAT only (not NQuasiPNotACC0Thr, whose closure is the
larger 1503-module one), and it does not compile SlotIIAtom or
FormalPapers at v4.37.0. So the upstream-aligned dependency is
feasible as a pin set, and unproven as a whole-repo build.

Verdict per item:
- Direct path dependency at current pins: INFEASIBLE (scratch
  A failure above; toolchain mismatch is structural, not a
  missing package).
- Backport onto release-v4.36.0 frontier: NOT ATTEMPTED,
  priced at 88 absent local modules (ThrSAT closure) plus
  unmeasured cslib API drift; rejected as the first move
  because the closure count is for the decider alone and the
  separation endpoint needs 194.
- Upstream-aligned dependency (whole-repo v4.37.0 lockstep):
  FEASIBLE as a pin set (scratch B EXIT=0, 8517 jobs), at the
  cost of the coordinated bump below plus a SlotIIAtom and
  FormalPapers compatibility pass that this loop did not run.

Integration proposal (no lakefile or toolchain edit in this
loop, per room spec): schedule one coordinated bump, not a
path dependency. Concretely: toolchain to v4.37.0, mathlib to
v4.37.0, FormalPapers and its transitive TauCeti/cslib pins to
their v4.37.0 lines, frontier required at rev 4e305867 (or the
matching release branch once cut), then a full rebuild and a
SlotIIAtom compatibility pass. Measured cost shape: scratch B
needed 8,517 jobs and 3,679.6 seconds cold for the ThrSAT
closure alone at v4.37.0 (local precedent: the Run 1394 landing
built 6,714 jobs at cache speed on the v4.36 lane); expect the
same order again for the whole repo, plus whatever
FormalPapers/TauCeti migration friction the v4.37 tags carry
(unmeasured here; the local FormalPapers checkout carries no
v4.37 tag, so that leg may need an upstream release first).
Until that bump is scheduled, the shadow replay below is the
only honest binding of the endpoints.

## REPLAY SKELETON (item 2)

File: lean/FrontierPortShadow.lean (new, this commit; standalone
against SlotIIAtom, sister files read-only). Kernel EXIT=0;
axiom prints for the five conditional theorems show only the
standard trio (propext, Classical.choice, Quot.sound), no
sorryAx. Contents, all definitions and conditional theorems, no
proof claim for any upstream theorem:

- AccThrDeciderHyp (structure): the exists_accThrSAT_decider
  form of section WORLD, over abstract Circ/evalSat/topDepth/
  encLen and an abstract clone-model computability predicate
  CompInO standing for ComputableInOWithOutput with encBool.
  Quantifier order, constants (0 < eps < delta < 1, 0 < c0),
  encoding-length guard, correctness iff, and runtime bound
  M * 2^(n - c0 * n^delta) + M match the clone; the modulus m
  is folded into evalSat (clone side c.2.eval m x 0), noted in
  the file. Decision-only: no counting field.
  accThrDecider_conditional extracts the existential at given
  m d from the field only.
- ACC0ThrOf (def): the ThresholdClass.lean:190 union shape
  (exists m <= 2) over an abstract per-modulus predicate.
- NQuasiPSeparationHyp (structure): the
  not_forall_NQuasiP_mem_ACC0Thr form over abstract predicates.
  nQuasiPSeparation_conditional derives the existential
  separating language from the field by classical
  contraposition.
- CheckerOf (def) and tmConstructivePoly_of_checkerOf:
  verbatim replays of BridgeTransferShadow lines 940-959.

Difference from the sister FrontierTierShadow.AccThrDeciderHyp:
that port is over a single abstract Circ with the size guard
folded into evalSat; this port keeps the per-m-d quantifiers,
the Sigma n, Circ n domain, the explicit encoding-length
guard, and the clone-model computability field, because the
remaining-work statement (next section) is about coding that
specific machine model.

## BRIDGE MAPPING (item 3)

Table (kernel form: accThrDischarge in the shadow file, with
one rfl theorem per row):

| Field | Clone endpoint supply | Grade | Exact remaining lemma |
| B0 coding | encAccThrCircuit 1 and its length exist upstream | partialShapeOnly | a decode retraction encode (decode p) = p in OCode x Nat coding; no endpoint states it |
| B1 grounding | eval (c.2.eval m x 0), topDepth, size, encoding length | partialShapeOnly | the tm_grounded equality itself: costO O A = tmCost of the transported oracle at beta (encode A); eval agreement is not this equality |
| B2 costA_bool | nothing (no algebraic evaluator upstream in either endpoint) | notDischarged | an integer evaluator over the ported Alg agreeing with the boolean cost |
| B3 checker | decider on native multi-tape machines, runtime in input length n | moduloNamedCodingLemma | AccThrDeciderToCheckerCoding: simulation of the clone machine by an OCode (or TM2 via TM2SimByOCode) checker on Nat.pair inputs, a polynomial fuel bound in c.1 + c.2, and Qb-versus-satisfiability agreement on decoded circuits |
| B4 status | nothing (no RichPad or code-only clock stated) | notDischarged | B1 first, then a RichPad or separated status for the resulting beta |

Precision notes. (i) The clone runtime bound is in n under an
encoding-length guard of 2^(n^eps); CheckerOf wants polynomial
fuel in c.1 + c.2 for a cost-pair input. The conversion is
inside the coding lemma, not a consequence of the endpoint.
(ii) The NQuasiP separation discharges no BridgeData field; it
is carried for citation completeness. (iii) checker_of_accThr_of_coding
and tmConstructivePoly_of_accThr_of_coding are conditional
compositions of the two named hypotheses only.

## SYNTHESIS

DECIDES (restated): import infeasible at current v4.36.0 pins
(scratch A measured failure, 339s, cache-fetch error from mixed
v4.37.0 transitive pins) and feasible as a pin set under a
coordinated v4.37.0 lockstep bump (scratch B EXIT=0, 8,517
jobs, 3,679.6s cold, ThrSAT only, SlotIIAtom/FormalPapers at
v4.37.0 untested); endpoints bound as named hypotheses
in FrontierPortShadow.lean, kernel EXIT=0; B3 is the only field
the decider endpoint touches, and only modulo the named coding
lemma AccThrDeciderToCheckerCoding.
HOURS: as header. PRIOR CASE: as header. ANALOGUE: FormalPapers
lockstep precedent for the bump cost shape only. LIMIT: as
header; no P=NP or P!=NP claim, no lower bound claim.

Commits: lean/FrontierPortShadow.lean and this record land in
one commit in this loop (hash reported in the room report; the
clone directory is read-only reference and is not committed).
Scratch projects live outside the repo under
AppData/Local/Temp/opencode/frontierport_b3a_scratch and are
not committed.
