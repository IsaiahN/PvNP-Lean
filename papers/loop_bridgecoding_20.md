# Loop bridgecoding_20: BridgeTransferShadow:3260 fix (born-broken at 3653e3da, one-token replay-twin repair) + B1.lean waived verdict

DECIDES: root cause of the genuine repo red at
BridgeTransferShadow.lean:3260 (unsolved goals in
b1_lazy_tmCost_at_leakZeroAt), which commit introduced it
versus the bridgetransfer_05 EXIT=0 claim, a minimal
repair preserving every relied-upon statement, and the
B1.lean:12 rfl-vs-conjunction triage verdict.
HOURS: one diagnosis pass + one repair/verify pass.
PRIOR CASE: loop_frontierlockstep_04 section 4 (fresh
wrapper builds at HEAD, both pins EXIT=1, goal state quoted
at lines 219-244 there; B1 triage at lines 246-261),
bridgetransfer_05 (3653e3da, introducing commit, EXIT=0
claimed there), loop_bridgecoding_19.
ANALOGUE: rw-close rfl transparency (reducible vs default)
in match goals; replay-twin divergence (BridgeEquivShadow
CircReplay copy already carrying the working form).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
STATUS REVISION (main audit, recorded this loop): this fix
is no longer a bump gate (verdict-critical files import
only SlotIIAtom + Mathlib Pow.Real; zero files import
BridgeTransferShadow; per-file builds independent).
Disposition for the bump: waived-preexisting. The repair
below lands anyway as parallel clean-up for a clean full
P2 post-verdict tree. B1.lean: WAIVED-POSTVERDICT
(tracked, off the critical set), record only.
QUEUE (acknowledged): loop_21 next = progAll injectivity
(CodingInjectiveHyp from transfer_decomp_03;
progAll_onImage_of_injective conditional on injectivity
of c |-> progAll acode c; prove or kernel-refute with
equivalence classes / injective-on fragment). Not started
this loop; loop_20 lands first. Slot yields to lockstep.

QUESTION (effect terms): BridgeTransferShadow:3260 fails at
HEAD with a match goal left by `rw [tmCost, hF]`. Was it
broken by a later append, or born broken at its introducing
commit 3653e3da (which claims EXIT=0)? What is the minimal
repair, and what is B1.lean:12's disposition?

DOMAIN CENSUS (actors: b1_lazy_tmCost_at_leakZeroAt proof
term; tmCost match definition (SlotIIAtom); CircApp.queriesOf
(def := (evalC).2.1); BridgeEquivShadow CircReplay twin at
line 3392; B1.lean probe (ReceiptRung12w, allW12);
currencies: build EXITs, git history):

- Goal state (quoted in loop_frontierlockstep_04 from two
  fresh HEAD builds): after obtain hF,
  `|- (match some (bit, count) with | some (_y,q) => (F,q)
     | none => (F,0)) = (F, queriesOf ...)`.
- Dependents: zero files import BridgeTransferShadow
  (grep `import BridgeTransferShadow` over lean/: no
  matches); BridgeEquivShadow carries its own CircReplay
  replay twin of the theorem (line 3385) and does not
  import this file.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42 distinguishes the two failures
here: the 3260 goal is unreachable-at-this-tactic (rw's
reducible-transparency rfl cannot unfold the semireducible
queriesOf or reduce the tmCost match), remedy is more
search within the closure (the twin proof already in the
tree), not a new atom. Fig 6 :32: the repair is improved
from the already-returning replay twin in BridgeEquivShadow,
not built from a description. Fig 5 :65-66: the sought
shape (tmCost grounding identity) was already an ordinary
term; the test refuses exactly one token of it.

## DIAGNOSIS (evidence)

- Theorem: `b1_lazy_tmCost_at_leakZeroAt`
  (BridgeTransferShadow.lean:3253-3260), statement:
  leakZeroAt point -> exists F, tmCost O F (progL acode c) 0
  = (F, queriesOf O (assign acode) c). Proof:
  obtain hF from CircApp.progL_exact_iff_leakZeroAt, then
  `exact ⟨F, by rw [tmCost, hF]⟩`.
- First/only error (HEAD, quoted goal in
  loop_frontierlockstep_04:219-244, two independent fresh
  wrapper builds, EXIT=1 at both v4.36 and v4.37 pins):
  BridgeTransferShadow.lean:3260:12 unsolved goals with
  the match goal above. Mechanism: rw [tmCost, hF] rewrites
  the tmCost match scrutinee to some(bit,count) but rw's
  closing rfl check (reducible transparency) neither reduces
  the match nor unfolds CircApp.queriesOf (a regular def,
  (evalC).2.1 at line 504), so the goal survives.
- Root-cause commit: 3653e3da (bridgetransfer_05, the
  introducing commit). Evidence:
  (a) `git log -S b1_lazy_tmCost_at_leakZeroAt` gives
  3653e3da as the sole introducing commit;
  (b) `git show 3653e3da:lean/BridgeTransferShadow.lean`
  has the identical proof text `exact ⟨F, by rw [tmCost, hF]⟩`,
  identical `def queriesOf ... := (evalC O a c).2.1`, and
  the imported tmCost definition (SlotIIAtom at 3653e3da)
  is textually identical to HEAD;
  (c) `git log 3653e3da..HEAD -- lean/BridgeTransferShadow.lean`
  is empty: no later append touched the file, so no later
  commit broke it. The bridgetransfer_05 EXIT=0 claim is
  therefore false for this hunk as committed (born broken;
  plausibly the claimed build did not cover this exact
  file state). No salvage/truncation question arises: the
  theorem itself is the intended, relied-upon statement;
  only its closing tactic token is missing.
- Corroborating twin: BridgeEquivShadow.lean:3392 (own
  CircReplay copy of the same theorem) reads
  `exact ⟨F, by rw [tmCost, hF]; rfl⟩` - the replay twin
  already carries the closing rfl.

## FIX (minimal, one token)

BridgeTransferShadow.lean:3260:
`-  exact ⟨F, by rw [tmCost, hF]⟩`
`+  exact ⟨F, by rw [tmCost, hF]; rfl⟩`
No statement changes. The added `rfl` tactic (default
transparency) closes the match goal: iota-reduces the
tmCost match on some(bit,count) and delta-unfolds
queriesOf to (evalC).2.1. This is exactly the BridgeEquiv
twin form. No dependent files import BridgeTransferShadow,
so no dependent repairs are needed; the twin in
BridgeEquivShadow is independent (own namespace copy).

## VERIFICATION

- Full file through the build slot wrapper (owner
  bridgecoding-fix): direct v4.36.0 toolchain lean on the
  fixed file with assembled LEAN_PATH over the existing
  v4.36 oleans: EXIT=0 (`bc_fix20d_loop20.txt` in session
  temp; wrapper BUILD-END EXIT=0). Repaired theorem axioms:
  [propext, Classical.choice, Quot.sound] (printed by the
  file's own #print axioms line at 3383-equivalent).
- `lake env lean BridgeTransferShadow.lean` via wrapper was
  attempted first and is currently blocked before
  elaboration by concurrent lockstep tree state:
  `error: dependency 'PaperLib' not in manifest` (working
  tree lean/lakefile.toml modified by the lockstep room's
  in-flight bump work; not touched here, no lake update
  run). The direct-toolchain build above is the same file,
  same v4.36 oleans the lake build would use, run through
  the same slot wrapper. Re-verify under `lake env lean`
  once the manifest settles (recorded as follow-up; the
  fix is one token copied from the green twin form).
- Diagnostic build at 3653e3da (extracted byte-exact copy,
  git show): attempted via wrapper three times; blocked
  successively by the manifest state above and by
  concurrent olean mutation from lockstep rehearsal builds
  in the shared tree (`incompatible header` on Mathlib
  oleans mid-flight). Textual evidence (a)-(c) above is
  conclusive without it; no repo checkout was disturbed
  (copy extracted to a scratch file, deleted after).
- B1.lean (below): not built this loop (waived; see verdict).

## B1.lean VERDICT (record only, no fix)

- Path: lean/B1.lean, TRACKED (`git ls-files lean/B1.lean`
  hits). Contents (12 lines): run-299 bisection probe,
  `theorem b1_probe : ReceiptRung12w := rfl` at line 12,
  imports LeanReceipts.Statement.
- Cause (verified by reading LeanReceipts/Statement.lean
  :478-499): ReceiptRung12w is an 18-way conjunction of
  `allW12 11 (2048*i) = true` (i=0..17), not the single
  equality `allW12 10 0 = true` the probe comment assumes,
  so the term-mode `rfl` cannot elaborate (errors quoted in
  loop_frontierlockstep_04:246-261, identical at HEAD both
  pins). The intended semantics is a kernel/elaborator
  timing probe of the rfl on this scan.
- Disposition: WAIVED-POSTVERDICT (main audit, recorded
  here). Not fixed this loop: any proof of the conjunction
  must kernel-evaluate the allW12 11 chunks (18 x 2048
  wCheck12 scans), which is precisely the expensive
  evaluation the probe was written to measure - it is not
  a trivially free repair, and replacing the rfl term
  would destroy the probe's measurand. Owner for any
  future action: B1 probe lineage (run 299) / main session
  (repair by paying the kernel eval via an 18-fold
  refine+rfl, or retire the probe file).

## VERDICT

- Root cause: born broken at 3653e3da (bridgetransfer_05);
  identical proof/definitions then and now, zero later
  touches; EXIT=0 claim there does not hold for this hunk.
- Fix: one token (`; rfl` at BridgeTransferShadow:3260),
  mirroring the BridgeEquivShadow replay twin; no statement
  changes; full file EXIT=0 via wrapper (direct v4.36
  toolchain lean; lake-env route currently blocked by
  lockstep lakefile/manifest WIP, disclosed above).
- Bump disposition: waived-preexisting for the bump
  (main audit: zero importers; verdict-critical files do
  not import this file); fix lands anyway as parallel
  clean-up. B1.lean: WAIVED-POSTVERDICT, documented above.
- Queue acknowledged: loop_21 = progAll injectivity
  (prove or kernel-refute c |-> progAll acode c; if refuted,
  counterexample pair + equivalence classes / injective-on
  fragment iff). Starts only after this loop lands; slot
  yields to lockstep rehearsal/bump.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: serialized builds through the global build slot
wrapper only (owner bridgecoding-fix), per build
discipline update. Server-restart/lake-manifest
interruptions of attempts are disclosed in Verification
above; no raw lake/lean build was run outside the wrapper.
