# Q71CERT - THE COMPILE-FIX CAMPAIGN: THE EMITTER'S FIN-MATCH BUG FIXED AT
# ITS ROOT, AND THE FIRST FIVE SCALED INSTANCES (N20..N24) COMPILED WITHOUT
# `sorry` - THE CERTIFICATION CASCADE'S SCALED CELLS ARE NOW KERNEL-CERTIFIED.

## THE FIVE-LINE HEADER

```
DECIDES:     THE MATCH BUG IS DIAGNOSED EXACTLY, THE EMITTER IS FIXED AT
             THE ROOT, AND ALL FIVE STAGED SCALED INSTANCES (N20..N24)
             BUILD, CHECK, AND AUDIT GREEN - the transversal form's first
             scaled kernel-certified cells (Run 952's flip made the ROUTE
             live; this pass made the SCALED INSTANCES compile).
             (1) THE DIAGNOSIS (the exact elaboration failure): the toy
             match form `| <j, _> => ...` on `Fin k` fails at k >= 16 with
             `Missing cases: (Fin.mk (Nat.succ^k _) _)`.  A minimal repro
             (one scratch file, six match forms, built serially:
             q71_certfix_repro1.log) pinned the boundary EXACTLY at
             15/16: Fin 12/13/14/15 exhaustive literal matches COMPILE;
             Fin 16 and Fin 17 FAIL, and a Fin-typed match whose last arm
             is `| <j + 16, _> => ...` fails identically.  THE MECHANISM
             (read out of the toolchain's own source, v4.36.0): Lean's
             match compiler splits the Fin.mk constructor, splits the val
             field over the literal patterns 0..k-1, and must close the
             residual else-case (`val != 0..k-1` in context,
             `isLt : val < k`).  Its leaf discharger is
             Lean.Meta.Tactic.Contradiction.contradictionCore called with
             DEFAULT config from Lean.Meta.Match.Match.lean:457 - and the
             ONLY mechanism that can close this shape is
             elimEmptyInductive (Contradiction.lean:220), which inverts
             `val < k` down to `<= 0` by indexed-family `cases` burning
             ONE unit of searchFuel PER UNIT OF WIDTH, with
             searchFuel : Nat := 16 HARDCODED in Contradiction.Config
             (Contradiction.lean:24) and NOT exposed as a set_option.
             The decide path of contradictionCore is no help: it skips
             every hypothesis containing the free variable `val`
             (`!localDecl.type.hasFVar`, Contradiction.lean:200).  So
             widths <= 15 close inside the fuel and widths >= 16 exhaust
             it - the toys (the landed instances top out at k = 10:
             Q54PipelineN8/N12; a repo census found NO landed module with
             Fin patterns >= 14) never touched the limit, and N20's
             k = 17 was the FIRST instance to hit it.  NOT a display
             artifact, NOT the width n, NOT the proof wildcards: a
             hardcoded fuel-vs-width race in the match compiler's
             exhaustivity discharge.
             (2) THE FIX AT THE ROOT (the emitter, not the instances):
             scripts/q71_emit.py's emit() now emits the val-dispatch form
             `match hv : i.val with | 0 => ... | m + k => absurd (show
             i.val >= k by omega) (by have := i.isLt; omega)` - fully
             exhaustive at EVERY k (the m + k arm covers the Nat tail),
             with the arm PROVEN unreachable by omega against hv and
             i.isLt: no catch-all junk value, no sorry, no new axioms.
             The diagnosis is banked as a comment in EVERY emitted
             instance module.  A SECOND latent emitter bug was found and
             fixed in the same pass: the generated Check modules' module
             docstring was missing its `/-!` opener (Run 912/917's check
             modules had never been built, so the parse error had never
             surfaced).
             (3) THE CASCADE, SERIOUS AND SERIAL (one lean build at a
             time; the crash guard honored; every build + every audit
             logged in Temp\opencode\q71_certfix_*.log):
               N20  build 17.9 s (instance 31 s)  audit GREEN
               N21  build 50.6 s (instance 35 s)  audit GREEN
               N22  build 50.6 s (instance 35 s)  audit GREEN
               N23  build 56.0 s (instance 40 s)  audit GREEN
               N24  build 58.2 s (instance 42 s)  audit GREEN
             each build via `lake build LeanReceipts.Q71ScaledNNNCheck`
             (the instance + check modules both compiled TO OLEANS - the
             verification is the olean, per the discipline), each audit
             via `lake env lean Q71ScaledAxNNN.lean` (#print axioms on
             check_all, inst_no_member, inst_family).  THE AUDIT, ALL
             FIFTEEN #print axioms: `depends on axioms: [propext,
             Classical.choice, Quot.sound]` - the exact standard trio, NO
             sorryAx anywhere; the final modules are sorry-free
             (byte-checked; the only "sorry" string in any of them is the
             comment that says "no sorry").
             THE CASCADE IS COMPLETE for the staged plan: N20 (k = 17,
             budget 16), N21 (k = 19, budget 18), N22 (k = 18, budget
             17), N23 (k = 20, budget 19), N24 (k = 20, budget 19) - the
             scaled cells now span widths n = 20..24, the widest
             kernel-certified packing cells in the record.
HOURS:       this pass: the toolchain-source read (~30 min) + the repro
             (~15 min) + the emitter fix and regen (82 + 63 fresh
             instrument checks re-passed; ftab re-derivation ~3 min) +
             the five serial builds and audits (~4 min of lean wall
             time).  Every numeric datum in the regenerated instances was
             re-checked fresh through the banked instrument
             (scripts/wf_v3_attempt.py's ftab_for, verbatim) BEFORE
             emission, as in every prior pass.
PRIOR CASE:  Run 952 (THE FLIP COMPLETE - the theorem route's olean LANDED,
             the axiom audit GREEN 15/15, the transversal form's first
             kernel-certified instances; THE CASCADE UNBLOCKED); Run 917
             (the ladder: the staged N23/N24 emission through the
             then-unfixed emitter); Run 912 (the staged N20-N22 emission,
             the same latent match bug staged but unbuilt); Run 890/Q54
             (the pipeline whose toy instances - k <= 10 - compiled UNDER
             the fuel limit and thereby masked it); Run 909 (the
             kernel-cost law - untouched this pass: the packing lane's
             decide counts stay O(1)-row, 952..1428 decides at the five
             widths, no -M bite).
ANALOGUE:    the bug class is the same one the record has met twice
             before in other guises: a HARD LIMIT inside the machinery
             that only bites at a scale the toy never reached (Run 909's
             tau lane bit at (17, 8) while the toys ran at k <= 10; the
             census edge priced at 22-24 while the toys closed at 19) -
             and the same remedy: diagnose the mechanism EXACTLY, fix the
             EMITTER (the generator), not the instances, and let the
             regenerated artifacts inherit the fix.  The fixed form is
             also the Q54 cost-law shape's cousin: a definitional
             dispatch with the unreachable tail PROVEN rather than
             enumerated.
LIMIT:       the certification remains TOY-TIER (s = 8 is a CONSTANT; NO
             P=NP OR P!=NP CLAIM - the filters remain filters).  The
             fix's reach is definitional, not asymptotic: the val-dispatch
             form compiles at every k, so the match bug can never bite
             again at any future width - but the other kernel costs
             (Run 909's tau-lane cap at (17, 8); the census edge) are
             UNCHANGED by this pass.  Pose 1's s = 9/10 cells are NOT
             staged (the plan file's rows are exactly N20..N24; the s = 9
             rung would demand k >= 19 carriers NAMED by a new census
             pass before any emitter row exists), and the main session
             stamps the transfer record.
```

---

## THE DIAGNOSIS, IN DETAIL

### The failure, verbatim

```
LeanReceipts/Q71ScaledN20.lean:37:2: error: Missing cases:
(Fin.mk (Nat.succ (Nat.succ ... (Nat.succ _)))) _)
LeanReceipts/Q71ScaledN20.lean:58:2: error: Missing cases: (same)
```

Both sites are the 17-pattern `match i with | <0, _> => ... | <16, _> => ...`
blocks (the masks and the gammas defs).  Lean's exhaustivity checker
reported ONE missing residual case at depth exactly k = 17: the else-case of
the Nat value split inside `Fin.mk`.

### The minimal repro (q71_certfix_repro1.log, one build, six forms)

| form | width | result |
|---|---|---|
| Fin-typed literal match (the toy form) | 12, 13, 14, 15 | compile |
| Fin-typed literal match (the toy form) | 16, 17 | **FAIL**: `Missing cases: Fin.mk (Nat.succ^w _) _` |
| Fin-typed match, last arm `| <j+16, _> =>` | 17 | **FAIL** (same shape) |
| val-dispatch `match i.val with` + `_ =>` catch-all | 17 | compile |
| val-dispatch `match hv : i.val with` + `m + k` omega arm | 17 | compile (THE FIX, used for the regen) |

The boundary is 15/16 - exactly the hardcoded fuel.

### The mechanism in the toolchain source (v4.36.0, read, not guessed)

1. `Lean.Meta.Match.Match.lean` `expandFinValuePattern` + the constructor
   split reduce a `Fin k` match to a `Nat` split on the val field with the
   `isLt` proof carried as an inaccessible pattern.
2. After the literal patterns 0..k-1 consume every alternative, the residual
   else-branch (context: `val < k` plus k disequalities) reaches
   `processLeaf` -> no alternatives -> `exfalso` ->
   `contradictionCore {}` (Match.lean:453-491).
3. `contradictionCore`'s decide test skips hypotheses mentioning `val`
   (Contradiction.lean:200).  The disequalities mention val; the isLt
   hypothesis mentions val.  The only applicable test is
   `elimEmptyInductive` (Contradiction.lean:220): treat `val < k` as an
   indexed family, `cases` it, recurse on the shrunk hypothesis -
   `searchFuel : Nat := 16` steps (Contradiction.lean:24).
4. Inverting `val < k` to False costs k steps (k-1 shrink steps + the
   pruned empty base).  k <= 15: closes inside the fuel.  k >= 16: fuel
   exhausted -> the else-case is reported as a MISSING CASE.
5. `contradictionCore {}` is called with default config at
   Match.lean:457 and SolveOverlap.lean:104 - the fuel is NOT a set_option;
   no user-side configuration can raise it.  The fix had to change the
   emitted match form.

## THE FIX AT THE ROOT (scripts/q71_emit.py, the emitter)

The emitted masks/gammas defs are now (parameterized by k and the per-index
data, emitted mechanically for every width):

```lean
def masks : Fin 17 → Finset (Fin 20) := fun i =>
  match hv : i.val with
  | 0 => {3}
  ...
  | 16 => {0, 1}
  | m + 17 => absurd (show i.val ≥ 17 by omega) (by have := i.isLt; omega)
```

- exhaustive at every k (the `m + k` arm is the Nat tail);
- the arm is unreachable for `i : Fin 17` and the unreachability is PROVEN
  by omega from `hv : i.val = m + 17` and `i.isLt : i.val < 17` - a small
  proof, allowed by the campaign's option (b), and the campaign's preference
  order was honored: option (a) (copy the toy form) is IMPOSSIBLE at k >= 16
  (the diagnosis), so the pass implemented (b) with the omega discharge
  rather than the dead catch-all;
- no `sorry`, no new axioms (the audit confirms: the standard trio only);
- the diagnosis is banked as a comment inside every emitted module, so the
  record explains its own files.

A second latent emitter bug fixed in the same pass: the generated Check
modules' docstring lacked its `/-!` opener (parse errors at the Check build
- the Check modules had never been built before this pass, because the
instance builds had always failed first).

## THE RECEIPTS (serial; one lean build at a time; logs in Temp\opencode)

| width | instance | k | budget | build log | build s | audit log | audit |
|---|---|---|---|---|---|---|---|
| 20 | 11010011101011100010 | 17 | 16 | q71_certfix_N20.log | 17.9 | q71_certfix_N20ax.log | GREEN |
| 21 | 110111111001001100010 | 19 | 18 | q71_certfix_N21.log | 50.6 | q71_certfix_N21ax.log | GREEN |
| 22 | 1011110111111000110000 | 18 | 17 | q71_certfix_N22.log | 50.6 | q71_certfix_N22ax.log | GREEN |
| 23 | 10111011101110011100010 | 20 | 19 | q71_certfix_N23.log | 56.0 | q71_certfix_N23ax.log | GREEN |
| 24 | 101110111011100111000100 | 20 | 19 | q71_certfix_N24.log | 58.2 | q71_certfix_N24ax.log | GREEN |

Every audit line, all 15 `#print axioms`:

```
'Q71ScaledN20Check.check_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Q71ScaledN20.inst_no_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'Q71ScaledN20.inst_family' depends on axioms: [propext, Classical.choice, Quot.sound]
... (identical trio for N21, N22, N23, N24)
```

The instances and checks compiled TO OLEANS
(.lake/build/lib/lean/LeanReceipts/Q71ScaledN{20..24}{,Check}.olean all
present) - the verification is the olean, and the audits consumed those
oleans.  The landing sites are LeanReceipts\LeanReceipts\ (instance +
check) and LeanReceipts\ (the Ax audit files), per the staged plan.

## THE CASCADE'S COMPLETION STATUS

- THE STAGED PLAN'S ROWS (q71_build_plan.txt, restored to the full N20..N24
  form): **ALL COMPLETE** - five instances, five builds, five audits, all
  green, serial, timed.
- The certificates' content (unchanged from the landed pipeline): the
  carrier's label currency, the k gamma labels, the k^2 disjointness, the
  difference-structure correspondence (pdiff = mask), the no-cube-with
  budget-1 theorem, the family-agnostic form, the min-hit tightness, the
  planted check - all kernel-checked per module and re-conjoined in
  check_all.

## WHAT REMAINS

1. **Pose 1's s = 9/10 cells: NOT STAGED.**  The staged plan contains
   exactly the five rows N20..N24; no s = 9/10 rows exist anywhere in the
   plan, the registration, or the record.  The s = 9 rung (the declared
   keying 2s+1 = 19) would require a NEW census pass to name k >= 19
   carriers at fresh widths before the (now-fixed) emitter can emit rows -
   the emitter itself no longer blocks ANY future width.
2. **#4's landing (the transfer record stamp)**: belongs to the main
   session (this file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md).
3. The other kernel boundaries are unchanged: the tau lane stays capped at
   (17, 8) measured (Run 909) and the census edge is Run 917's
   mechanism - this pass fixed the PACKING lane's one blocker, not those.
4. Optional hygiene (not blocking): the check modules' module-system hint
   (`imports Mathlib.Tactic ... consider adding module`) is a warning the
   whole record already carries; the emitter emits the same shape as the
   landed toys.

## THE ARTIFACTS

- Fixed emitter: scripts/q71_emit.py (emit(): the val-dispatch + omega
  arm; the Check docstring's `/-!`; the in-file diagnosis comments).
- Regen driver for the ladder widths: scripts/q71_regen_ladder.py (N23/N24
  re-emitted through the fixed emitter; every datum re-checked fresh; the
  Run 917 census provenance preserved byte-for-byte in the manifests).
- Regenerated + landed instances: LeanReceipts\LeanReceipts\Q71ScaledN{20..24}.lean
  (+ the Check modules) and LeanReceipts\Q71ScaledAxN{20..24}.lean.
- Logs: Temp\opencode\q71_certfix_{repro1,N20,N20ax,N21,N21ax,N22,N22ax,N23,N23ax,N24,N24ax}.log
- Manifests refreshed in place: q71_scaled_n{20,21,22}_manifest.json,
  q71_ladder_n{23,24}_manifest.json (each now carries the match_form note).

NO P=NP OR P!=NP CLAIM - the certified cells are the TOYS' scaled
filters; s = 8 is a CONSTANT; the filters remain filters.  Circle.

---

# THE APPEND — RUN 954: THE S = 9/10 CERTIFICATION EMISSION — THE FOUR NEW
# CELLS (23, 9), (23, 10), (24, 9), (24, 10) EMITTED, BUILT, CHECKED, AND
# AUDITED GREEN (SERIAL, ONE LEAN AT A TIME): THE DEMONSTRATED PAIR (24, 10)
# LOSES THE ASTERISK.

## THE FIVE-LINE HEADER (the append)

```
DECIDES:     THE CERTIFIED TIER CLIMBS TO THE TOP OF THE DEMONSTRATED
             REACHES — ALL FOUR NEW (n, s) CELLS ARE NOW KERNEL-CERTIFIED.
             (1) THE EMISSION (from Pose 1's BANKED receipts, Run 928 /
             pose1_tier_out.json — ZERO new enumeration): the four cells'
             instances carry the width's representative attainer (n = 23:
             the PRIME 10111011101110011100010, tau 20; n = 24: the
             FIRST-MEASURED 101110111011100111000100, tau 20) with the
             BANKED packing families — the masks/gammas byte-identical to
             the kernel-certified Q71ScaledN23/N24 data blocks (fresh
             byte-checks through the banked instrument before emission:
             the ftab rebuilds 34.2 s at n = 23 and 69.7 s at n = 24,
             cached thereafter; the fresh gammas asserted BYTE-EQUAL to the
             Run 917 ladder manifests' gammas at both widths) — and the
             CELL'S OWN BUDGET (9 or 10 per the cell).  THE EMITTER'S
             BUDGET PARAMETER NEEDED THE EXTENSION and got it at the root
             (item 2).  148 emitter checks, zero failures.
             (2) THE BUDGET AXIS (the width-proof pattern extended to the
             budget axis — Run 953's remedy shape, one axis over): the old
             consumption (Q54PipelineBase.no_cube_correct) is COUPLED to
             the budget by `hks : s + 1 = k` — it kills |wit| <= k - 1 and
             NOTHING ELSE, so at k = 20 it cannot certify ANY cell whose
             budget s < 19; the (23, 9)/(23, 10)/(24, 9)/(24, 10) cells
             were UNREACHABLE by the landed emitter.  THE FIX AT THE ROOT
             (scripts/q71_emit.py, the new emit_scell + the driver
             scripts/q71_emit_s910.py): the per-cell consumption is the
             BUDGET-GENERIC theorem inst_no_member_le (any B with
             B + 1 < k) going through the family-agnostic
             CoveringLemma.minhit DIRECTLY — the cube's generic refusal
             structure (Q54PipelineBase.pcert_L0, window-invariant) feeds
             minhit; omega closes k <= |wit| against |wit| <= B.  This is
             CoveringLemma.toy_instance's own proof text (the landed toy's
             kill at s = 8 with k = 9 = s + 1), generalized to k > s + 1.
             ONE PROOF, EVERY BUDGET B <= 18 — exhaustive at every budget
             exactly as the val-dispatch match is exhaustive at every
             width; no catch-all, no sorry, no new axioms.  The named
             consumption theorems are its definitional instances:
             inst_no_member at the cell's budget s (THE CELL), inst_
             no_member_succ at s + 1 (the banked receipt's min-hit bound
             direction: min_hit = s + 1), inst_family/inst_family_succ/
             inst_family_le over ANY finite family.  The evidence half's
             honesty is preserved in the modules: at the s = 9 cells the
             docstring cites the BANKED s = 10 receipt (min_hit = 11) for
             the succ direction; at the s = 10 cells the docstring states
             PLAINLY that no banked brute receipt exists at s = 11 (the
             instrument's one pass ran to s = 10) — the succ kill is the
             pigeonhole against k, not the brute.  A first emission draft
             wrote the succ min-hit as a hardcoded s + 1 (a wrong number
             at s = 10); caught on read-back, fixed in the EMITTER, and
             the four modules regenerated — never patched.
             (3) THE CASCADE, SERIOUS AND SERIAL (one lean build at a
             time; the crash guard checked before EVERY build; every
             build + every audit logged in Temp\opencode\q71_cert_s910_*.
             log):
               (23, 9)  build 56.3 s (instance 40 s + check 8.7 s)  audit GREEN
               (23, 10) build 55.9 s (instance 40 s + check 8.7 s)  audit GREEN
               (24, 9)  build 58.3 s (instance 43 s + check 8.8 s)  audit GREEN
               (24, 10) build 57.9 s (instance 42 s + check 8.8 s)  audit GREEN
             each build via `lake build LeanReceipts.Q71ScaledN{23,24}S{9,
             10}Check` (the instance + check modules both compiled TO
             OLEANS — the verification is the olean, per the discipline;
             all eight oleans present), each audit via `lake env lean
             -M 32768 Q71ScaledAxN{...}S{...}.lean` (#print axioms on
             check_all, inst_no_member, inst_no_member_succ, inst_no_
             member_le, inst_family — TWENTY #print axioms across the four
             cells).  THE AUDIT, ALL TWENTY: `depends on axioms: [propext,
             Classical.choice, Quot.sound]` — the exact standard trio, NO
             sorryAx anywhere; all eight landed modules byte-checked
             sorry-free (the only "sorry" string in any of them is the
             comment that says "no sorry"); the decide costs stay
             O(1)-row (k^2 disjointness + k label parses + the planted
             check at k = 20 — the Run 909 packing-lane law, unchanged:
             builds 56–58 s, the same window as the landed N23/N24).
HOURS:       the emitter extension (~20 min, incl. the read-back catch and
             the regen) + the fresh ground truth (34.2 + 69.7 s of ftab
             rebuilds through the banked instrument) + the four serial
             builds and audits (~4.6 min of lean wall time) + the bank.
             Every numeric datum re-checked fresh through the banked
             instrument (scripts/wf_v3_attempt.py's ftab_for, verbatim)
             BEFORE emission, as in every prior pass; the banked packing
             families' byte-identity to the Run 917 manifests asserted
             per cell.
PRIOR CASE:  Run 953 (THE EMITTER WIDTH-PROOF — the val-dispatch match
             form, exhaustive at every k; the five scaled instances
             N20..N24 kernel-certified; THE CRASH-GUARD AND OLEAN
             DISCIPLINES THIS PASS INHERITS VERBATIM); Run 928 (Pose 1 —
             the s = 9 and s = 10 killing evidence on ALL 11 attainers,
             the banked receipts this emission's evidence half; the
             staged-certification plan's four rows, now all built); Run
             917 (the ladder: the attainer census at n = 23/24, the
             banked packing families); Run 912 (the same demonstration
             shape at s = 8); Run 908/Q66 (the range theorem: R(23) = 9,
             R(24) = 10 — the cells sit EXACTLY on the theorem's own
             reaches); Run 909 (the kernel-cost law — the packing lane's
             decide counts stay O(1)-row, no -M bite).
ANALOGUE:    Run 953's own shape, one axis over: a HARD COUPLING inside
             the landed consumption theorem (hks : s + 1 = k) that only
             bites when a cell's budget falls below k - 1 — the same
             remedy: diagnose the coupling EXACTLY, fix the EMITTER (the
             generator) with a generic form (one proof, every budget),
             and let the regenerated artifacts inherit the fix.  The
             generic form is also the Q54 cost-law shape's cousin AGAIN:
             a definitional dispatch, this time over the budget axis.
LIMIT:       the certification remains TOY-TIER (s = 9 and s = 10 are
             CONSTANTS; NO P=NP OR P!=NP CLAIM — the filters remain
             filters).  The kernel kill's reach at these carriers is the
             pigeonhole B + 1 < k = 20 (B <= 18): the cells at 9/10 sit
             8–9 budgets INSIDE that reach and 8+ below the tau lane
             (min_gw/tau 18–21 everywhere, banked) — the kernel
             certification is the PIGEONHOLE's, not the brute's, and the
             evidence half's receipts (brute-none, gate-zero) remain the
             independent demonstration at the cells' own budgets.  The
             per-attainer coverage: the EVIDENCE half held on all 11
             attainers at both budgets (Run 928, unchanged — zero
             exceptions); the KERNEL certification carries the width's
             representative attainer (the landed packing family's
             carrier); the other 9 attainers' cells remain
             evidence-certified with their receipts banked in
             pose1_tier_out.json — and the budget axis makes any future
             per-attainer kernel rows a DATA change, not a proof change
             (the emitter now emits them mechanically).  R(25) = ? is the
             NEXT pose's territory; #4's landing (the transfer record
             stamp) belongs to the main session.
```

---

## THE EMISSION, IN DETAIL

### The cell set and the carriers (Run 928's demonstrated-pair update)

| cell | instance | carrier | carrier's tag | tau | k | budget | succ |
|---|---|---|---|---|---|---|---|
| (23, 9) | Q71ScaledN23S9 | 10111011101110011100010 | PRIME (pure singleton) | 20 | 20 | 9 | 10 |
| (23, 10) | Q71ScaledN23S10 | 10111011101110011100010 | PRIME (pure singleton) | 20 | 20 | 10 | 11 |
| (24, 9) | Q71ScaledN24S9 | 101110111011100111000100 | FIRST-MEASURED | 20 | 20 | 9 | 10 |
| (24, 10) | Q71ScaledN24S10 | 101110111011100111000100 | FIRST-MEASURED | 20 | 20 | 10 | 11 |

Each cell's masks/gammas are the BANKED packing families — the exact
masks/gammas the kernel-certified Q71ScaledN23/N24 instances carry
(Run 917's ladder manifests), re-derived fresh through the banked
instrument and asserted byte-identical before emission.  The instances
differ from the landed N23/N24 modules ONLY in the budget axis (the
consumption theorems) and the cell docstrings.

### The budget axis (the emitter's extension, at the root)

The landed consumption chain: `no_cube_correct ... (hks : s + 1 = k)` —
the Q54PipelineBase theorem's budget predicate is the EQUALITY
`s + 1 = k`, so the theorem kills |wit| <= k - 1 and cannot express the
kill at any s < k - 1.  The four new cells (budgets 9/10 at k = 20) fall
in exactly that gap.  The fix (scripts/q71_emit.py: `emit_scell`, driven
by scripts/q71_emit_s910.py):

```lean
theorem inst_no_member_le (B : Nat) (hB : B + 1 < 20)
    (S : Finset (Fin 23)) (hS : S.card ≤ B) :
    ¬ CorrectOn (pcert zf S) instCover := by
  intro hcorr
  obtain ⟨_, href⟩ := hcorr
  have hhit : ∀ j, (masks j ∩ S).Nonempty := by
    intro j
    rw [← masks_diff j]
    exact pcert_L0 zf S (rejOf j) (href j)
  have hk : (20 : Nat) ≤ S.card := minhit masks_disjoint hhit
  omega
```

- budget-generic (B a UNIVERSAL, hypothesis B + 1 < k — exhaustive at
  every B <= 18, one proof);
- no coupling, no catch-all, no sorry, no new axioms (the audit
  confirms: the standard trio only);
- the named cell theorems are definitional instances:
  `inst_no_member := inst_no_member_le s (by omega) S hS` and
  `inst_no_member_succ := inst_no_member_le (s+1) (by omega) S hS`.

### The staged emission (the crash guard honored end to end)

The emitter wrote the four instance/check/ax trios into
Temp\opencode\q71_stage\ (never directly into LeanReceipts), saved the
build plan `q71_s910_build_plan.txt`, and printed it; the builds then
fired ONE at a time, the crash guard (`Get-Process lean`) checked before
every build, and each cell went GREEN before the next fired.  Per-cell
manifests: q71_scell_n{23,24}_s{9,10}_manifest.json (each carries the
cell's carrier, the banked masks/gammas, the budget axis's consumption
fields, and the Evidence-Half provenance block pointing at Pose 1's
verdict for the carrier at the cell's budget).

## THE RECEIPTS (serial; one lean build at a time; logs in Temp\opencode)

| cell | instance | budget | build log | build s | audit log | audit |
|---|---|---|---|---|---|---|
| (23, 9) | Q71ScaledN23S9 | 9 (+succ 10) | q71_cert_s910_N23S9.log | 56.3 | q71_cert_s910_N23S9ax.log | GREEN |
| (23, 10) | Q71ScaledN23S10 | 10 (+succ 11) | q71_cert_s910_N23S10.log | 55.9 | q71_cert_s910_N23S10ax.log | GREEN |
| (24, 9) | Q71ScaledN24S9 | 9 (+succ 10) | q71_cert_s910_N24S9.log | 58.3 | q71_cert_s910_N24S9ax.log | GREEN |
| (24, 10) | Q71ScaledN24S10 | 10 (+succ 11) | q71_cert_s910_N24S10.log | 57.9 | q71_cert_s910_N24S10ax.log | GREEN |

Every audit line, all twenty `#print axioms` (five per cell:

```
'Q71ScaledN23S9Check.check_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Q71ScaledN23S9.inst_no_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'Q71ScaledN23S9.inst_no_member_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Q71ScaledN23S9.inst_no_member_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Q71ScaledN23S9.inst_family' depends on axioms: [propext, Classical.choice, Quot.sound]
... (the identical five for N23S10, N24S9, N24S10)
```

The instances and checks compiled TO OLEANS
(.lake/build/lib/lean/LeanReceipts/Q71ScaledN{23,24}S{9,10}{,Check}.olean
all present) — the verification is the olean, and the audits consumed
those oleans.  The landing sites are LeanReceipts\LeanReceipts\ (instance
+ check) and LeanReceipts\ (the Ax audit files), per the staged plan.

## THE CASCADE'S COMPLETION STATUS — AND THE ASTERISK

- **THE FOUR NEW CELLS: ALL COMPLETE.**  (23, 9), (23, 10), (24, 9),
  (24, 10) — four instances, four builds, four audits, all green, serial,
  timed.  The certification cascade's staged plan is now COMPLETE at
  every row it ever carried: the s = 8 rung (Run 953's N20..N24) AND the
  s = 9/10 rungs (this pass).
- **THE ASTERISK: DROPPED ON EVERY KERNEL-CERTIFIED CELL.**  Run 928
  banked the demonstrated pair as (24, 10)* — the asterisk marking the
  STAGED (not built) kernel certification.  All four cells are now
  kernel-certified, so the asterisk loses its bearer at every cell:
  **(23, 9), (23, 10), (24, 9), (24, 10) — asterisk DROPPED; the
  demonstrated pair is now (24, 10), UNQUALIFIED** (kernel-certified at
  the width's representative carrier, demonstrated on all 4 attainers,
  exact at the range theorem's own reach R(24) = 10).  Per width: the
  reach at n = 23 (s = 10 demonstrated, 7/7 attainers) is now
  kernel-certified at BOTH budgets on the representative carrier; the
  reach at n = 24 (s = 10 demonstrated, 4/4) likewise.  The reach ladder
  R(20) = 8, R(21) = 9, R(22) = 9, R(23) = 9, R(24) = 10 now carries
  kernel-green cells at the top two rungs' budgets exactly.
- The per-attainer status (unchanged from Run 928, restated): the
  killing evidence holds on ALL ELEVEN attainers at BOTH budgets — the
  receipt table (tau EXACT 18–21, min_hit = 10/11, brute None over
  1,698,160 / 2,842,226 cubes at n = 23 and 2,579,130 / 4,540,386 at
  n = 24, 0 gate-certifying cubes at every base AND merged f = 1 cell)
  is banked in pose1_tier_out.json; this pass's kernel certification
  adds the representative carriers' cells; the other nine attainers'
  cells stand evidence-certified (the emitter now emits their kernel
  rows mechanically should the record want them).

## THE ARTIFACTS (the append)

- The budget-axis-extended emitter: scripts/q71_emit.py (emit_scell:
  the val-dispatch match form carried over byte-for-byte + the
  budget-generic inst_no_member_le consumption + the per-cell
  docstrings) and the driver scripts/q71_emit_s910.py (the four cells,
  148 checks, the staged plan).
- Regenerated + landed instances: LeanReceipts\LeanReceipts\
  Q71ScaledN{23,24}S{9,10}.lean (+ the Check modules) and
  LeanReceipts\Q71ScaledAxN{23,24}S{9,10}.lean.
- Logs: Temp\opencode\q71_cert_s910_{emit,N23S9,N23S9ax,N23S10,
  N23S10ax,N24S9,N24S9ax,N24S10,N24S10ax}.log.
- Manifests: q71_scell_n{23,24}_s{9,10}_manifest.json (the four cells'
  emission + evidence-provenance records).

NO P=NP OR P!=NP CLAIM - s = 9 and s = 10 are CONSTANTS; the certified
cells are the filters' toy-tier cells at the range theorem's own top
reaches; the filters remain filters.  Circle.
