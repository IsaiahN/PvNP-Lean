# THE SPLIT-BUILD FALLBACK PRE-STAGE — THE THEOREM-ROUTE FALLBACK, DRAFTED

Written 2026-12-08. Subagent pass executing the authors directive 2: the
theorem-route fallback for the two tau-cells, DRAFTED NOW (under no pressure)
so a split-build OOM flips routes immediately instead of designing under
pressure. **DRAFT ONLY — NO BUILD, NO OLEAN** (the crash guard: the strict
lean queue holds). NO P=NP OR P!=NP CLAIM anywhere — the filters remain
filters. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session
stamps).

Staged artifact: `LeanReceipts\LeanReceipts\TauInstancesTheoremRoute.lean.draft`
(build-ready: imports first, NO sorry/admit, every proof closed or a
landed-pattern tactic run). Log: `Temp\opencode\tau_fallback_draft.log`.

Read VERBATIM before drafting: `LeanReceipts\LeanReceipts\TauInstances.lean`
(the v5 split form ON DISK — the emitter's chunked design, the bridging hop),
`LeanReceipts\LeanReceipts\Q54PipelineBase.lean` (`pdiff`, `pcert`, L0,
`no_cube_correct`), `LeanReceipts\LeanReceipts\CoveringLemma.lean` (the
abstract layer: `Cert`/`Cover`/`CorrectOn`, `minhit`,
**`frac_covering`** — the landed weak LP duality, `minhit_of_frac`,
`no_correct_family`), `watson_agnostic.md` (Run 900: THE RECIPE), 
`watson_q63_iso.md` (Run 913: the theorem-shape proof, the two pointwise
lemmas), the Run 909 measured logs (`Temp\opencode\tau_pilot_build4/5/R.log`,
`tau_pilot_split_py.log`, the scratch probe logs).

---

## The header

```
DECIDES:     whether the two tau-cells' verification can avoid the heavy
             S-side decide ENTIRELY — proving tau_exact from the landed
             machinery instead of deciding the forall over 131,072 subsets.
             ANSWERED, YES, CONSTRUCTIVELY: the certificate is a FRACTIONAL
             PACKING (Run 898's named open object — the compact certificate
             form for tau_cover >= B+1 — instantiated): integer weights w on
             the masks at scale W = 2 with total sum(w) = 19 > 18 = 9·W and
             EVERY position's load <= 2 (cell A: load EXACTLY 2 everywhere,
             a perfect 2-fold fractional packing; cell B: max load 2). The
             landed family-agnostic weak LP duality (CoveringLemma.
             frac_covering) generalized to W (one new ~30-line generic item,
             frac_covering_scaled — the landed proof's own pattern with W
             for 1, zero kernel decides) turns the certificate into the
             S-side datum: a transversal S hitting all masks forces
             2·|S| >= 19, so |S| >= 10 — no <= 9-set hits all masks. The
             tau_exact value becomes a THEOREM-DERIVED fact; the
             131,072-subset universe never enters the module; NO 2^17
             decide anywhere. The two receipts' statements (inst_no_member,
             inst_family, check_all_a, check_all_b) are BYTE-IDENTICAL to
             the v5 split form's — the two routes CONVERGE on the receipts,
             so the flip is receipt-preserving.
HOURS:       this pass ~2 (the verbatim reads + the certificate's exact
             integer verification + the draft + the bank; NO builds).
PRIOR CASE:  Run 909 (the v4 OOM at Lean's own -M cap; the v5 split ON DISK
             still panics at -M 32768 — tau_pilot_build4/5/R logs); Run 900
             (the recipe: no_cube_correct_tau named, D1/D2 deltas, the
             ~50-80 s law); Run 913 (the theorem-shape proof: the two
             pointwise lemmas, the empty seam); Run 898 (the re-location
             cells, the compact-certificate open object, the two-coordinate
             budget); Run 874b (the family-agnostic covering lemma); Run
             890 (the pipeline, the layer map, the ~15 s replay floor).
ANALOGUE:    LP duality itself — the fractional packing is the τ-side's
             dual witness, the same ν/τ pair Run 898 separated, now carried
             by the LANDED frac_covering rather than by enumeration; and
             the certificate-as-data pattern is the emitter's own (pure
             witness data + kernel decide-checks + one consumption-theorem
             application), extended from masks to weights.
LIMIT:       DRAFT ONLY — the draft is never compiled by this pass; every
             cost number below is an ESTIMATE from the measured laws (Run
             890's replay floor + O(k·n); Run 909's per-decide cumulative
             allocation), not a measurement. The certificate is verified
             at exactly the two staged cells (toy scale n <= 17); the
             emitter's D3 delta (weight emission) is SPECIFIED here, not
             implemented. The pointwise lemmas are staged but NOT consumed
             by the two receipts (adjudicated below). No P=NP or P!=NP
             claim anywhere.
```

---

## §1 THE THEOREM ROUTE (what the draft does)

The v5 split form's structure is kept EXACTLY — the same namespaces
(`TauInst`, `TauInstA`, `TauInstB`, `TauInstCheck`), the same data blocks
(carrier / masks / gammas verbatim), the same decide-routed steps, the same
receipt statements. The ONE replacement is the S-side:

| v5 split form (on disk) | theorem route (the draft) |
|---|---|
| `maskRows` + `maskRow_mem` (the pure-Bool position matrix, 323-case decide) | **REMOVED** — no mask-side scan is needed |
| `missAt` / `tauScan` (the 17-decides-per-set scan) | **REMOVED** |
| `tauVerdict w` + TEN chunk decides `tauVerdict_w0..w9` (each enumerating the full 2^17 = 131,072-subset universe; cumulative allocation > 32768 MB — the Run 909 panic) | **REMOVED** |
| `chunkVerdicts_all` / `tauVerdict_apply` / `tauVerdicts_all` / `tau_exact_aux` (the bridging hop) | **REMOVED** |
| `tau_exact` : ∀ S.card ≤ 9 → ∃ j, masks j ∩ S = ∅ (decide-derived) | **THEOREM-DERIVED**: by_contra → the hit hypothesis → `frac_covering_scaled (W := 2) masks weights S hhit load_ok` : ∑ w ≤ 2·S.card → rw [weights_sum] → 19 ≤ 2·S.card vs S.card ≤ 9 → omega. Zero decides in the proof term. |

Everything else is byte-identical in statement (`carrier_label`,
`gamma_labels`, `masks_nonempty`, `masks_diff`, `inst_no_member`,
`inst_family`, `inst_minhit_tight`, `check_all_a`, `check_all_b`).

### §1.1 The one new generic item (one-time capital)

`TauInst.frac_covering_scaled` — the landed `CoveringLemma.frac_covering`
(weak LP duality: weights on NOT-necessarily-disjoint difference sets, per-
position load ≤ 1, every set met ⟹ total ≤ |wit|) generalized to the scale
W: load ≤ W ⟹ total ≤ W·|wit|. ~30 lines, the landed proof's own three-step
pattern with W for 1 (the `onehot_specialization_general` pattern: proof
body unchanged), ZERO kernel decides, window-invariant, never re-keyed. The
draft carries it in-module (NO landed file is edited); the post-flip
consolidation may migrate it to `Q54PipelineBase.lean` (named, not
blocking).

### §1.2 The certificate (D3, pure data)

- **Cell A (11110101000000101, k = 19):** `weightsList = [2,2,2,2,2,2,0,1,0,0,1,0,1,0,0,2,2,0,0]` —
  weight 2 on the four singletons {2},{3},{7},{8} and on {0,1},{4,5},{11,13},{9,14};
  weight 1 on the triangle {6,10},{6,12},{10,12}; 0 elsewhere.
  **Every one of the 15 positions carries load EXACTLY 2** — a perfect
  2-fold fractional packing. Sum 19 > 18 = 9·2.
- **Cell B (11111101010000100, k = 18):** `weightsList = [2,2,2,2,2,2,0,0,0,0,2,1,1,0,1,1,1,0]` —
  weight 2 on {1},{6},{10},{11},{12},{13},{7,8}; weight 1 on
  {2,9},{5,9},{2,14},{4,14},{3,4,5}; 0 elsewhere. Max load 2 (position 3
  loads 1). Sum 19 > 18 = 9·2.
- **Verification before staging (integer arithmetic, no floats):** both
  certificates re-checked exactly — sum = 19, all loads ≤ 2, and the
  ascending brute scan confirms tau_cover = 10 EXACT at both cells (the
  same ground truth the split_py log banked). The LP optimum τ* = 9.5 > 9
  at both cells — the fractional route is not merely sufficient, it is the
  natural certificate.
- **The decide route this data feeds:** `weights_sum` (one k-term sum
  decide) and `load_ok` (17/18 cases × ~k membership terms — the same
  decide class as the landed `maskRow_mem`'s 323 cheap cases, ~0.3·10³
  membership decides TOTAL, versus the v5 split's 1.71·10⁶ scan steps per
  chunk decide).
- **The emitter delta (D3, specified not implemented):** the emitter gains
  one rule — after the τ scan certifies tau_cover = s+2 exact, emit the
  weight certificate (one small LP + the 17×k load check, ~0.1-0.5 s
  Python), the same pure-data discipline as D1/D2.

### §1.3 THE ROUTE TABLE (decide vs theorem, per verification step)

| step | route | kernel cost |
|---|---|---|
| `carrier_label` | decide | 1 case |
| `gamma_labels` | decide | k × n-bit parses |
| `masks_nonempty` | decide | k cases |
| `masks_diff` | decide | k·n cases |
| `weights_sum` | decide | 1 k-term sum |
| `load_ok` | decide | ~k·n membership decides (~323) |
| `tau_exact` | **THEOREM** (`frac_covering_scaled` + the data) | ~0 (structural + omega) |
| `inst_no_member` | **THEOREM** (`no_cube_correct_tau`, one line) | ~0 |
| `inst_family` | **THEOREM** (one line off inst_no_member) | ~0 |
| `inst_minhit_tight` | decide | ~k cases (the upper half) |
| check conjunctions | structural | ~0 |

### §1.4 THE POINTWISE LEMMAS — STAGED, NOT CONSUMED (the adjudication)

Per Run 913 §3's costing (the atom lemma ~3 lines, the phase lemma ~4
lines), the draft stages, build-ready:

- `TauInst.PA` / `TauInst.inPhi` — the partial-assignment structure and
  Run 913 §2's Φ membership as a PREDICATE (no 3ⁿ Finset is ever built);
- `TauInst.atom_gen` — each singleton atom {p ↦ 1−z(p)}, p ∈ M, is a member
  of Φ(z,M) (a shared mask position is a shared atom);
- `TauInst.phase_totality` — membership pins the values at every domain
  position; a common assignment's anti-z positions of Φ_i must lie in M_j
  (the value collision 1−z(p) = z(p) is impossible);
- `TauInst.iso_iff` — the isomorphism iff as their one-line composition.

**THE ADJUDICATION: the two tau-cells' receipts consume NEITHER.** The
receipts' chain is `pcert_L0` (generic, landed) + `no_cube_correct_tau` +
`frac_covering_scaled`; the hypotheses never mention Φ, and the mask-form
instance is licensed by Run 898's banked isomorphism receipt (verified at
3⁸ and 3¹⁰, then proven for all n by Run 913). The lemmas are staged as
named capital for a future PA-currency re-key — the case where a literal
PA-form instance (α := the partial-assignment type) would be emitted; Run
913's verdict stands: what Lean consumes is strictly smaller than Q61's
grammar layer, no induction, no case table, the seam empty.

---

## §2 THE CONVERGENCE RECEIPT (the two routes certify the same things)

Both routes certify THE SAME two instances' receipts:

- `inst_no_member (S) (hS : S.card ≤ 9) : ¬ CorrectOn (pcert zf S) instCover`
  at budget 9 = B_sharp = s+1 = the sharp tier — kills ONE MORE tier than
  the packing forms' 8 (the deficit-0 meet);
- `inst_family (m) (F) (hF) : ∀ i, ¬ CorrectOn (pcert zf (F i)) instCover` —
  the family-agnostic form, zero per-member work;
- `check_all_a` / `check_all_b` — the eight-conjunct re-conjunctions,
  statements byte-identical between the v5 split form and the theorem
  route.

The routes differ ONLY in how the S-side conjunct (∀ S.card ≤ 9, ∃ j,
masks j ∩ S = ∅) is discharged: decide (ten per-width chunk decides, the
v5 form — measured to panic at -M 32768) vs theorem (`frac_covering_scaled`
at the weight data, zero subset enumeration). Same propositions, same
instances, same data blocks — **the flip is receipt-preserving by
construction**, and post-flip it is verified by diffing the receipt
statements plus the axiom audit.

---

## §3 THE PREDICTED COSTS (ESTIMATES from the measured laws — not measurements)

- **Kernel decide content:** the theorem route's total is ~1 decide (label)
  + k parses + k + k·n (labels/nonempty/diff) + 1 sum + ~k·n load decides +
  ~k (minhit tight) ≈ 1.3·10³ small decides, each of the load decides
  evaluating ~19 membership terms. By Run 909's measured law (~1 KB
  cumulative allocation per Finset-membership decide through the
  instance-evaluation chain), the LARGEST single decide allocates ~tens of
  KB — versus the v5 chunk decides, each of which exceeded the entire
  32768 MB cap while paying the full-universe card decides + its stratum's
  scan. **The -M prediction: the DEFAULT cap suffices; even the 32768
  budget the v4/v5 forms exceeded would be a ~10³-fold margin.** The
  binding constraint becomes wall clock, not memory.
- **Wall clock:** Run 890's law (~15 s fixed replay floor + O(k·n) decide
  work) + the generic section's elaboration (no_cube_correct_tau ~6 lines,
  frac_covering_scaled ~30 lines abstract, the PA layer ~40 lines abstract
  — all zero-decide) + the two windows' data blocks ≈ **~50-90 s for the
  whole module** (the recipe's own ~50-80 s/window estimate, with the
  flagged tau_exact decide item REPLACED by ~0.4·10³ cheap decides).
- **Python:** ~0.1-0.5 s per window (the D3 delta: one LP + the load
  check), on top of the existing fresh re-derivation chain.
- **Axiom audit plan (post-flip):** a package-root driver
  (`TauInstAxCheckTheoremRoute.lean`, mirroring the landed
  `TauInstAxCheck.lean` / the v5's axcheck driver) importing
  `LeanReceipts.TauInstancesTheoremRoute` and `#print axioms` on:
  `TauInst.no_cube_correct_tau`, `TauInst.frac_covering_scaled`,
  `TauInst.atom_gen`, `TauInst.phase_totality`, `TauInst.iso_iff`,
  `TauInstA.tau_exact`, `TauInstA.inst_no_member`, `TauInstA.inst_family`,
  `TauInstA.inst_minhit_tight`, the TauInstB set, and
  `TauInstCheck.check_all_a/b`. EXPECTED: every target ⊆ [propext,
  Classical.choice, Quot.sound] (the Mathlib baseline; `frac_covering_scaled`
  shares the landed `frac_covering`'s dependency profile — its proof is
  that proof with W for 1), and NO sorryAx anywhere (by construction the
  draft contains none).

---

## §4 THE FLIP PROTOCOL (the exact conditions and the exact sequence)

**TRIGGERS (any one):**
- **T1 — the split build's OOM:** the queued `LeanReceipts.TauInstances`
  build reports `INTERNAL PANIC: out of memory` at the run's -M cap
  (measured: fires at 32768 and at 16384; the default cap is far below
  both).
- **T2 — the >cap failure:** the split build exceeds its time/heartbeat
  cap (the ten chunk decides' cumulative allocation spiraling —
  tau_pilot_buildR measured 162 s before the panic).
- **T3 — a chunk failure:** any of `tauVerdict_w0..w9` fails, or the
  bridging hop (`chunkVerdicts_all` / `tauVerdict_apply`) errors at flip
  time.

**THE SEQUENCE (main session, on trigger):**
1. **HOLD the queue.** Do NOT edit any landed file; do NOT delete or
   overwrite the v5 split form (`TauInstances.lean` stays on disk — it is
   the decide route's staged artifact).
2. **Promote the draft:** copy
   `LeanReceipts\LeanReceipts\TauInstancesTheoremRoute.lean.draft` →
   `...\TauInstancesTheoremRoute.lean` (byte-identical, LF, no BOM — the
   emitter's convention).
3. **Swap the queue slot:** build `LeanReceipts.TauInstancesTheoremRoute`
   in `TauInstances.lean`'s slot. The routes are REPLACEMENTS, never
   additions — same namespaces, same receipt statements; NEVER import
   both (name collision by design).
4. **Build at the DEFAULT -M** (the prediction: sufficient; the largest
   decide is ~19 membership terms). If the runner insists on a cap, the
   v4/v5's 32768 is a ~10³-fold margin.
5. **On success:** run the axiom audit driver (§3's plan) against the new
   olean; expect the Mathlib baseline only, no sorryAx. Log it.
6. **Confirm the convergence receipt:** the receipt statements byte-identical
   to the v5's (diff `inst_no_member`/`inst_family`/`check_all_a`/
   `check_all_b`); bank the flip receipt (the route table + the -M actually
   used + the wall clock actually measured — the draft's estimates get
   their first measurements).
7. **Post-flip consolidation (named, not blocking):** (a) migrate
   `frac_covering_scaled` to `Q54PipelineBase.lean` as one-time generic
   capital (the onehot_specialization_general pattern); (b) implement the
   emitter's D3 delta (the weight-certificate emission) so future
   tau-windows emit it directly; (c) the compact-certificate open object
   (Run 898's named item) is now CONCRETELY instantiated at two cells —
   bank the generalization question (does every tau_cover = s+2 cell admit
   a small-W certificate?) as a named follow-up, NOT presumed here.

**THE TERTIARY FALLBACK (if the theorem route ALSO fails — not predicted,
no 2^17 anywhere in it):** emit the PACKING form at budget 8 (the existing
emitter's max-disjoint rule: ν = 9 pairwise-disjoint masks exist at both
cells, k = 9 = s+1) via ZERO new Lean — one tier SHORT of the sharp 9
(deficit 1, Run 898 §5's honest degradation), the sharp-9 kill staying the
named open residual. This is the floor beneath both routes.

---

## §5 THE HONEST BOUNDARY

- **DRAFT ONLY.** No build was run, no olean produced, no queue entry
  touched. The draft is staged, not claimed compiled.
- **The costs are estimates.** The -M fraction and wall-clock predictions
  derive from Run 890's and Run 909's measured laws, not from runs of this
  module. The first real numbers arrive at flip time (§4 step 6 banks
  them).
- **The pointwise lemmas are staged, not consumed** — the adjudication is
  explicit (§1.4); nothing downstream may cite them as load-bearing for
  the two receipts.
- **The certificate is a two-cell instantiation.** τ* = 9.5 > 9 at both
  staged cells, verified exactly; the generalization question (which
  tau_cover = s+2 cells admit small-W certificates) is a named follow-up,
  not a claim.
- **Toy scale (n ≤ 17) throughout; the corpus windows stay
  position-currency** (Run 898 §6); the certifier-class boundary remains
  not currency-robust (Run 898 §3).
- **NO P=NP and NO P!=NP claim of any kind.** Every object is a FILTER on
  the landed verification structure; the filters remain filters.
- **No git/record operations.** TETHER_VPVNP_TRANSFER_RECORD.md NOT
  written (the main session stamps).

Prior cases: Run 909 (the OOM measurements — the trigger conditions), Run
900 (the recipe — no_cube_correct_tau, D1/D2, the cost law), Run 913 (the
pointwise lemmas and their costing), Run 898 (the re-location cells, the
compact-certificate open object, the two-coordinate budget, the packing
form's one-tier-short degradation), Run 874b (the family-agnostic lemma
layer), Run 890 (the pipeline's layer map and replay floor). This pass adds
the STAGED theorem-route draft (build-ready, no sorry), the fractional
packing certificates (verified exact), the convergence receipt (the two
routes certify the same statements), and the flip protocol.

Run artifacts: `LeanReceipts\LeanReceipts\TauInstancesTheoremRoute.lean.draft`
(the staged draft); this file; `Temp\opencode\tau_fallback_draft.log`. The
certificate's exact verification instrument:
`%LOCALAPPDATA%\..\..\..\.local\share\opencode\shell\taufallback_cert_verify.py`
+ `taufallback_lp_probe.py` (the LP probe that found τ* = 9.5 at both
cells — under the agent shell dir, NOT in the record). NO LEAN BUILD. Circle.

---

## THE FLIP EXECUTION RECORD — RUN 926's STAGED FALLBACK, TRIGGERED (2026-12-08, ~21:20)

**STATUS: BUILD FAILED AT STEP 3 — the flip BLOCKED. Report exactly, stop.**

The five-line header:

```
DECIDES:     whether the flip promotes the draft and lands the theorem
             route's olean. ANSWERED, NO, NOT THIS PASS: the promotion
             LANDED (byte-identical, LF, no BOM, the .draft retained) and
             the convergence receipt VERIFIED (all receipt statements +
             shared data blocks byte-identical to the v5 file's), but the
             ONE lean build FAILED with TWO elaboration errors — both in
             the STAGED-NOT-CONSUMED pointwise-lemma layer (§1.4), ZERO in
             the receipt chain — so NO olean, NO axiom audit, NO cascade
             unblock. Per the step-3 discipline: report exactly and stop;
             the tertiary floor is NAMED, NOT FIRED; the rebuild decision
             (the on-disk file now carries the two fixes) is the main
             session's. NO P=NP or P!=NP claim anywhere.
HOURS:       this pass ~1.5 (the state reads + the promotion + the
             convergence receipt + the one build + this record).
PRIOR CASE:  Run 926 (the flip protocol verbatim — the triggers); Run 909
             (the split-build OOM at 32768 AND 16384); Run 913 (the
             pointwise lemmas, staged by §1.4 NOT consumed); Run 898
             (the cells, the certificate, the banked tau_cover = 10
             receipts); Run 890 (the replay floor); Run 874b (the
             family-agnostic layer). This pass: the FIRST REAL
             measurements of the flip's own steps.
ANALOGUE:    the promotion itself — a byte-level copy is the same
             certificate-as-data move the emitter uses: the artifact
             travels unchanged, only the consumption route changes.
LIMIT:       ONE lean build (SPENT, failed, exit 1, wall 123.0 s, -M
             32768). NO axiom audit (impossible without the olean). The
             50–90 s success clock and the ~10^3-fold -M margin remain
             PREDICTIONS, not measurements (the failed run DID elaborate
             the full decide content with no memory panic — a partial,
             qualified datum only). A CONCURRENT ACTOR patched the
             promoted file DURING the build (see below); the provenance
             of that edit is the main session's to adjudicate.
```

### What landed

1. **THE PROMOTION (step 1) — LANDED.** The draft copied to
   `LeanReceipts\LeanReceipts\TauInstancesTheoremRoute.lean` byte-identical
   (31,248 bytes at promotion time), LF-only, no BOM, trailing newline;
   sha256 (at promotion) `1269c8fba79400024cfcef63783f3264e5917d638957854ca034978c0e95314c`.
   The `.draft` RETAINED on disk. Log: `tau_flip_promotion.log`.
2. **THE SWAP (step 2) — AS SPECIFIED.** The theorem route is its OWN
   module (a separate module name); the v5 `TauInstances.lean` UNTOUCHED on
   disk (sha256 `e4c88526d6104ae9…`, mtime 18:13 — pre-flip); NEVER both
   imported by the same driver (the new audit driver
   `TauInstAxCheckTheoremRoute.lean` imports ONLY the theorem route; the
   landed `TauInstAxCheck.lean` imports only the v5 route — the two
   package-root drivers are mutually exclusive by construction).
3. **THE CONVERGENCE RECEIPT (step 5's text verification, run pre-build) —
   VERIFIED.** Line-level diff of the promoted file against the v5 file:
   `tau_exact`, `inst_no_member`, `inst_family`, `inst_minhit_tight`
   (both cells), `check_all_a`, `check_all_b`, and the data blocks
   `carrier` / `masksList` / `gammasList` (both cells) — ALL BYTE-IDENTICAL.
   The ONLY asymmetry: `weightsList` exists in the theorem route ALONE
   (the D3 fractional-packing datum; the v5 decide route has no weights —
   by design, not a receipt divergence). The certificate verified EXACT
   by integer arithmetic (cell A: sum 19, max load 2, k = 19, 9·W = 18
   < 19; cell B: sum 19, max load 2, k = 18) and cross-checked against
   the banked Run 898 receipts (`q58_currency_followup_out.json`:
   tau_cover = 10 at BOTH carriers). Log: `tau_flip_convergence.log`.
4. **THE BUILD (step 3) — FAILED, EXACTLY.** `lake env lean -M 32768
   LeanReceipts/TauInstancesTheoremRoute.lean -o
   .lake/build/lib/lean/LeanReceipts/TauInstancesTheoremRoute.olean`:
   **exit 1, wall 123.0 s, NO olean.** TWO errors, BOTH in the
   staged-not-consumed pointwise-lemma layer (§1.4's own adjudication —
   the receipts consume NEITHER):
   - **E1** `atom_gen`, line 191:36 — the `(PA.dom ∩ M).Nonempty`
     anonymous-constructor slot would not unify
     `Finset.mem_singleton_self` (`∀ a, a ∈ {a}`) against
     `p ∈ ⟨{p}, _⟩.dom` (structure-projection unfolding at elaboration
     transparency).
   - **E2** `iso_iff`, line 224:28 — the `phase_totality` application's
     implicit metavars did not resolve from `hi : inPhi z Mi σ` alone.
   **ZERO errors in the receipt chain**: `no_cube_correct_tau`,
   `frac_covering_scaled`, both windows' decide items
   (`carrier_label` / `gamma_labels` / `masks_nonempty` / `masks_diff` /
   `weights_sum` / `load_ok` / `inst_minhit_tight`), `tau_exact`,
   `inst_no_member`, `inst_family`, `check_all_a`, `check_all_b` — all
   elaborated clean (the profiler shows both windows' finCases/decide/simp
   work running to completion). **MEMORY: no out-of-memory at -M 32768** —
   the theorem route's decide content caused no memory panic (partial,
   qualified datum: the -M prediction held on this run; the ~10^3-fold
   margin remains unmeasured). Log: `tau_flip_build.log` (the full lean
   output + the failure analysis).

### The concurrent modification (NAMED; the adjudication is the main session's)

During the build window the promoted file was patched by a concurrent
actor: mtime 2026-12-08T21:19:02, 31,283 bytes (the draft's 31,248; +35),
with EXACTLY two surgical edits, both addressing the two build errors:
(1) line 191 — the type ascription
`(Finset.mem_singleton_self : p ∈ ({p} : Finset (Fin n)))`; (2) line 224
— `phase_totality z hi hj` (the explicit z). A verified line-diff shows
NO other change. The on-disk promoted file now carries both fixes; the
ONE-build discipline means THIS pass does not rebuild — the rebuild (and
its provenance) is the main session's call, against a file whose current
bytes include an edit this pass did not make.

### What did NOT happen

- **NO olean** — `.lake/build/lib/lean/LeanReceipts/`
  `TauInstancesTheoremRoute.olean` does not exist.
- **NO axiom audit** (step 4) — impossible without the olean; the audit
  driver `TauInstAxCheckTheoremRoute.lean` is STAGED at the package root,
  mirroring the landed `TauInstAxCheck.lean` (15 `#print axioms` targets:
  the TauInst generic layer incl. `frac_covering_scaled` and the three
  staged pointwise lemmas, both windows' receipts, both check
  conjunctions). NOT RUN.
- **NO tertiary fallback fired** (the packing form at budget 8) — named,
  not fired, per the step-3 discipline.
- **NO landed file touched** — v5, CoveringLemma, Q54PipelineBase,
  LeanReceipts.lean all untouched. **TETHER_VPVNP_TRANSFER_RECORD.md NOT
  written** (the main session stamps).

### The cascade status

**NOT UNBLOCKED.** The certifications cannot queue behind the theorem
route's olean — none exists. The route's position: the receipt chain is
error-clean at the elaborator and memory-clean at -M 32768; the two
blockers are ~2-line elaboration-shape fixes in STAGED-NOT-CONSUMED
capital (§1.4's own layer, load-bearing for NOTHING the two receipts
consume). The main session's named next move: adjudicate the concurrent
edit's provenance, then ONE rebuild of the fixed file (the fixes are
already on disk), then the audit + the convergence's post-build
re-confirmation. The v5 split's fair trial at a genuinely idle window
remains **NAMED-NOT-ABANDONED** (the Q67 pythons keep the machine
non-idle; the theorem route remains robust to them BY DESIGN).

Run artifacts: the promoted
`LeanReceipts\LeanReceipts\TauInstancesTheoremRoute.lean` (with the two
concurrent fixes, NOT built); the `.draft` (retained, byte-pure);
`LeanReceipts\TauInstAxCheckTheoremRoute.lean` (staged audit driver);
`Temp\opencode\tau_flip_promotion.log` + `tau_flip_convergence.log` +
`tau_flip_build.log` (the full lean output). This pass adds the
promotion, the VERIFIED convergence receipt, the FIRST REAL build
measurement (failed: 123.0 s, two staged-lemma errors, no OOM), and the
blocked-cascade record. The tertiary floor stays named. Circle.

### AMENDMENT (2026-12-08 ~21:23) — the concurrent actor is IN the rebuild lane

After this record was banked, further concurrent activity was OBSERVED
(no interference, reads only):

- The promoted file changed AGAIN: now 31,195 bytes (draft 31,248; my
  record's snapshot of 31,283/mtime 21:19:02 is superseded) — a further
  fix-shape iteration in flight.
- NEW logs in this pass's own log namespace, NOT created by this pass:
  `tau_flip_build2.log` — a CONCURRENT REBUILD (the concurrent actor's
  ONE second build): **FAILED with the SAME E1** (`atom_gen` 191:36, the
  type mismatch persisted THROUGH the ascription fix recorded above),
  `FLIP_BUILD2_SECONDS = 74.3`, `NO_OLEAN`. And `tau_flip_build3.log` —
  a THIRD build IN FLIGHT at 21:23:03 (log growing).
- Consequently the ONE-build accounting across actors is now: this
  pass's build (failed, 123.0 s) + the concurrent actor's build2 (failed,
  74.3 s) + build3 (in flight). The rebuild lane, its provenance, and the
  build3 verdict are ENTIRELY the main session's; this pass adds no
  build, claims no build3 result, and reiterates: NO axiom audit until an
  olean exists, the tertiary floor stays named-not-fired, the cascade
  stays blocked pending a landed olean, and TETHER_VPVNP_TRANSFER_
  RECORD.md remains unwritten (the main session stamps).
