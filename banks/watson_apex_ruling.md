# WATSON APEX RULING — the three rungs' artifacts, headers, and staging decisions

(WATSON recursive-design pass, 2026-12-06. Derived from the record's own runs and figures,
the four HTML artifacts, and watson_terminal_ruling.md's rung classifications. Read-only on the
record; the deliverable is staged Lean work. No P=NP or P!=NP claim is made anywhere here —
this rules on what each rung's artifact IS per the record's own protocol, and stages exactly
what is stageable today on the landed modules. The A->Boolean crossing stays PARKED; what is
staged for it is the record's own named work-items (runs 240-243), not an un-parking.)

THE TEN MOVES, applied: for each rung the FIRST decisive lean run is named and staged exactly
(run 245's discipline: the method derives, the rungs decide). The prior cases are the 13
certified ladder rungs' shapes (Solution.lean's receipt7/8/10/10w/general, Rung2-6's
receipt_rung2..5 + receipt_collapse8, Rung12w/Rung12Assembly's receipt_scan_rung12w +
no_correct_12_dnf) — recognised before comparing, never re-derived. Every residual is stated
in effect terms with the mechanism whose closure predicts it. Words carry models: each premise
is written as an ordinary bound term (Fig 5:65-66), not a preference. Unbundled before
choosing: each rung's artifact is separated from its neighbors'. Keep the order: rung (a)'s
engine serves (b)'s correspondence; (c)'s substrate consumes (a)+(b)'s vocabulary but claims
nothing.

---

## RUNG (a) — the toy ladder's UniformLadder apex (watson ruling rung 7, class (b))

### The artifact's exact spec, per the record

The apex claim is STATED in Lean (Statement.lean, line 350, `UniformLadder`), claimed with
sorry in Challenge.lean (line 42), and specified by runs 193/194 (lines 11270-11303): "for
every budget s there exist a size n and a certificate subset of at most 2(s+1) points such
that no s-term DNF is correct on it. The apex claim of the ladder program — the general-s
step's toy form, with the printability content in the size bound." Its proof-obligations
decompose by stratum (run 199, lines 11426-11430, Move-3's four obligations): (i) the
Stratum-I recursion-proof, (ii) the transition's characterization, (iii) the Stratum-II
redistribution rule, (iv) the strata-union assembly. GUESS 4 (run 200, lines 11458-11463) is
the SHAPE-guess: the proof decomposes as the strata-union — a priced filter, not a verdict.

### DECIDES / HOURS / PRIOR CASE / ANALOGUE / LIMIT

- **DECIDES**: one lean run decides the apex's REDUCTION: `ApexPacking.kills` + the two
  instance-theorems (`packing_instance`, `trackinvb_instance`) + the strata-union assembly
  (`uniformladder_of_union`) — if they land, UniformLadder is reduced EXACTLY to the per-s
  instance family (`ApexRemaining`), and the strata recursions become the only remaining
  content. If any piece fails to land, the reduction's shape (GUESS 4) is falsified at that
  piece, which is a bankable negative about the decomposition. Either outcome changes the act
  (the next staging targets the surviving obligation vs re-deriving the decomposition), so
  the run carries value.
- **HOURS**: the packing engine is hours-scale, not weeks-scale — it is the landed
  Rung12Assembly kit (foldl-arithmetic, union-bound, load-bound, mass contradiction) with
  the concrete n=10 data abstracted out. Every lemma mirrors a landed proof. No new
  mathematics is claimed; the strata recursions (the genuinely open content) are NOT staged
  as proofs — they are bound as `Stratum1Step`/`Stratum2Step`/`StratumTransition` terms.
- **PRIOR CASE**: the 13 certified rungs. Rungs s=1..5 at n=8 (receipt_rung2..5): each is a
  dual-certificate mass argument (mutually OFF-separated ON points, integral weights, mass
  s+1 > s, per-instance pigeonhole). s=12 at n=10 (receipt_scan_rung12w + no_correct_12_dnf):
  the FIRST weighted certificate (dyadic 0/1/2 weights scaled by 2, 18 ON points carrying 25,
  33 OFF points, 32-chunk complete scan over 3^10 patterns, 12·2 = 24 < 25). The engine
  below is exactly no_correct_12_dnf with the data abstracted.
- **ANALOGUE**: the strata-union is the spine's strata model one level down (run 199's own
  framing: "the same relationship the spine's strata bore to its recursive determination").
  The transition's characterization is CensusBoundary's shape (run 719): a boundary term
  stated on the family's own members, dichotomous, with the middle named.
- **LIMIT**: the engine proves NOTHING about the strata recursions; `PackingCert` at s is a
  hypothesis-complete obligation, not an instance. The s=12 datum does NOT meet the 2(s+1)
  size bound (51 points vs 26) — that is the record's residual (i) (run 194, line 11299),
  now a THEOREM-shaped gap (`wcert_instance_s12` names it). No claim crosses from the toy to
  the Boolean; the granularity law holds (per-s instance-level, never the class).

### The staging decision (what was staged today)

| File | Content | Status |
|---|---|---|
| LeanReceipts/ApexPacking.lean | `loadG`/`coveredG`/`wtSumG`; the foldl kit generalized (`foldl_zero_of_pointwise`, `covered_split_gen`, `coveredG_le_sum`, `map_loadG_le`, `coveredG_eq_wtSum`, `loadG_zero_of_len`); THE GENERAL-S MASS CONTRADICTION `no_correctG`; `kills`; `PackingCert`/`WCert`; `packing_instance`/`wcert_instance`; the assemblies `uniformladder_of_packing`/`uniformladder_of_wcert` | STAGED, all proofs written against the landed kit |
| LeanReceipts/ApexInstances.lean | `apex_base_s1` (the s=1 instance, PROVED from landed receipt_general + the sat_a3_pt1 computation); `wcert_instance_s12` (the s=12 mass-only instance, PROVED from landed no_correct_12_dnf, with the size residual named); `TrackInvB` + `trackinvb_instance` + `uniformladder_of_trackinvb`; `Stratum1Step`/`Stratum2Step`/`StratumTransition` (obligations (i)-(iii) as bound terms); `uniformladder_of_union` + `ApexRemaining` (obligation (iv), the strata-union) | STAGED |

**The FIRST decisive lean run** (if only one slot is spent on this rung):
`lake build LeanReceipts.ApexInstances` — it compiles the engine transitively and lands the
base instance, the s=12 datum-lift, and the strata-union in one artifact. (RUN AND LANDED —
see the run-results section below.)

**The chunking plan up front** (for the heavy work this campaign implies, NOT staged as
compiles today): any future per-s packing certificate whose scan is a kernel-eval (the
Rung12w pattern) must be chunked as 2^k-pattern chunks of ≤ 40 heavy declarations per file
(kernel_lessons §2's envelope), data modules first, flat composition at the top (§3), each
chunk its own module/olean (the run-291 restructure). The general-s engine needs NO such
chunking — it is proof-light; the chunking burden belongs to the per-s instances.

**Residual, in effect terms**: what the current cover cannot say is the per-s certificate
family. The mechanism whose closure predicts it: the Stratum-I +1-growth (obligation (i),
with the landed `sep_extend` as its atom) up to the transition, and the Stratum-II
thickness-rule (obligation (iii)) past it; the transition's position curve (GUESS 1's
depth(n) = 3n-19, two points verified, two windows measured, runs 199-244) is the filter on
where the first mechanism's closure must hand over to the second.

---

## RUNG (b) — the four open Targets (watson ruling rung 8, class (b), frontier)

### The artifact's exact spec, per the record

Lines 1235-1236 name them: E-hard subexp function, EF not p-bounded, feasible antichecker,
adaptive ell-gap reduction. Run 119 (lines 6592-6598) prices them jointly: "the four Targets
jointly request ONE ordinary term — an explicit NP-verifiable set A over SAT truth tables
output by an S1_2-proved polynomial-time generator, with adaptive ell-gap realized and EF
bridge discharged. hardness -> antichecker is proved; antichecker -> explicit A and A ->
Boolean separation are requested, not delivered." The premises are conditional and OUTSIDE
the circle (the record's L2 coverage note); they are discharged only by the minted term's
pieces. The record stages NO builder for the minted term (rung 8 of the watson ruling).

### DECIDES / HOURS / PRIOR CASE / ANALOGUE / LIMIT

- **DECIDES**: one lean run decides the CORRESPONDENCE — that the premise's toy form has
  CERTIFIED instances (s=1 general-k branch from receipt_general; (n=8, s=2) from
  receipt_rung2; (n=10, s=12) from no_correct_12_dnf) while the Target proper (the explicit,
  S1_2-generator-qualified family) has none staged. If the correspondence lands, the
  underivable-vs-unreachable split gains its premise-side instance: the missing piece is the
  generator's explicitness, which is underivable from today's closure — the same discipline
  run 692 applied to U_CERT. If it fails to land, the correspondence-claim is wrong and the
  premise's certified-branch inventory shrinks — either way the next act changes (mint the
  generator vs re-inventory).
- **HOURS**: the premise defs are hours-scale (bound terms over the landed vocabulary); the
  three correspondence theorems are one-liners over landed receipts. The DISCHARGE of any
  premise is NOT hours-scale and is NOT staged — it is the minted term, the record's own
  named frontier.
- **PRIOR CASE**: the rung receipts ARE the certified branches (the same shapes rung (a)'s
  PRIOR CASE cites). The correspondence is a re-labelling of landed theorems into the
  premise's vocabulary — the recognise-before-compare move applied to the frontier.
- **ANALOGUE**: run 692's three-way split (unreachable-at-budget / underivable / falsifier)
  transposed to the premises; scan_universal_statement.html's binding discipline (the
  statement binds, the residual is the measurement).
- **LIMIT**: no premise is discharged, assumed, or priced empty. PremiseEF and
  PremiseEllGap carry ABSTRACT parameters (the proof relation, the size measure, the
  sampler objects) — inventing a concrete EF or sampler inside Lean would be an unrequested
  mint; the abstract form is the honest bound term. No P vs NP-shaped consequence is
  derivable from these defs (they are ∃/∀-shaped name-plates with the certified branches
  attached).

### The staging decision

File: **LeanReceipts/PremiseTerms.lean** — `AnticheckerAt`; the four Targets as bound terms:
`PremiseAntichecker` (the antichecker family; the minted term's remaining qualifiers named in
its docstring: explicit, NP-verifiable, S1_2-proved generator), `PremiseEHard` (over the
Layer-3 `LCirc` instrument: `EComputable` + `SubexpHardFor`), `PremiseEF` (parameterized over
ProofObj/Prv/Sz), `PremiseEllGap` (parameterized over the sampler objects); the PROVED
correspondence: `premise_antichecker_general_1`, `premise_antichecker_window_2`,
`premise_antichecker_window_12`, and the ledger `premise_status_antichecker`.

**The FIRST decisive lean run**: `lake build LeanReceipts.PremiseTerms` (compiles
CircuitSubstrate transitively; the correspondence ledger is its artifact). (RUN AND
LANDED — see the run-results section below.)

**Residual, in effect terms**: what the cover cannot say is the explicit generator — every
premise reduces to it (the record's own one-term claim, run 119). The mechanism whose
closure predicts the residual's closure: the minted term's construction (bounded-arithmetic
witness extraction + the direct antichecker rooms of run 120) — which the record names and
stages nowhere; this campaign stages its NAME and its certified branches, not its builder.

---

## RUNG (c) — the A→Boolean crossing (watson ruling rung 9, class (c), PARKED)

### The artifact's exact spec, per the record

The crossing is the record's parked honest gap: the minted term (run 119/120's explicit
NP-verifiable antichecker set A over SAT truth tables, the S1_2-proved generator, the
adaptive ell-gap realized, the EF bridge discharged) terminating in an A→Boolean-separation
theorem — "requested, not delivered" (lines 6596-6597; runs 112/113: "no operator found
crosses to Boolean P vs NP unconditionally"). The watson ruling classifies it (c): "the
record prices this rung at the frontier and stages NO instrument for it." THE DISCIPLINE:
this pass does NOT un-park it by fiat. What the record DOES create for the Layer-3 side —
runs 240-243's three work-items — is the instrument-adjacent work the record says exists and
was never staged: (a) the circuit instrument's constraints-catalog (run 243a), (b) the
restriction-argument survey (run 243b), (c) the song's substrate-free statement (run 243c).

### DECIDES / HOURS / PRIOR CASE / ANALOGUE / LIMIT

- **DECIDES**: one lean run decides the SUBSTRATE'S VOCABULARY EXISTENCE — that the Layer-3
  instrument has a Lean model (`LCirc` + eval/size/depth + `SatNCirc`), that the DNF
  instrument embeds in it EXACTLY (`l3dnf_embedding`, proved), and that the song's
  substrate-free statement has a DNF-substrate instance (`resists_dnf_s2`, proved from
  receipt_rung2). If it lands, the transcription-lemmas' target exists as checked Lean
  objects and the next Layer-3 work (the survey's transcriptions) has a well-typed shape.
  If the embedding fails, the catalog's DNF entry is wrong at the toy level — a bankable
  negative that corrects the catalog BEFORE any Layer-3 pattern-hunting spends on it.
  NOTHING about the crossing itself is decided by this run — the crossing stays parked.
- **HOURS**: the defs and two small proofs are hours-scale. The L3Resistance statement is a
  def (no instance claimed). The survey (work-item b) is a RECORD work-item; its Lean
  binding is the target-shape only.
- **PRIOR CASE**: the DNF/certificate instruments' own constraint-catalog entries (run 242:
  the DNF instrument flat, two-layer, no reuse; the certificate instrument's cover-geometry
  constraint) — the circuit instrument's catalog entry is written to the same sheet. The
  probe files (B5QProbeW3*, landed) are the width-boundary prior case for what a
  fragment-level probe's banking looks like.
- **ANALOGUE**: run 242's instrument-constraints frame — the song transcribed per
  instrument; the substrate-invariance conjecture (run 241) makes the transcription
  well-defined (structure invariant, size scaling substrate-dependent).
- **LIMIT**: no circuit lower bound, no natural-proof barrier analysis, and NO
  separation claim is staged. `L3Resistance` is a statement-shape whose instances would BE
  the Layer-3 lower bounds — it has none. The honest caveat is run 240's: the method
  transfers, the data-source changes character. The crossing's terminal condition is
  unchanged and unmet (run 210: "THE TERMINATION-CONDITION IS NOT MET").

### The staging decision

| File | Content | Status |
|---|---|---|
| LeanReceipts/CircuitSubstrate.lean | `LCirc`, `l3Eval`/`l3Size`/`l3Depth`/`l3Arity2` (work-item a's catalog); `l3LitAt`+`l3LitAt_eval` (PROVED), `l3TermAt`/`l3Term`/`l3DNF`; `SatNCirc`; `L3DNFEmbedding` (bound term); `L3Resistance` (the parked statement-shape, no instance); `L3RestrictionSurvey` (work-item b's binding); `ResistsRep`/`TrackInvRep` (work-item c's substrate-free song); `resists_dnf_s2` (PROVED, the DNF transcription instance) | STAGED |
| LeanReceipts/CircuitSubstrateEmbed.lean | `termSatAt` + `termSatAt_shift` + `termSatAt_eq_termSat` + `l3TermAt_eval` + `l3Term_eval` + `l3DNF_eval` → `l3dnf_embedding` discharges `L3DNFEmbedding` | STAGED, all proofs written |

**The FIRST decisive lean run** (and the campaign's smallest probe): `lake build
LeanReceipts.CircuitSubstrateEmbed` — it compiles the substrate transitively and lands the
embedding chain. (RUN AND LANDED — see the run-results section below.)

**Residual, in effect terms**: what the catalog cannot yet say is the DAG-accounting (shared
size vs tree size) and any circuit-resistance instance — the cover cannot say Layer-3
numbers at all. The mechanism whose closure predicts the residual's closure: the
restriction-argument survey's transcriptions (the record's own work-item), which produce the
song-signature instances; the crossing itself predicts nothing here — it is parked.

---

## THE DECIDE-COST MAP (all five staged files)

| File | Imports (chain) | Kernel decides | Proof mass | Est. build | Chunking plan |
|---|---|---|---|---|---|
| ApexPacking.lean | Statement + Rung12Assembly (→ Rung12w + 8 chunks + Statement) | none | ~15 small inductions/omega mirroring landed proofs | minutes | none needed |
| ApexInstances.lean | ApexPacking + Solution | 2 rfl-evaluated List.all's over concrete certs (A5: 5 pts; A12w: 51 pts — the landed on12_sat pattern) + one parse-simp chain (the sat_a3_pt1 simp set) | small | minutes | none needed |
| CircuitSubstrate.lean | Statement + Rung2 | none | 2 small proofs (l3LitAt_eval, resists_dnf_s2) | minutes | none needed |
| CircuitSubstrateEmbed.lean | CircuitSubstrate | none | 4 small inductions; getD/drop steps via simp defaults (no named core lemmas) | minutes | none needed |
| PremiseTerms.lean | Statement + CircuitSubstrate + Solution + Rung2 + Rung12Assembly | none | 3 one-liners over landed receipts + small case splits | minutes | none needed |

All five are proof-light; the heavy decides of this lineage live in the LANDED receipts they
import. If a future per-s packing certificate needs a kernel scan, use the chunking plan
under rung (a) above.

## THE MUST-RUN LIST — RUN RESULTS (2026-12-06, same session)

All five staged modules LANDED (olean existence + fresh timestamps, never exit codes;
logs apex_csembed_probe.log, apex_csub_probe2.log, apex_probe3.log, apex_probe4.log,
apex_probe5.log, apex_axcheck.log — unique names, one writer each):

1. `lake build LeanReceipts.CircuitSubstrateEmbed` — **LANDED** (944 ms elaboration after
   olean loads; 9 jobs). CircuitSubstrate landed with it.
2. `lake build LeanReceipts.ApexInstances` — **LANDED** (997 ms; compiles ApexPacking
   transitively). The apex reduction + base instance + s=12 datum-lift + strata-union are
   kernel-certified.
3. `lake build LeanReceipts.PremiseTerms` — **LANDED** (1.6 s). The premise correspondence
   ledger is kernel-certified.
4. `lake build LeanReceipts.ApexPacking` — **LANDED** (implicitly via 2).
5. The axiom audit (scripts/PrintAxiomsApex.lean, `lake env lean`) — **PASSED, all 18 heavy
   names inside the certified norm**: propext-only: trackinvb_instance, l3LitAt_eval,
   l3TermAt_eval; [propext, Quot.sound]: the packing engine (no_correctG, kills,
   packing_instance, wcert_instance, uniformladder_of_packing, uniformladder_of_union),
   apex_base_s1, premise_antichecker_general_1, termSatAt_eq_termSat, l3DNF_eval,
   l3dnf_embedding; [propext, Classical.choice, Quot.sound]: wcert_instance_s12,
   premise_antichecker_window_2, premise_antichecker_window_12, resists_dnf_s2 (the
   Classical spends are the by-contradiction routes; the tables stay propext-pure).

Probe lessons banked (for the next session's generator discipline):
- Lean 4.36's `List.getD` normalizes to the `(l[i]?).getD d` option form — write defs and
  hypotheses in THAT syntactic form or simp/hypothesis-matching splits (apex_csub_probe2).
- `by_contra` is Mathlib-only in 4.36; core-safe contradiction is
  `Classical.byContradiction` (apex_csembed_probe).
- `simp` normalizes concrete `List.replicate 1 false`-style points to literal lists — state
  per-instance side lemmas (h0/hsat) in the literal form the goal will carry (apex_probe4).
- `&&` binds tighter than `=`: parenthesize compound `show` patterns, or avoid `show` by
  unfolding via `simp only [def]` + `rw` (apex_probe4/probe5).

## THE HONEST-RECORD CHECK

No claim is made or implied: the apex is REDUCED, not proved; the premises are NAMED with
certified branches, not discharged; the crossing is PARKED and its Layer-3 work-items are
staged as skeleton, not instrument-results. The filters-are-never-verdicts law holds (the
strata guesses and the depth-curve are cited as filters). The granularity law holds (every
staged theorem is instance- or window-level; `ApexRemaining` is the named universal). No
sorry, no admit, no new axiom beyond the certified norm's Classical.choice spends. The
record (TETHER_VPVNP_TRANSFER_RECORD.md) was not written to.

Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
