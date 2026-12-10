# Q54 — THE AUTOMATED INSTANCE-LANDING PIPELINE (the verification layer's scaling infrastructure)

Written 2026-12-08. Subagent pass, Python + Lean (the pilot build; serial lake
invocations). Executing Q54 as posed: can the pipeline from Python ground truth
-> Lean instance -> kernel check be automated PER WINDOW, so the growing
verifications run continuously as the construction scales? This file does NOT
stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO P=NP OR
P!=NP CLAIM anywhere — the pipeline is about the TOY's verification
infrastructure; the filters remain filters.

Bank list: `LeanReceipts/LeanReceipts/Q54PipelineBase.lean` (NEW, LANDED — the
window-invariant instance layer), `scripts/q54_pipeline.py` (NEW — the emitter),
`LeanReceipts/LeanReceipts/Q54PipelineN8.lean` + `Q54PipelineN8Check.lean`
(GENERATED, LANDED), `LeanReceipts/LeanReceipts/Q54PipelineN12.lean` +
`Q54PipelineN12Check.lean` (GENERATED, LANDED — the novel-window test, zero
edits), `LeanReceipts/Q54PipelineAxN8.lean` + `Q54PipelineAxN12.lean` (the axiom
audit drivers), `q54_pipeline_n8_manifest.json` + `q54_pipeline_n12_manifest.json`,
logs `Temp\opencode\q54_pipeline_*.log` (7 logs).

---

## The header

```
DECIDES:     YES, with the manual residue named and priced — the
             Python-ground-truth -> Lean-instance -> kernel-check pipeline is
             automated per window, and the PILOT IS BUILT AND RUN at TWO
             windows with ZERO manual staging: the banked Run-883 curve data
             (q35_curve_out.json lane1, frozen) + the banked instrument
             (wf_v3_attempt.py imported verbatim) -> the emitter re-checks
             every datum fresh -> the generated .lean instance module (pure
             numeric bindings + decide-checks) -> the generated check module ->
             `lake build` green -> the axiom audit at the certified norm
             [propext, Classical.choice, Quot.sound]. The judgment calls that
             were manual in the toy landing are ALL automated by named rules
             EXCEPT the supply side (which window/carrier to verify at all) —
             that residue is Run 883's open supply line, upstream of the
             pipeline, and is priced below. THE SUBSTITUTION VERDICT: the
             family-agnostic lemma makes the per-window Lean work PURELY
             instance-substitution — the entire lemma layer + the entire
             generic instance layer are WINDOW-INVARIANT (paid once, landed,
             never re-keyed); the per-window generated file is pure witness
             data + kernel decide-checks + ONE consumption-theorem application.
             THE SCALING LAW: ~0.04 s Python + ~36-41 s Lean build per window
             (measured at n = 8 and n = 12); the verification layer scales at
             the construction's cadence with seconds of slack per window.
HOURS:       this pass ~3 (the audit reads + the base module + the emitter +
             two pilot builds + the axiom audits; no manual staging steps —
             the emitter emitted both windows from the same script unchanged).
PRIOR CASE:  Run 874b (the family-agnostic covering lemma LANDED —
             pigeon_finset_family -> minhit -> no_correct_family, the toy
             instance, classification_main, the audit precedent); Run 873b
             (the Attempt-3 packing: the stage-1 form, the 340/340 coverage,
             wf_attempt3_out.json's new_form_gammas — the toy landing's source
             data); Run 857 (the scale-chain precedent: per-window Lean
             receipts built from banked generators by reusing the landed
             generator verbatim — the pipeline's ancestor); Run 883 / Q35
             (the supply curve EXACT at all 12 widths — the banked k-carriers
             the pipeline consumes); Run 877/Q34 (the keying-invariant
             hypergraph — why one packing serves both demand keyings);
             covlem_ground_truth.py (Run 874b's 14-check Python ground truth —
             the certified norm the emitter extends); Runs 872d/872e (the
             carrier provenance, the plant); Run 875b (the discharge: the
             independence/budget leaf is a FORALL-THEOREM paid once — this
             pipeline is that verdict made executable).
ANALOGUE:    the compiled-receipt tradition (Run 857's ReceiptTau14/16 built
             from the landed generator; the emit_* scripts' ground-truth-first
             norm) — but where those landed ONE hand-designed receipt per
             window family, this pipeline lands ANY window's instance from the
             frozen supply data with a single unchanged script: the receipt
             compiler, not the receipt.
LIMIT:       toy scale (n <= 17; every carrier is the decode algebra's own
             string through the banked f); the pipeline automates the
             VERIFICATION landing, not the SUPPLY line — whether a window's
             carrier can host a demand stays exactly what Run 883 measured
             (the deficits are untouched; the declared 2s+1 demand remains
             unmet at every corpus window — no P!=NP reading of the instances);
             the packing rule consumes the banked minimal masks (the frozen
             profile) and its exact maximality stage inherits the curve
             registration's caps; the budget emitted is k-1 (the covering
             kills |wit| <= k-1 — the sharp keying's size+1 budget at the
             meet cells); the pipeline has been demonstrated at 2 of the 12
             widths (the two with exact banked supply the question named) —
             the other 10 widths' data is the same frozen format, and the
             script is width-agnostic, but a 12-width sweep is not banked here.
```

---

## §1 (a) THE AUDIT: the toy landing's staging, MECHANICAL vs JUDGMENT

Sources read: `scripts/covlem_ground_truth.py` (the 14-check ground truth, ALL
PASSED before the landing), `wf_attempt3_out.json` (the instrument's
`new_form_gammas`, the (0,0) record: z + 9 gamma strings), `CoveringLemma.lean`
§3 (the landed instance), the record's Runs 872d/873b/874b entries, the covlem
logs. Classification per staging step:

| # | Staging step | Class | The named choice / the rule |
|---|---|---|---|
| 1 | Carrier selection (the (0,0) C3b minimum carrier 1011100111010011) | JUDGMENT (upstream) | The campaign chose WHICH carrier hosts the toy instance (Runs 872d/873b). AUTOMATABLE BY RULE for new windows: take the window's banked k-carrier from the frozen curve data (Run 883's exact per-window attainment). The emitter implements exactly this rule. |
| 2 | Packing extraction (the 9 gammas) | MECHANICAL | Read `new_form_gammas`' strings verbatim — `covlem_ground_truth.py`'s PACK_STRS is byte-identical to the JSON's gamma list; nothing was recomputed or re-chosen. |
| 3 | Difference-set derivation + the DOC-SLIP adjudication | MECHANICAL + one named JUDGMENT | The sets are mechanically re-derived from the strings (z XOR gamma; ground-truth check 1-2). The doc table's {4},{5} vs the landed {5},{6} was a JUDGMENT call — named, adjudicated ONCE by the standing rule "the instrument's strings and the JSON are authoritative over the document's table" (the banked datum). Now a rule, not a residue. |
| 4 | The label currency (f(z)=1, f(y_j)=0) | MECHANICAL | The ground truth re-derives the labels with its OWN parse/eval (an independent reimplementation — the certified norm, a standing rule); Lean re-derives by decide/simp (`toyZ_label`, `gamma_label`). No choice was made. |
| 5 | The structural checks (nonempty, pairwise disjoint, the 6+3 form) | MECHANICAL | Ground-truth checks 5-7; Lean `decide`. |
| 6 | The budget (s = 8, the cube class ≤ 8 fixed positions) | JUDGMENT (upstream) | The banked registration's keying. AUTOMATABLE BY RULE per window: the banked s regime from the curve registration; the emitter emits budget = k-1 (the covering's kill line, the sharp keying's size+1 budget at the meet cells). |
| 7 | The enumeration count 39,203 (`toyFam_card`) | MECHANICAL | The sum of binomials, kernel-verified. NOTE: this is the step the lemma layer RETIRES — the pipeline never re-keys it (no per-window enumeration exists at all). |
| 8 | The min-hit ≥ 9 enumeration-agreement check | MECHANICAL | The exhaustive Python scan (check 9). In Lean REPLACED by `toy_instance` via `minhit` — the lemma layer's whole point. |
| 9 | The tight witness {0,1,3,5,6,8,10,11,13} | JUDGMENT (manual residue in the toy) | The witness is a free choice among k-element transversals — EVIDENCE it was manual: the Python layer and the Lean layer picked DIFFERENT valid witnesses (Python's hit9 = {0,1,5,6,10,13,3,8,11}; Lean's = {0,1,3,5,6,8,10,11,13}; both hit all 9). AUTOMATED BY RULE: min-per-set (injective by disjointness) — the pilot emits exactly that; only existence is ever consumed downstream, so the choice's identity is immaterial. |
| 10 | The Lean datum transcription (toyZ, gammaOf, toyD as Fin-index matches) | MECHANICAL, but done BY HAND in the toy | The JSON strings -> Lean literals was a byte-level transcription performed manually in CoveringLemma.lean. THE PIPELINE MECHANIZES EXACTLY THIS STEP (the emitter). |
| 11 | The Lean proof architecture (Cert/Cover/CorrectOn/IndepF, the theorem shapes, the fin_cases+simp and omega tactic choices) | JUDGMENT — window-INVARIANT | Design choices made once at the lemma layer (Run 874b). AMORTIZED: paid once in CoveringLemma.lean, never re-keyed. |
| 12 | The L0 discharge (toyCert_L0) | JUDGMENT — now window-INVARIANT | The toy's proof was stated against toyZf (per-instance). The pipeline lifts it to the carrier-generic `Q54Pipeline.pcert_L0` (paid once), removing it from the per-window residue entirely. |

THE AUDIT'S VERDICT: in the toy's process, the per-window MANUAL residue was
steps 1, 6, 9 (three judgment calls) + step 10 (the hand transcription). All
four are automated by named rules in the pipeline. The residue that remains is
UPSTREAM of the pipeline: which window and carrier to verify at all is the
supply line (Run 883's measured curve + its exact-stage caps) — the pipeline
consumes that banked data verbatim and invents nothing.

---

## §2 (b) THE SUBSTITUTION VERDICT: what re-keys per window, what stays

THE VERDICT: YES — the per-window Lean work is PURELY instance-substitution.
Three layers, landed as objects:

**WINDOW-INVARIANT (landed once, NEVER re-keyed):**
- THE LEMMA LAYER — all of `CoveringLemma.lean` (31 theorems):
  `pigeon_finset_family` -> `minhit` -> `no_correct_family`/`no_correct_all`/
  `no_correct_s`, `frac_covering`/`minhit_of_frac`, `plantedCheck` +
  `plantedCheck_nonempty`/`plantedCheck_disj`, `Presentation` +
  `classification_main` + `classification_covers_presentations`,
  `verdict_locality`, the lineage, the S1₂ layer. A new window adds an
  instance file; it never touches this layer.
- THE GENERIC INSTANCE LAYER — `Q54PipelineBase.lean` (NEW, this pass):
  `pdiff`, `pcubeLit`, `pcube`, `pcert` (the toy's cube certifier made
  carrier-generic over `Fin n`), `pcert_verdict_eq`, `plit_refuses`, `pcert_L0`
  (L0 for EVERY carrier at once), and the packaging theorem `no_cube_correct`
  (the toy instance's proof text, made data-free: given ANY carrier, ANY k
  pairwise-disjoint masks, ANY realizing points, k = s+1, it kills every
  ≤ s-set via the family-agnostic `minhit`). Paid once: 18.2 s build.
- THE SEMANTIC MACHINERY — `Statement.lean`'s `satOfBits`/`Lit`/`termSat`
  (the toy's own evaluation; the labels' currency), window-invariant.

**RE-KEYS PER WINDOW (the GENERATED file — pure witness data + decide-checks):**
- the carrier's bits (`carrier : List Bool`, n bits) and `zf`;
- the k packing masks (`masks : Fin k → Finset (Fin n)`) — the difference
  structures;
- the k rejecting points (`gammas`, z XOR mask MSB-first) and `rejOf`;
- the numeric bindings n, k, s (budget = k-1);
- the tight witness set (min-per-set rule);
- the kernel decide-checks of all of the above: `carrier_label`,
  `gamma_labels`, `masks_nonempty`, `masks_disjoint`, `masks_diff` (the
  correspondence), `inst_minhit_tight`, `inst_plantedCheck`;
- the two consumption theorems, each ONE line applying the window-invariant
  layer: `inst_no_member` (pointwise: no cube ≤ s correct on the cover) and
  `inst_family` (the family-agnostic form: ANY finite family Fin m → budget
  cubes, `no_correct_family`'s per-window consumption, zero per-member work).

Nothing else re-keys. In particular the independence discharge re-keys NOT AT
ALL: it is `pcert_L0` (generic) + `masks_diff` (decide) — Run 875b's
"forall-theorem paid once" verdict, made executable.

---

## §3 (c) THE PILOT: BUILT AND RUN, TWO WINDOWS, ZERO MANUAL STAGING

**The pipeline's four stages (all code, all re-runnable):**
1. GROUND TRUTH: `wf.ftab_for(n)` (the banked instrument, imported verbatim)
   re-derives f_n's truth table fresh; the frozen Run-883 lane1 profile supplies
   the k-carrier and its minimal masks; EVERY datum is re-checked fresh (the
   mask's realizing point = z XOR mask, f(realizing) = 0; the packing attains
   the banked nu; disjointness fresh; the tight witness hits all masks).
2. THE PACKING RULE: maximum pairwise-disjoint family among the minimal masks,
   exact descending search, profile order for ties — the one named judgment,
   automated.
3. EMISSION: the generated `.lean` instance + check modules, byte-level Python
   writes, LF, no BOM (verified).
4. THE KERNEL CHECK: `lake +leanprover/lean4:v4.36.0 build` of the generated
   modules; verified by the OLEAN on disk + the axiom audit drivers.

**PILOT WINDOW 1 — n = 8 (the sharp-meet crossing cell, Run 883):** carrier
`10101000` (the banked k-carrier, k(8) = 7 EXACT = the sharp demand s+2 = 7 at
s_top = 5), k = 7 masks (6 singletons {0},{3},{4},{5},{6},{7} + {1,2}),
budget 6 (= size+1 at the meet). Emitter: ALL 17 CHECKS PASSED, 0.021 s.
Build: instance 19.6 s + check 16.7 s. Olean: Q54PipelineN8.olean (984 KB) +
Q54PipelineN8Check.olean — on disk. Axiom audit:
`check_all`/`inst_no_member`/`inst_family` all
[propext, Classical.choice, Quot.sound] — the certified norm, identical to
CoveringLemma's instance footprint.

**PILOT WINDOW 2 — n = 12 (the NOVEL-WINDOW test: the SAME script, zero
edits):** carrier `101010101000` (k(12) = 10 EXACT = the sharp demand s+2 = 10
at the toy regime s = 8), k = 10 masks (8 singletons + {1,2} + {5,6}),
budget 9. Emitter: ALL 20 CHECKS PASSED, 0.037 s. Build: instance 24 s +
check 16.8 s. Oleans on disk (Q54PipelineN12.olean 1.7 MB). Axiom audit: same
certified norm. This is the refuter's test passed: a window the pipeline had
never seen, no manual staging, no edits, green kernel check.

**Zero-sorry/admit/native_decide:** grep-verified over all Q54Pipeline*.lean.

**THE ARTIFACTS (all banked):** the modules above; `scripts/q54_pipeline.py`;
the manifests `q54_pipeline_n{8,12}_manifest.json`; the logs
`Temp\opencode\q54_pipeline_{base_build,n8_emit,n8_build,n8_axioms,n12_emit,
n12_build,n12_axioms}.log`.

---

## §4 THE COST + THE SCALING LAW

Measured (serial lake invocations, the CoveringLemma/Mathlib oleans cached):

| Stage | n = 8 (k=7) | n = 12 (k=10) |
|---|---|---|
| Python ground truth + emission (one script, unchanged) | 0.021 s | 0.037 s |
| Lean: instance module (fresh compile) | 19.6 s | 24 s |
| Lean: check module (fresh compile) | 16.7 s | 16.8 s |
| **TOTAL per window** | **~36 s** | **~41 s** |
| One-time capital: Q54PipelineBase | 18.2 s (paid once, all windows) | — |

**THE SCALING LAW: the verification layer costs ~0.04 s of Python + a Lean
build that grows SHALLOWLY with the window — 36 s -> 41 s from k = 7 to k = 10
— dominated by a FIXED replay floor (the cached dependency graph's ~6,400-job
replay) plus O(k·n) decide/simp work (the k labels, the k·n diff cells, the
k² disjoint pairs).** At the construction's cadence the supply curve is
k(n) ~ 0.9n (Run 883, linear) and the pipeline's per-window cost is
O(k² + k·n) kernel work ≈ O(n²) with a sub-second constant underneath a ~15 s
fixed floor — i.e. **the verification layer scales AT the construction's
cadence with minutes of headroom per window**: every window the construction
reaches (n = 6..17, the frozen curve data's format), the pipeline can land the
same day, at the same script, at under a minute of Lean each. The bottleneck
is NOT the verification — it stays the SUPPLY search (Run 883's exact stages,
the ~1 min census; the pipeline consumes its banked output).

**The honest boundary (the residue, named and priced):** the pipeline
automates the INSTANCE LANDING, not the supply line. Which (window, carrier)
cells are worth landing is Run 883's measured open line — at every corpus
killing window the DECLARED demand 2s+1 stays unmet at every carrier (the
deficits 4 -> 17 -> 45 -> 53 proven growing); the pilots land the SHARP-meet
cells (k = s+2 met exactly at n = 8 and n = 12 at the toy regime), which is
exactly what the banked supply supports. The instances are the verification
layer's receipts at the windows' own supply ceiling — the filters remain
filters, and no P=NP or P!=NP claim of any kind follows.

Circle.
