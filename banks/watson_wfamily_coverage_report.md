# WATSON REPORT — THE COVERAGE-FORM FAMILY LANDED (the window-family induction's second IH, the LAST Lean substrate item closed)

(Execution pass of 2026-12-07 — the directive from the main session: the
coverage-form family, REMAINING_TARGET_WORK.md step 5's remainder. Design docs:
`watson_wfamily_induction.md` (the five-line header), `watson_wfamily_report.md`
(the skeleton), `watson_wfamily_bases_report.md` (the packing family's base),
`watson_wfamily_padslot_report.md` (the valuation-half + the unconditional
covered grid). NO P=NP or P!=NP claim anywhere. Circle.)

---

## 1. WHAT LANDED

**Module**: `LeanReceipts/LeanReceipts/WFamilyCoverage.lean` (467 lines, 37
theorems + 7 defs)
**OLEAN**: `LeanReceipts/.lake/build/lib/lean/LeanReceipts/WFamilyCoverage.olean`
(145,152 bytes, 20:01:44; `lake build LeanReceipts.WFamilyCoverage` → Build
completed successfully, 6473 jobs)
**Logs**: `Temp\opencode\wfcov_py1.log` (the ground truth), `wfcov_1..4.log`
(the four compile iterations: 1 — the namespace/mem_nil class caught
(Block5qBase is `namespace B5Q`; this core has no `List.mem_nil` — the landed
`List.mem_singleton`/`cases` patterns substituted), 2 — two `Option.noConfusion`
elaboration errors (the `simp at h` route), 3 — **0 errors**, 4 — the audited
landing with the inheritance-evidence prints).

**GROUND TRUTH FIRST** (the discipline): `scripts/wfcov_groundtruth.py` (out:
`scripts/wfcov_groundtruth_out.json`; log `wfcov_py1.log`) ran BEFORE the Lean
compiled. Its checks, all CLEAN: (0) the label guard — the engine's values
match the landed kernel facts (`p6_off`, `certLab6`, `p8_off`, `certLab8s2`,
`certLab8s3` — exact); (1) the p8 flip re-measured — `parseLen p8 = none`,
value false at width 8, value TRUE at every padded depth d = 1..12 (the
completion: `¬¬¬va`, satisfiable, consumed 9 — the Q11 mechanism at the
corpus's own cell); (2) the n=6 datum — the cert's five points all decode;
**p6 = 110000 FAILS to decode** (the conj arm is one bit short) and completes
at width 7 to `F ∧ F`, UNSATISFIABLE — value false at every depth d = 1..12
(the padOff3 unsat-completion mechanism); (3) the n=8 certs — all 15 points
of each decode, labels exact; p8 does not decode; (4) the completion form at
every measured depth — `¬¬¬va` for p8 (consumed 9), `F ∧ F` for p6 (consumed 7).

## 2. THE CENSUS'S ARBITRATION READ — WHICH CANDIDATE THE DATA SUPPORTED

The honest gate held exactly as the census banked it: the coverage-form
family's value slot FAILS at the B5Q n=8 bases (the p8 flip, at every d ≥ 1).
The three candidates, decided BY THE DATA:

- **(a) the weakened slot (the F-free-excluded scope) — SUPPORTED, with a
  SHARPENING the census did not yet have.** The weakened slot is PROVED as the
  general form (`covslot_of_ffree`: F-free ⇒ PadSlotAll, pure composition of
  the landed `padslot_pt`). BUT the F-free scope line is NOT the coverage
  family's actual resolution line at the corpus's own cells: **the n=6 datum
  is ALSO not F-free** — p6 is a failed decode whose completion is
  unsatisfiable, so its slot DISCHARGES anyway (by the padOff3
  unsat-completion mechanism — the packing family's s=5 precedent, landed in
  WFamilyPadSlotVal). The correct scope line is **COMPLETION-VALUE, not
  decode-success**: the failed decodes split by the completed formula's
  satisfiability.
- **(c) the banked negative at the n=8 pair — CONFIRMED for that half.** The
  n=8 cells cannot seed padding spines and their value slots are REFUTED —
  not merely conditional-undischarged: `padslot_cov8s2_refuted` /
  `padslot_cov8s3_refuted` are THEOREMS (∃ the point p8 with the one-step
  equality true = false), plus `not_covffree_8s2/83` (the weakened slot's
  scope excludes them — p8's parse is none), plus the flip along both spines
  at every depth ≥ 1 (`covgrid8s2_break`/`covgrid8s3_break`). The census's R3
  fired as designed; the exhibits are kernel-checked, not buried.
- **(b) the collision-kernel mechanism — NOT what the data supports here.**
  Q12's width-2 collision-kernel spine is an alpha(n,s)-candidate mechanism
  (Run 812b's narrowed table), not the coverage family's slot mechanism: the
  landed composition certifies the F-free-conditional slot + the exact
  per-point resolution, and the coverage cells' own certified ∀-form (the
  row-algebra OR-closure, B5QS2Coverage*) is a different mechanism awaiting
  its shape decision. Banked as the negative reading, honestly stated.

## 3. THE MODULE'S INVENTORY (the coverage family's IH/step/capstone, stated)

- **THE DATUMS** (bound, never transcribed — the bases stay owned by the
  landed Block5qBase): `covBase6 = cert6s2 ++ [p6]` (the (6,2) and (6,3)
  windows share it), `covBase8s2 = cert8s2 ++ [p8]`, `covBase8s3 = cert8s3 ++
  [p8]`; the generator's form `genWinCov6/82/83` (the (6+d, 2)/(6+d, 3) and
  (8+d, 2)/(8+d, 3) cells' datums) with the size invariances (6/16/16 points
  at every depth) and the width carries (6+d / 8+d).
- **THE WEAKENED SLOT (the IH's value-slot form)**: `CovFfree` (the F-free
  scope) + `covslot_of_ffree : CovFfree base → PadSlotAll base` — the
  failed-decode class excluded, exactly the corpus's R3-vindicated scoping.
- **THE STEP (family-shared, named not restated)**: the landed
  `wcert_pad_step`/`kills_pad_step` are generic in the base datum; the
  coverage family's step consumes the SAME one slot. What is family-specific
  is the BASE (none of the four cells is a WCert root — the census's check 1:
  M_raw 2 and 7, mass_ok False, so no kill-spine composes at the coverage
  cells) and the SLOT (the weakened form above).
- **THE (6,2)/(6,3) FILL (discharged, unconditional)**: `cov6cert_dcd` (the
  cert's five points decode — the kernel's own eval, the landed
  `dcd_of_isSome` route) + the p6 mechanism (`cov_p6_none`/`cov_p6_d1_form`:
  the completion to `F ∧ F`, kernel-checked rfl-evals) + `cov_p6_pad_all`
  (value false at EVERY depth, the padOff3_pad_all mirror) ⇒ **`padslot_cov6`:
  PadSlotAll covBase6** + `covgrid6` (the all-depths value grid at the shared
  n=6 spine).
- **THE (8,2)/(8,3) EXHIBITS (the counterexample bank)**: `cov_p8_none`/
  `cov_p8_d1_form` (the completion to `¬¬¬va`, kernel-checked rfl-evals) +
  `cov_p8_flip` (∀ d ≥ 1, the pad-stability substrate carries the depth-1
  completion to all depths) + `cov_p8_base` ⇒ the slot refutations, the
  scope-failure theorems, and the spine-flip exhibits.
- **THE DICHOTOMY (the finding's formal core)**: `cov_flip_dichotomy` —
  unsat-completion keeps the value (p6: `F ∧ F`, false at every depth);
  sat-completion flips it (p8: `¬¬¬va`, true at every depth ≥ 1). Both
  entering points are failed decodes; the completion-value decides.
- **THE CAPSTONE**: `covered_grid_coverage_conditional` — the coverage
  family's grid (the three datums' PadSlotAll slots) conditional on the
  weakened slot's per-datum scope — THE DUAL of the packing family's
  unconditional landing — plus `covered_grid_coverage_resolution` (the
  capstone's honest outcome at the corpus's own cells: the n=6 arm
  DISCHARGED, the n=8 arms' conditions and slots REFUTED) and
  `coverage_packing_asymmetry` (the two families' asymmetry banked as a
  theorem consuming the landed `covered_grid_unconditional`).

## 4. THE AUDIT (the module's own `#print axioms` — 37 new names + 5 evidence prints)

| class | theorems |
|---|---|
| axiom-free / `[propext]` (the pure rfl-eval + membership class) | `cov_p6_none`, `cov_p6_off`, `cov_p6_d1_form`, `cov_p6_d1`, `cov_p6_base`, `cov_p8_none`, `cov_p8_off`, `cov_p8_d1_form`, `cov_p8_d1`, `cov_p8_base`, `cov_p8_mem_82`, `cov_p8_mem_83`, `padslot_cov8s2_refuted`, `padslot_cov8s3_refuted`, `not_covffree_8s2`, `not_covffree_8s3`, `genWinCov6_len`, `genWinCov82_len`, `genWinCov83_len` (19) |
| `[propext, Quot.sound]` (the landed norm class — pure of the choice) | `covslot_of_ffree`, `cov6cert_dcd`, `cov_p6_pad_all`, `padslot_cov6`, `covgrid6`, `cov_p8_flip`, `covgrid8s2_break`, `covgrid8s3_break`, `cov_flip_dichotomy`, `covered_grid_coverage_conditional`, `covered_grid_coverage_resolution` (11) |
| `[propext, Classical.choice, Quot.sound]` (INHERITED, not minted) | `cov6_len`, `cov82_len`, `cov83_len`, `genWinCov6/82/83_width`, `coverage_packing_asymmetry` (7) |

**NO sorryAx anywhere. ZERO kernel decides in this module** (the exhibits are
closed-term `rfl` evals over ≤ 9-bit strings — the landed padOff3/Q11
mechanism; the grep of the module's text confirms no `decide`/`sorry`/`admit`
outside docstrings). **NO new Classical.choice** — the evidence is IN the
audit: the module prints the LANDED lemmas' own profiles, and they split
exactly on the seam — `B5Q.p6_len`/`B5Q.p8_len` are axiom-free;
`B5Q.cert6s2_len`/`cert8s2_len`/`cert8s3_len` carry the landed
beq_iff_eq-classical elaboration (the banked elaboration lesson,
wfb_probe1.log) — so this module's length lemmas and the asymmetry theorem
(consuming the landed `covered_grid_unconditional`, whose own profile carries
the scan-side choice, the corpus's NAMED LEGITIMATE DEPENDENCY, run 694)
inherit it and nothing else does. Every VALUE-side theorem — the flip
exhibits, the fills, the capstones, the dichotomy — is pure of the choice.

## 5. THE HONEST BOUNDARY (stated, not blurred)

1. **The conditional landing is NEVER a discharge at the refuted cells.** The
   (8,2)/(8,3) cells' conditions are FALSE (proved) and their slots are
   REFUTED (proved) — the coverage family's grid is covered at the n=6 pair
   and banked-negative at the n=8 pair. The obstruction is formalized: Q11's
   mechanism at the corpus's own cell, kernel-checked (`cov_p8_d1_form` is a
   rfl-eval; the mechanism's landed precedent `width_flip_1011001001` is the
   import of record).
2. **The packing family's unconditional capstone remains the stronger
   receipt.** `covered_grid_unconditional` (the four spines' kills at every
   depth, no hypotheses) is not weakened by this landing; the coverage
   family's landing is slot-only (no kill-spine composes at the coverage
   cells — none is a WCert root), and HALF its cells are refuted.
3. **The row-algebra ∀-form is untouched.** The B5Q windows' own certified
   form (the census-class OR-closure coverage, B5QS2Coverage*) awaits its
   shape decision; this module lands the VALUE-SLOT half of the coverage
   family's IH and the obstruction exhibits — the padding-lift reading only.
4. **The sharpening is a finding, not a repair**: the coverage family's
   correct scope line is COMPLETION-VALUE (the dichotomy theorem) — the
   F-free scope is the general conditional form, but the corpus's own n=6
   cells discharge WITHOUT being F-free (the unsat-completion mechanism), and
   the n=8 cells fail WITH a named, persistent, kernel-checked flip.

## 6. THE DISCIPLINES (checked)

- Ground truth FIRST: `scripts/wfcov_groundtruth.py` ran and was banked
  (JSON + log) before the Lean compiled; the label guard CLEAN against the
  landed kernel facts; the flip re-measured before the exhibit theorems.
- Cite, never re-state: the datums are bound (`covBase*`), never copied; the
  landed lemmas consumed are grep-verified in LANDED modules (`PadSlotAll`/
  `genWindow`/`padFamD_width`/`genWindow_length` in WFamilyDefs;
  `satOfBits_pad_succ`/`padslot_pt` in WFamilyPadSlotVal; `dcd_of_isSome` in
  WFamilyPadSlotProbe; `cert6s2`/`p6`/`cert8s2`/`cert8s3`/`p8` + the len
  lemmas in Block5qBase; `covered_grid_unconditional` in WFamilyPadSlotVal).
- Imports first; maxRecDepth 5000000 + maxHeartbeats 100000000; diagnostics-
  first (4 compile iterations, each log read via Python decode); the landing
  verified BY THE OLEAN (145,152 bytes; Build completed successfully, 6473
  jobs); the axiom audit on every headline.
- Serial: exactly ONE new lean in this pass (the two-lean budget respected);
  no kills; no PowerShell patches (the edits were tool edits; the logs
  Python-decoded); the new file written fresh (BOM-free UTF-8).
- Name-collision guard: the `cov*`/`CovFfree`/`genWinCov*`/
  `covered_grid_coverage_*`/`coverage_packing_*` names grep-verified FRESH
  before the first compile (no WFamilyCoverage* collision).
- Unique logs: `Temp\opencode\wfcov_py1.log`, `wfcov_1..4.log`. The Python
  ground truth: `scripts/wfcov_groundtruth_out.json`.
- TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
- NO P=NP OR P!=NP CLAIM anywhere in the artifacts or this report. The
  receipt is about the toy's own windows — the filters remain filters; the
  kernel is the arbiter. Circle.

## 7. WHAT REMAINS (the window-family thread, updated)

- ~~WFamilyBases.lean's four root instances~~ **LANDED (Run 817).**
- ~~The valuation-half + the unconditional covered grid~~ **LANDED (Run 820).**
- ~~The coverage-form family~~ **LANDED (this pass) — the slot half
  unconditional at the n=6 pair, refuted-and-banked at the n=8 pair, the
  conditional capstone + the exhibits + the dichotomy theorems.**
- REMAINING_TARGET_WORK.md step 5's remainder: **CLOSED** — the last two Lean
  substrate items (the bases' roots and the coverage family) are both landed;
  the remaining staged rungs (the (n,s)-indexed wrapper with the literal
  `genWindow n s` form; the row-algebra ∀-form's own shape decision) are
  instantiation/extension work, not substrate.

## 8. THE ONE-LINE VERDICT

The coverage-form family's induction statement is now a THEOREM SET, honestly
two-sided: the weakened slot proved in general (F-free ⇒ PadSlotAll), the
n=6 pair's slot discharged unconditionally (by unsat-completion — the corpus's
own n=6 cells are NOT F-free, the sharpened finding), the n=8 pair's slots
REFUTED by the kernel-checked persistent flip (Q11's mechanism at the
corpus's own cell) — the conditional capstone is the dual of the packing
family's unconditional landing, and the two families' asymmetry is banked as
a theorem consuming both landed capstones.

NO P=NP OR P!=NP CLAIM. Circle.
