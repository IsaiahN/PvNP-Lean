# WATSON REPORT — THE VALUATION-HALF LANDED: THE UNCONDITIONAL COVERED GRID

(Execution pass of 2026-12-07 — Q-L3's VALUATION-HALF, the decode-side
substrate that fills the four `PadSlotAll` hypotheses of the window-family
induction's `covered_grid` capstone. The prior session landed the termSat-half
(`termSat_append_one`/`termSat_lift_any`/`dnfVal_lift` in WFamilyDefs); this
pass lands the valuation-half and closes the corpus's PadSlotAll slot for the
s=2..5 packing family at the base widths. Design docs:
`watson_wfamily_induction.md`, `watson_wfamily_report.md`,
`watson_wfamily_bases_report.md`. NO P=NP or P!=NP claim anywhere. Circle.)

---

## 1. WHAT LANDED (two modules — the serial two-lean budget, both audited)

### 1a. `LeanReceipts/LeanReceipts/WFamilyPadSlotProbe.lean` (the substrate probe)

**OLEAN**: `.lake/build/lib/lean/LeanReceipts/WFamilyPadSlotProbe.olean`
(577,168 bytes, 13:35:26). **Logs**: `Temp\opencode\wfps_probe1.log` (7
errors — the in-flight Q5LiftProbe text's bugs, each banked and fixed:
`succ`-identifier, `List.drop_append_of_le` → the core's
`List.drop_append_of_le_length`, the AND-arm omega's missing sub-link (the
`length_drop` EQUALITY, not the ≤), the missing b3-split in the va/vb arms,
the dependent-elimination failure, the fuel-normalization mismatch),
`wfps_probe2.log` (0 errors).

| theorem | axioms |
|---|---|
| `parseLenF_consumed_le` (the successful-parse consumed-length bound) | `[propext, Quot.sound]` |
| **`parseLenF_pad_stable`** (THE SUBSTRATE: the parse of `s` succeeding at `fuel` implies the parse of `s ++ zeros m` at the fuel `fuel + m` returns the SAME `(f, j)`) | `[propext, Quot.sound]` |
| `dcd_of_isSome` (the witness-extraction helper — the kernel's own eval supplies the formula, never hand-transcribed) | `[propext]` (pure) |
| `padOff3_base/_d1/_d2/_d3/_d4`, `padOff3_d4_succ` (the F-class point's kernel evals) | `[propext]` (pure) |

ZERO decides. NO sorryAx. NO Classical.choice. The names are FRESH (the
unlanded in-flight `Q5LiftProbe.lean` carries `parseLenF_pad`/
`parseLenF_fuel_bound` — never compiled, no olean — so this landing cannot
collide with its future landing; the correspondence is in both docstrings).

### 1b. `LeanReceipts/LeanReceipts/WFamilyPadSlotVal.lean` (the valuation-half + the fills)

**OLEAN**: `.lake/build/lib/lean/LeanReceipts/WFamilyPadSlotVal.olean`
(162,472 bytes, 13:39:26; `lake build LeanReceipts.WFamilyPadSlotVal` →
Build completed successfully, 65 jobs — the full transitive chain).
**Logs**: `wfps_val1.log` (2 errors: the `o ∈ []` residue — this core's
`List.Mem` is an inductive, discharged by `cases`; the
`List.replicate_add` name → this core's
`List.replicate_append_replicate`), `wfps_val2.log`, `wfps_val3.log`
(0 errors), `wfps_val4.log` (the audited landing).

| theorem | axioms |
|---|---|
| `parseLen_pad_succ` (the pad-invariance at the `parseLen` level) | `[propext, Quot.sound]` |
| **`satOfBits_pad_succ`** — **THE VALUATION LEMMA**: a successful decode's VALUE is invariant under zero-padding at EVERY depth | `[propext, Quot.sound]` |
| `padslot_pt` (the PadSlotAll point-form) | `[propext, Quot.sound]` |
| `dcd_on2..dcd_on5`, `dcd_off2..dcd_off4` (the seven all-decodable families, the landed `on2_sat`'s exact pure all-route) | `[propext, Quot.sound]` |
| `dcd_zeros8`, `dcd_o1`, `dcd_o2` (the s=5 OFF family's first three points) | `[propext]` (pure) |
| `offPts5_cases` (the 4-element family's membership cases) | `[propext]` (pure) |
| **`padOff3_pad_all`** (the F-class point: value false at EVERY depth) | `[propext, Quot.sound]` |
| **`padslot_2`, `padslot_3`, `padslot_4`, `padslot_5`** — THE FOUR FILLS | `[propext, Quot.sound]` |
| `cert_spine_2..5_uncond` (the four spines, UNCONDITIONAL) | `[propext, Classical.choice, Quot.sound]` |
| **`covered_grid_unconditional`** — THE CAPSTONE, NO HYPOTHESES | `[propext, Classical.choice, Quot.sound]` |

**NO sorryAx anywhere. ZERO kernel decides. NO minted Classical.choice** —
the audit prints the landed `covered_grid`'s own profile as the evidence:
the choice enters ONLY through the landed scan-side (`load_s_le_1` — the
corpus's NAMED LEGITIMATE DEPENDENCY, run 694); the new value-side theorems
(the valuation lemma, the fills, the F-point lemma) are pure of it, and the
unconditional capstone's profile is IDENTICAL to the conditional capstone's.

## 2. THE PYTHON GROUND TRUTH (FIRST — before the Lean compiled)

`scripts/wfam_padslot_val.py` (out: `scripts/wfam_padslot_val_out.json`;
logs `wfps_py1.log`, `wfps_py2.log` — the first run's label-guard MISMATCH
was a harness transcription bug, the string-based landed decoder engine was
fed bool-lists; fixed, re-run CLEAN):

| check | outcome |
|---|---|
| 0. the label guard (every stratum point's toy value vs the landed `on_s_sat`/`off_s_unsat`) | **CLEAN** |
| 1. the successful-decode class | A5w: 5/5 decodable; A6w: 6/6; A7w: 10/10; Cert5w: 9/10 — **the ONE failed-decode point: Cert5w's `OFF3 = 10101100`** |
| 2. the value slot (d = 1..12) | **QUIET — NO FLIP anywhere** (0 flips recorded) |
| 3. the F-point's mechanism | `10101100`'s parse COMPLETES at depth ≥ 4 — to `¬¬(F ∧ F)`, which is UNSATISFIABLE — value false by unsat-completion, not by staying-failed |

**THE REFUTER STAYS PRE-REGISTERED AND QUIET**: a successful-decode
value-flip at any measured depth would have REFUTED the PadSlotAll form
(banked, not buried) — none fired. The Lean proof covers ALL depths
STRUCTURALLY (the measurement's d = 1..12 window is superseded by the
∀-depth theorems).

## 3. THE FLIP-HAZARD BOUNDARY (respected exactly)

The claim scopes to the SUCCESSFUL-decode class (`satOfBits_pad_succ`'s
hypothesis is the successful parse — exact). The FAILED-decode class is
NOT claimed: Q11WidthFlip's OFF points CAN flip FALSE → TRUE (the greedy
parser's arm-by-arm completion — landed, untouched). The one failed-decode
point inside the four roots' datums (`padOff3`) is handled SEPARATELY and
honestly: it is NOT in the successful class; its value stability is proved
by its OWN mechanism (`padOff3_pad_all`: depth 0..3 fail-to-decode by
kernel eval; depth ≥ 4 completes to the unsatisfiable `¬¬(F ∧ F)` — the
pad-stability substrate then carries all depths). Had it flipped, that
would have been a REFUTATION of the PadSlotAll form at the s=5 root —
banked as the measurement's input to the formalization decision; it did
not.

## 4. WHAT THE FILLS MEAN (the corpus's PadSlotAll slot's final state)

- The conditional capstone `covered_grid` (WFamilyBases) consumed exactly
  four `PadSlotAll` hypotheses — the value slot for the successful-decode
  class. All four are now THEOREMS (`padslot_2..5`), derived from the
  valuation lemma + the per-stratum decode facts (all pure composition).
- **`covered_grid_unconditional`: for every s ∈ {2,3,4,5}, every depth d,
  every s-term DNF — the kill at the (8+d, s) cell, NO HYPOTHESES.** The
  window-family induction's FIRST UNCONDITIONAL RECEIPT: the corpus's
  PadSlotAll slot is CLOSED for the s=2..5 packing family at the base
  widths, for all d ≥ 0.
- The same fills discharge the four spines' conditional hypotheses
  (`cert_spine_2..5_uncond` — the WCertAt bundle at every depth).

## 5. WHAT REMAINS (unchanged from the skeleton's/bases' reports, updated)

- ~~The bases module~~ **LANDED** (prior pass). ~~The value-slot instances~~
  **LANDED (this pass)**. ~~The unconditional covered_grid~~ **LANDED (this
  pass)**.
- The COVERAGE-FORM IH family (the four B5Q windows 6s2/6s3/8s3/8s2 — NOT
  packing roots, M_raw 2 and 7): the row-algebra ∀-form — awaits Q2's
  report. The census MEASURED the value slot FAILING at the B5Q n=8 bases
  at every d ≥ 1 (the p8 flip — the failed-decode probe), so those cells
  cannot seed packing spines; their coverage-form shape is the open rung.
- The (n,s)-indexed wrapper with the landed bases (the literal
  `genWindow n s` form) — the instantiation rung, unchanged.
- Q3–Q4's dual reading of the bundle's load-scan — unchanged.
- The in-flight `Q5LiftProbe.lean` remains UNLANDED scratch (no olean); its
  pad-lemma content is now landed here under fresh names.

## 6. THE DISCIPLINES (checked)

- Python ground truth FIRST (the measurement ran and was banked before the
  Lean valuation lemma compiled); the refuter pre-registered and quiet.
- No transcription: the base datums stay owned by their landed modules;
  the witnesses come from the kernel's own eval (`dcd_of_isSome`); the
  F-point's literal is bound to the landed family by the measurement's
  label guard + `offPts5_cases`'s membership route.
- Imports first; maxRecDepth 5000000 + maxHeartbeats 100000000; zero
  kernel decides (the decide-cost map honored exactly); diagnostics-first
  (4 val iterations + 2 probe iterations, each log read); the landing
  verified BY THE OLEAN; the axiom audit on every headline.
- Serial: exactly 2 new leans in the build chain (probe + val); no kills;
  no PowerShell patches (all edits Python-tool edits; the logs
  Python-decoded where needed; the new files BOM-free UTF-8, verified
  byte-level).
- Unique logs: `Temp\opencode\wfps_py1.log`, `wfps_py2.log`,
  `wfps_probe1.log`, `wfps_probe2.log`, `wfps_val1..4.log`.
  TETHER_VPVNP_TRANSFER_RECORD.md not written.
- NO P=NP OR P!=NP CLAIM anywhere. The receipt is about the toy's own
  windows — the filters remain filters; the kernel is the arbiter. Circle.

## 7. THE ONE-LINE VERDICT

The valuation-half is LANDED (`satOfBits_pad_succ` — the successful-decode
class's value slot, ∀-depth, structural), the four `PadSlotAll` fills are
theorems, the one F-class point is value-stable by unsat-completion (proved,
not assumed), and the unconditional `covered_grid_unconditional` closes the
corpus's PadSlotAll slot for the s=2..5 packing family — the window-family
induction's first unconditional receipt.

NO P=NP OR P!=NP CLAIM. Circle.
