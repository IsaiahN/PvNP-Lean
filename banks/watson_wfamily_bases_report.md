# WATSON REPORT — THE WINDOW-FAMILY INDUCTION: THE BASE LANDED (the four root instances)

(Execution pass of 2026-12-07 — the directive from the main session: the four root
instances, unblocked per the window-family design pass. The design doc:
`watson_wfamily_induction.md`; the skeleton's report: `watson_wfamily_report.md`.
NO P=NP or P!=NP claim anywhere. Circle.)

---

## 1. WHAT LANDED

**Module**: `LeanReceipts/LeanReceipts/WFamilyBases.lean` (450 lines)
**OLEAN**: `LeanReceipts/.lake/build/lib/lean/LeanReceipts/WFamilyBases.olean`
(202,408 bytes, 12:22:51; `lake build LeanReceipts.WFamilyBases` → Build completed
successfully, 61 jobs — the full transitive chain)
**Logs**: `Temp\opencode\wfb_1.log`, `wfb_2.log`, `wfb_3.log` (+ the inheritance
probe `wfb_probe1.log`; the probe's .lean file removed after serving — the log is
the receipt)

**THE FOUR ROOTS (the census's CHECK-1b findings, banked as theorems):**

| stratum | root theorem | mass theorem | datum bindings |
|---|---|---|---|
| s=2 (A5w) | `wroot_2 : WCertAt 0 onPts2 offPts2 onWts2 8 1` | `hwt_2 : 2·1 < wtSumG` (= 3, rfl) | `genWin2`, `genWin2_len` (= 3), `genWin2_width` (= 8+d) |
| s=3 (A6w) | `wroot_3 : WCertAt 0 onPts3 offPts3 onWts3 8 1` | `hwt_3 : 3·1 < 4` | `genWin3`, `genWin3_len` (= 4), `genWin3_width` |
| s=4 (A7w) | `wroot_4 : WCertAt 0 onPts4 offPts4 onWts4 8 1` | `hwt_4 : 4·1 < 5` | `genWin4`, `genWin4_len` (= 5), `genWin4_width` |
| s=5 (Cert5w) | `wroot_5 : WCertAt 0 onPts5 offPts5 onWts5 8 1` | `hwt_5 : 5·1 < 6` | `genWin5`, `genWin5_len` (= 6), `genWin5_width` |

Each root bundle = the uniform widths (len_on_s/len_off_s) + the value partition
(the landed `on_s_sat`/`off_s_unsat` consumed) + the scan (the landed
`load_s_le_1` consumed — M_raw = 1: a length-8 term erring on no OFF point carries
load ≤ 1) + W unchanged (rfl at depth 0). The weights-shape theorems
`hwts_s` (`onWts_s.length = onPts_s.length`) complete the `kills_spine` interface.

**THE SPINES (conditional on exactly the corpus's value slot — named, not assumed):**

- `cert_spine_s (hslot : PadSlotAll (onPts_s ++ offPts_s)) (d) : WCertAt d ...` —
  the bundle at every depth;
- `kills_spine_s (hslot) (d) (terms) (hcount : terms.length = s) :
  ¬ ∀ a ∈ padFamD d onPts_s ++ padFamD d offPts_s, dnfVal terms a == satOfBits a` —
  the kill at every depth;
- `kills_gen_s` — the same kill in the GENERATOR's form (`genWindow onPts_s d`);
- **`covered_grid`** — the capstone: the ∧-form over the four spines — for every
  s ∈ {2,3,4,5}, every depth d, every s-term DNF: the kill at (8+d, s), conditional
  on the four slots.

**THE INDUCTION'S BASE IS COMPLETE**: the covered region = the union of the four
spines rooted at the census-arbitrated packing cells; every component of
`covered_grid` is a Lean theorem.

## 2. THE AUDIT (the module's own `#print axioms` — 41 names + 12 evidence prints)

| class | theorems |
|---|---|
| `[propext]` | `genWin2_len` .. `genWin5_len` (4) |
| `[propext, Quot.sound]` | `hwts_2..5`, `hwt_2..5` (8) |
| `[propext, Classical.choice, Quot.sound]` | `len_on_s`/`len_off_s` (8), `wroot_s` (4), `cert_spine_s` (4), `kills_spine_s` (4), `kills_gen_s` (4), `genWin_s_width` (4), `covered_grid` (1) |

**NO sorryAx anywhere. NO `decide` anywhere.** The Classical.choice is INHERITED,
not minted — the evidence is IN the audit: the module prints the LANDED lemmas' own
profiles, and they split exactly on the seam — the landed value-side
(`on_s_sat`/`off_s_unsat`) is PURE (`[propext, Quot.sound]`), the landed scan-side
(`load_s_le_1`, via the patOf/wCheck machinery) carries the choice — so every
theorem consuming the scan carries it and nothing else does. This is the corpus's
NAMED LEGITIMATE DEPENDENCY (run 694; B5QCensusGen's class-3: "the Classical.choice
is NOT minted here — it enters ONLY through the LANDED environment's own membership
machinery"). The roots bind the landed datums into the generated form — exactly the
class-3 bridge-theorem kind.

**The banked elaboration lesson** (probe `wfb_probe1.log`, iter `wfb_1.log`): the
`beq_iff_eq.mp`-projection route for the length facts elaborates CLASSICALLY on
this toolchain, while the landed `on2_sat`'s `simpa`-route is pure — the same
hazard class the B5QCensusGen probe3 banked ("even beq_iff_eq over List Bool
elaborates classically"). The landed pure shape was mirrored; the first route's
profiles are recorded in `wfb_1.log` as the negative receipt.

## 3. THE COMPILE CHAIN (diagnostics-first)

- `wfb_1.log`: 4 errors — the scan-branches' `rw` missed (the goal carries
  `padFamD 0 onPts2`, not the unfolded `onPts2`); the len-lemmas Classical-minted
  (the beq_iff_eq-route).
- `wfb_probe1.log`: the inheritance probe — the landed profiles split on the seam;
  the pure mem_cons/simpa routes identified.
- `wfb_2.log`: 1 error — the `List.all_cons`-projection guess failed.
- `wfb_3.log`: **0 errors** — the landed pure shape mirrored; the four roots bound.

## 4. WHAT REMAINS (updated from the skeleton's report §3)

- ~~`WFamilyBases.lean` — the four root instances~~ **LANDED (this pass).**
- The VALUE-SLOT INSTANCES: `PadSlotAll (onPts_s ++ offPts_s)` for the four roots —
  Q-L3's landing (Q5LiftProbe → Q5Lift.lean) proves the slot for the
  successful-decode class; the four spines' conditional hypotheses are then
  DISCHARGED and `covered_grid` becomes UNCONDITIONAL — the final composition rung.
- The coverage-form IH family (the B5Q windows) — awaits Q2's report (unchanged).
- Q3–Q4's dual-reading (unchanged).

## 5. THE ONE-LINE VERDICT

The induction's base is COMPLETE at the Lean level: four census-arbitrated packing
roots bound into the generator's form as theorems (`wroot_2..5` + `hwt_2..5`, the
masses 2<3/3<4/4<5/5<6), the spines composed (`cert_spine_s`/`kills_spine_s`/
`kills_gen_s` + the `covered_grid` capstone) — conditional on exactly the corpus's
value slot, whose Q-L3 fill is the one remaining rung to an unconditional
(8+d, s)-grid receipt for s = 2..5.

NO P=NP OR P!=NP CLAIM. Circle.
