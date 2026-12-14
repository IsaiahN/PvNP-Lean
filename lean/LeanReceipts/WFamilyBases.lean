import LeanReceipts.WFamilyDefs
import LeanReceipts.Rung2wDefs
import LeanReceipts.Rung2Assembly
import LeanReceipts.Rung3wDefs
import LeanReceipts.Rung3Assembly
import LeanReceipts.Rung4wDefs
import LeanReceipts.Rung4Assembly
import LeanReceipts.Rung5wDefs
import LeanReceipts.Rung5Assembly

/-!
# WFamilyBases — THE WINDOW-FAMILY INDUCTION'S BASE (the four root instances)

The four ladder strata (A5w/A6w/A7w/Cert5w — the census's packing roots, M_raw = 1)
bound into the generator's form: each stratum's base bundle (`WCertAt 0`, the
`cert_spine` zero-case's content) as a THEOREM consuming only the LANDED
Rung*Assembly lemmas (`on_s_sat`/`off_s_unsat`/`load_s_le_1` — grep-verified in the
landed modules), the mass s·1 < W (the census's CHECK-1b findings banked), and the
conditional spines (`cert_spine_s`/`kills_spine_s`/`kills_gen_s` — the kill at every
depth, conditional on exactly the corpus's value slot `PadSlotAll`, which stays
NAMED-not-assumed per the design pass).

THE FIVE-LINE HEADER (the design doc: watson_wfamily_induction.md; the prior pass's
report: watson_wfamily_report.md):
- DECIDES: this module's landing decides the BASE slot's fill for the packing
  family — if the four roots land, the induction's base is COMPLETE at the Lean
  level and the covered grid is (8+d, s) for s = 2..5, d ≥ 0, conditional only on
  the corpus's value slot; if a root fails to bind, the census's arbitration is
  falsified at that stratum.
- HOURS: one pass — the binding is composition (the landed lemmas + the skeleton's
  general theorems); ~1 h including the compile iterations and this module's docs.
- PRIOR CASE: ApexInstances2..5 (the landed WCert/PackingCert instances — the
  rfl-eval patterns this module replicates for the CONCRETE-data binding);
  Rung2..5Assembly (on_s_sat/off_s_unsat/load_s_le_1 — the scan's exact shape);
  the census's CHECK 1b (the four roots, M_raw = 1, re-verified exact).
- ANALOGUE: the QA stations' gauges bolted onto the line's stations: the corpus's
  independently measured certificates become the generator's base cases — the line
  now starts FROM the certified cells.
- LIMIT: the spines stay conditional on `PadSlotAll` (the corpus's value slot —
  Q-L1 measured it true at d = 1..12; Q-L3's thread proves it; Q11's refuter is
  banked); the coverage-form family (the B5Q windows) is NOT bound here (not
  packing roots — the census's arbitration); nothing crosses to the Boolean.

DECIDE-COST MAP (before the first compile — the discipline): the root bundles'
length facts use the landed `on2_sat`'s EXACT pure shape (`all`-rfl + `all_eq_true`
+ simpa — the banked elaboration lesson: the `beq_iff_eq.mp`-projection route
elaborates CLASSICALLY on this toolchain, the simpa-route does not — probe
`wfb_probe1.log`); the value facts CONSUME the landed `on_s_sat`/`off_s_unsat`
(their own profiles: [propext, Quot.sound] — pure); the scan hypotheses CONSUME
the landed `load_s_le_1` — whose OWN profile carries Classical.choice (the landed
patOf/wCheck machinery's elaboration — the corpus's NAMED LEGITIMATE DEPENDENCY,
run 694: the choice is inherited, not minted here — the audit prints the landed
lemmas' own profiles as the evidence); the mass facts are rfl-EVALS over the
≤ 6-element landed literals (the ApexInstances2..5 precedent); the spine theorems
(`cert_spine_s`, `kills_spine_s`, `kills_gen_s`) and the covered-grid capstone are
PURE COMPOSITION (`cert_spine`/`kills_spine` applied — zero decides, zero evals).
No `decide` anywhere.

NO P=NP OR P!=NP CLAIM. Filters are never verdicts; the kernel is the arbiter.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### THE s=2 ROOT (the (8, 2) cell — A5w) -/

/-- The ON points' uniform width at the s=2 root (the landed `on2_sat`'s exact
pure shape — the simpa-route; the banked lesson: the `beq_iff_eq.mp`-projection
elaborates classically on this toolchain, the simp-route does not). -/
theorem len_on_2 (p : List Bool) (hp : p ∈ onPts2) : p.length = 8 := by
  have hall : onPts2.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall p hp
  simpa using h

/-- The OFF points' uniform width at the s=2 root (the same pure shape). -/
theorem len_off_2 (o : List Bool) (ho : o ∈ offPts2) : o.length = 8 := by
  have hall : offPts2.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-- The weights' shape at the s=2 root (the foldl-index alignment). -/
theorem hwts_2 : onWts2.length = onPts2.length := by
  have h1 : onPts2.length = 3 := rfl
  have h2 : onWts2.length = 3 := rfl
  omega

/-- **THE s=2 ROOT (the census's CHECK-1b finding, banked):** the (8, 2) cell's
base bundle — M_raw = 1 (the landed `load2_le_1` scan), the value partition (the
landed `on2_sat`/`off2_unsat`), the uniform weights. -/
theorem wroot_2 : WCertAt 0 onPts2 offPts2 onWts2 8 1 := by
  refine ⟨?_, ?_, on2_sat, off2_unsat, ?_, rfl⟩
  · intro p hp
    exact len_on_2 p hp
  · intro o ho
    exact len_off_2 o ho
  · intro t htl havoid
    show loadG onPts2 onWts2 t ≤ 1
    have hrfl : loadG onPts2 onWts2 t = load2 t := rfl
    rw [hrfl]
    exact load2_le_1 t htl havoid

/-- The s=2 root's mass (the census's banked finding: 2·1 < 3). -/
theorem hwt_2 : 2 * 1 < wtSumG onPts2 onWts2 := by
  have h : wtSumG onPts2 onWts2 = 3 := rfl
  omega

/-- THE s=2 SPINE (conditional on exactly the corpus's value slot): the bundle
carried to every depth d — the (8+d, 2) cells. -/
theorem cert_spine_2 (hslot : PadSlotAll (onPts2 ++ offPts2)) (d : Nat) :
    WCertAt d onPts2 offPts2 onWts2 8 1 := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_2
  exact cert_spine onPts2 offPts2 onWts2 8 1 L LO hwts_2 V W S hslot d

/-- THE s=2 SPINE'S KILL (conditional on the slot): no 2-term DNF is correct on
the depth-d datum. -/
theorem kills_spine_2 (hslot : PadSlotAll (onPts2 ++ offPts2)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 2) :
    ¬ ∀ a ∈ padFamD d onPts2 ++ padFamD d offPts2, dnfVal terms a == satOfBits a := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_2
  exact kills_spine onPts2 offPts2 onWts2 8 1 2 L LO hwts_2 V W S hwt_2 hslot d
    terms hcount

/-! ### THE s=2 SPINE IN THE GENERATOR'S FORM (the base case bound) -/

/-- THE s=2 SPINE'S DATUM: the generator's base case bound — the (8+d, 2) cell's
point family. -/
def genWin2 (d : Nat) : List (List Bool) := genWindow onPts2 d

/-- The s=2 datum's size (the n-invariance at the root — 3 points at every depth). -/
theorem genWin2_len (d : Nat) : (genWindow onPts2 d).length = 3 := by
  rw [genWindow_length]
  rfl

/-- The s=2 datum's width carry (8 + d at every point). -/
theorem genWin2_width (d : Nat) : ∀ p ∈ genWindow onPts2 d, p.length = 8 + d :=
  padFamD_width onPts2 8 len_on_2 d

/-- THE s=2 KILL IN THE GENERATOR'S FORM (conditional on the slot). -/
theorem kills_gen_2 (hslot : PadSlotAll (onPts2 ++ offPts2)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 2) :
    ¬ ∀ a ∈ genWindow onPts2 d ++ genWindow offPts2 d, dnfVal terms a == satOfBits a :=
  kills_spine_2 hslot d terms hcount

/-! ### THE s=3 ROOT (the (8, 3) cell — A6w) -/

/-- The ON points' uniform width at the s=3 root (the landed pure shape). -/
theorem len_on_3 (p : List Bool) (hp : p ∈ onPts3) : p.length = 8 := by
  have hall : onPts3.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall p hp
  simpa using h

/-- The OFF points' uniform width at the s=3 root (the landed pure shape). -/
theorem len_off_3 (o : List Bool) (ho : o ∈ offPts3) : o.length = 8 := by
  have hall : offPts3.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-- The weights' shape at the s=3 root. -/
theorem hwts_3 : onWts3.length = onPts3.length := by
  have h1 : onPts3.length = 4 := rfl
  have h2 : onWts3.length = 4 := rfl
  omega

/-- **THE s=3 ROOT (the census's CHECK-1b finding, banked):** the (8, 3) cell's
base bundle — M_raw = 1 (the landed `load3_le_1` scan), the value partition (the
landed `on3_sat`/`off3_unsat`), the uniform weights. -/
theorem wroot_3 : WCertAt 0 onPts3 offPts3 onWts3 8 1 := by
  refine ⟨?_, ?_, on3_sat, off3_unsat, ?_, rfl⟩
  · intro p hp
    exact len_on_3 p hp
  · intro o ho
    exact len_off_3 o ho
  · intro t htl havoid
    show loadG onPts3 onWts3 t ≤ 1
    have hrfl : loadG onPts3 onWts3 t = load3 t := rfl
    rw [hrfl]
    exact load3_le_1 t htl havoid

/-- The s=3 root's mass (the census's banked finding: 3·1 < 4). -/
theorem hwt_3 : 3 * 1 < wtSumG onPts3 onWts3 := by
  have h : wtSumG onPts3 onWts3 = 4 := rfl
  omega

/-- THE s=3 SPINE (conditional on exactly the corpus's value slot). -/
theorem cert_spine_3 (hslot : PadSlotAll (onPts3 ++ offPts3)) (d : Nat) :
    WCertAt d onPts3 offPts3 onWts3 8 1 := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_3
  exact cert_spine onPts3 offPts3 onWts3 8 1 L LO hwts_3 V W S hslot d

/-- THE s=3 SPINE'S KILL (conditional on the slot): no 3-term DNF is correct on
the depth-d datum. -/
theorem kills_spine_3 (hslot : PadSlotAll (onPts3 ++ offPts3)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 3) :
    ¬ ∀ a ∈ padFamD d onPts3 ++ padFamD d offPts3, dnfVal terms a == satOfBits a := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_3
  exact kills_spine onPts3 offPts3 onWts3 8 1 3 L LO hwts_3 V W S hwt_3 hslot d
    terms hcount

/-- THE s=3 SPINE'S DATUM: the generator's base case bound — the (8+d, 3) cell's
point family. -/
def genWin3 (d : Nat) : List (List Bool) := genWindow onPts3 d

/-- The s=3 datum's size (4 points at every depth). -/
theorem genWin3_len (d : Nat) : (genWindow onPts3 d).length = 4 := by
  rw [genWindow_length]
  rfl

/-- The s=3 datum's width carry. -/
theorem genWin3_width (d : Nat) : ∀ p ∈ genWindow onPts3 d, p.length = 8 + d :=
  padFamD_width onPts3 8 len_on_3 d

/-- THE s=3 KILL IN THE GENERATOR'S FORM (conditional on the slot). -/
theorem kills_gen_3 (hslot : PadSlotAll (onPts3 ++ offPts3)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 3) :
    ¬ ∀ a ∈ genWindow onPts3 d ++ genWindow offPts3 d, dnfVal terms a == satOfBits a :=
  kills_spine_3 hslot d terms hcount

/-! ### THE s=4 ROOT (the (8, 4) cell — A7w) -/

/-- The ON points' uniform width at the s=4 root (the landed pure shape). -/
theorem len_on_4 (p : List Bool) (hp : p ∈ onPts4) : p.length = 8 := by
  have hall : onPts4.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall p hp
  simpa using h

/-- The OFF points' uniform width at the s=4 root (the landed pure shape). -/
theorem len_off_4 (o : List Bool) (ho : o ∈ offPts4) : o.length = 8 := by
  have hall : offPts4.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-- The weights' shape at the s=4 root. -/
theorem hwts_4 : onWts4.length = onPts4.length := by
  have h1 : onPts4.length = 5 := rfl
  have h2 : onWts4.length = 5 := rfl
  omega

/-- **THE s=4 ROOT (the census's CHECK-1b finding, banked):** the (8, 4) cell's
base bundle — M_raw = 1 (the landed `load4_le_1` scan), the value partition (the
landed `on4_sat`/`off4_unsat`), the uniform weights. -/
theorem wroot_4 : WCertAt 0 onPts4 offPts4 onWts4 8 1 := by
  refine ⟨?_, ?_, on4_sat, off4_unsat, ?_, rfl⟩
  · intro p hp
    exact len_on_4 p hp
  · intro o ho
    exact len_off_4 o ho
  · intro t htl havoid
    show loadG onPts4 onWts4 t ≤ 1
    have hrfl : loadG onPts4 onWts4 t = load4 t := rfl
    rw [hrfl]
    exact load4_le_1 t htl havoid

/-- The s=4 root's mass (the census's banked finding: 4·1 < 5). -/
theorem hwt_4 : 4 * 1 < wtSumG onPts4 onWts4 := by
  have h : wtSumG onPts4 onWts4 = 5 := rfl
  omega

/-- THE s=4 SPINE (conditional on exactly the corpus's value slot). -/
theorem cert_spine_4 (hslot : PadSlotAll (onPts4 ++ offPts4)) (d : Nat) :
    WCertAt d onPts4 offPts4 onWts4 8 1 := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_4
  exact cert_spine onPts4 offPts4 onWts4 8 1 L LO hwts_4 V W S hslot d

/-- THE s=4 SPINE'S KILL (conditional on the slot): no 4-term DNF is correct on
the depth-d datum. -/
theorem kills_spine_4 (hslot : PadSlotAll (onPts4 ++ offPts4)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 4) :
    ¬ ∀ a ∈ padFamD d onPts4 ++ padFamD d offPts4, dnfVal terms a == satOfBits a := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_4
  exact kills_spine onPts4 offPts4 onWts4 8 1 4 L LO hwts_4 V W S hwt_4 hslot d
    terms hcount

/-- THE s=4 SPINE'S DATUM: the generator's base case bound — the (8+d, 4) cell's
point family. -/
def genWin4 (d : Nat) : List (List Bool) := genWindow onPts4 d

/-- The s=4 datum's size (5 points at every depth). -/
theorem genWin4_len (d : Nat) : (genWindow onPts4 d).length = 5 := by
  rw [genWindow_length]
  rfl

/-- The s=4 datum's width carry. -/
theorem genWin4_width (d : Nat) : ∀ p ∈ genWindow onPts4 d, p.length = 8 + d :=
  padFamD_width onPts4 8 len_on_4 d

/-- THE s=4 KILL IN THE GENERATOR'S FORM (conditional on the slot). -/
theorem kills_gen_4 (hslot : PadSlotAll (onPts4 ++ offPts4)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 4) :
    ¬ ∀ a ∈ genWindow onPts4 d ++ genWindow offPts4 d, dnfVal terms a == satOfBits a :=
  kills_spine_4 hslot d terms hcount

/-! ### THE s=5 ROOT (the (8, 5) cell — Cert5w) -/

/-- The ON points' uniform width at the s=5 root (the landed pure shape). -/
theorem len_on_5 (p : List Bool) (hp : p ∈ onPts5) : p.length = 8 := by
  have hall : onPts5.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall p hp
  simpa using h

/-- The OFF points' uniform width at the s=5 root (the landed pure shape). -/
theorem len_off_5 (o : List Bool) (ho : o ∈ offPts5) : o.length = 8 := by
  have hall : offPts5.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-- The weights' shape at the s=5 root. -/
theorem hwts_5 : onWts5.length = onPts5.length := by
  have h1 : onPts5.length = 6 := rfl
  have h2 : onWts5.length = 6 := rfl
  omega

/-- **THE s=5 ROOT (the census's CHECK-1b finding, banked):** the (8, 5) cell's
base bundle — M_raw = 1 (the landed `load5_le_1` scan), the value partition (the
landed `on5_sat`/`off5_unsat`), the uniform weights. -/
theorem wroot_5 : WCertAt 0 onPts5 offPts5 onWts5 8 1 := by
  refine ⟨?_, ?_, on5_sat, off5_unsat, ?_, rfl⟩
  · intro p hp
    exact len_on_5 p hp
  · intro o ho
    exact len_off_5 o ho
  · intro t htl havoid
    show loadG onPts5 onWts5 t ≤ 1
    have hrfl : loadG onPts5 onWts5 t = load5 t := rfl
    rw [hrfl]
    exact load5_le_1 t htl havoid

/-- The s=5 root's mass (the census's banked finding: 5·1 < 6). -/
theorem hwt_5 : 5 * 1 < wtSumG onPts5 onWts5 := by
  have h : wtSumG onPts5 onWts5 = 6 := rfl
  omega

/-- THE s=5 SPINE (conditional on exactly the corpus's value slot). -/
theorem cert_spine_5 (hslot : PadSlotAll (onPts5 ++ offPts5)) (d : Nat) :
    WCertAt d onPts5 offPts5 onWts5 8 1 := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_5
  exact cert_spine onPts5 offPts5 onWts5 8 1 L LO hwts_5 V W S hslot d

/-- THE s=5 SPINE'S KILL (conditional on the slot): no 5-term DNF is correct on
the depth-d datum. -/
theorem kills_spine_5 (hslot : PadSlotAll (onPts5 ++ offPts5)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 5) :
    ¬ ∀ a ∈ padFamD d onPts5 ++ padFamD d offPts5, dnfVal terms a == satOfBits a := by
  obtain ⟨L, LO, V, W, S, T⟩ := wroot_5
  exact kills_spine onPts5 offPts5 onWts5 8 1 5 L LO hwts_5 V W S hwt_5 hslot d
    terms hcount

/-- THE s=5 SPINE'S DATUM: the generator's base case bound — the (8+d, 5) cell's
point family. -/
def genWin5 (d : Nat) : List (List Bool) := genWindow onPts5 d

/-- The s=5 datum's size (6 points at every depth). -/
theorem genWin5_len (d : Nat) : (genWindow onPts5 d).length = 6 := by
  rw [genWindow_length]
  rfl

/-- The s=5 datum's width carry. -/
theorem genWin5_width (d : Nat) : ∀ p ∈ genWindow onPts5 d, p.length = 8 + d :=
  padFamD_width onPts5 8 len_on_5 d

/-- THE s=5 KILL IN THE GENERATOR'S FORM (conditional on the slot). -/
theorem kills_gen_5 (hslot : PadSlotAll (onPts5 ++ offPts5)) (d : Nat)
    (terms : List (List Lit)) (hcount : terms.length = 5) :
    ¬ ∀ a ∈ genWindow onPts5 d ++ genWindow offPts5 d, dnfVal terms a == satOfBits a :=
  kills_spine_5 hslot d terms hcount

/-! ### THE COVERED GRID (the base family's capstone) -/

/-- **THE COVERED GRID (the base family's ∧-form):** for every stratum
s ∈ {2, 3, 4, 5}, every depth d, and every s-term DNF — the kill at the (8+d, s)
cell, conditional on exactly the corpus's value slot at that spine's base datum.
THE INDUCTION'S BASE IS COMPLETE: the covered region is the union of the four
spines, each rooted at a census-arbitrated packing root. -/
theorem covered_grid (hslot2 : PadSlotAll (onPts2 ++ offPts2))
    (hslot3 : PadSlotAll (onPts3 ++ offPts3))
    (hslot4 : PadSlotAll (onPts4 ++ offPts4))
    (hslot5 : PadSlotAll (onPts5 ++ offPts5))
    (d : Nat) :
    (∀ terms : List (List Lit), terms.length = 2 →
      ¬ ∀ a ∈ genWindow onPts2 d ++ genWindow offPts2 d, dnfVal terms a == satOfBits a) ∧
    (∀ terms : List (List Lit), terms.length = 3 →
      ¬ ∀ a ∈ genWindow onPts3 d ++ genWindow offPts3 d, dnfVal terms a == satOfBits a) ∧
    (∀ terms : List (List Lit), terms.length = 4 →
      ¬ ∀ a ∈ genWindow onPts4 d ++ genWindow offPts4 d, dnfVal terms a == satOfBits a) ∧
    (∀ terms : List (List Lit), terms.length = 5 →
      ¬ ∀ a ∈ genWindow onPts5 d ++ genWindow offPts5 d, dnfVal terms a == satOfBits a) :=
  ⟨kills_gen_2 hslot2 d, kills_gen_3 hslot3 d, kills_gen_4 hslot4 d,
    kills_gen_5 hslot5 d⟩

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE INHERITANCE EVIDENCE (the landed lemmas' own profiles — the Classical.choice
in the scan-side is INHERITED, not minted here: `load_s_le_1`'s own elaboration
(the landed patOf/wCheck machinery) carries it — the corpus's NAMED LEGITIMATE
DEPENDENCY, run 694; the value-side (`on_s_sat`/`off_s_unsat`) and this module's
length/mass/spine-composition work are pure of it): -/

#print axioms on2_sat
#print axioms off2_unsat
#print axioms load2_le_1
#print axioms on3_sat
#print axioms off3_unsat
#print axioms load3_le_1
#print axioms on4_sat
#print axioms off4_unsat
#print axioms load4_le_1
#print axioms on5_sat
#print axioms off5_unsat
#print axioms load5_le_1

#print axioms len_on_2
#print axioms len_off_2
#print axioms hwts_2
#print axioms wroot_2
#print axioms hwt_2
#print axioms cert_spine_2
#print axioms kills_spine_2
#print axioms genWin2_len
#print axioms genWin2_width
#print axioms kills_gen_2
#print axioms len_on_3
#print axioms len_off_3
#print axioms hwts_3
#print axioms wroot_3
#print axioms hwt_3
#print axioms cert_spine_3
#print axioms kills_spine_3
#print axioms genWin3_len
#print axioms genWin3_width
#print axioms kills_gen_3
#print axioms len_on_4
#print axioms len_off_4
#print axioms hwts_4
#print axioms wroot_4
#print axioms hwt_4
#print axioms cert_spine_4
#print axioms kills_spine_4
#print axioms genWin4_len
#print axioms genWin4_width
#print axioms kills_gen_4
#print axioms len_on_5
#print axioms len_off_5
#print axioms hwts_5
#print axioms wroot_5
#print axioms hwt_5
#print axioms cert_spine_5
#print axioms kills_spine_5
#print axioms genWin5_len
#print axioms genWin5_width
#print axioms kills_gen_5
#print axioms covered_grid
