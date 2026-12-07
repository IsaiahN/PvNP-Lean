import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed2
import LeanReceipts.B5QS2Scan8s2Fixed2Thm
import LeanReceipts.B5QBank8s2Rows

/- B5QCensusGen: THE CENSUS GENERATOR MINT (the G4 residual's substrate).
The census family's generation as a first-class RECURSIVE DEF - not a
Python-generated literal, not a hand-instantiated class - with its
invariant certified STRUCTURALLY over the recursion.

THE MINT (two recursions, one step function):
- `censusGenRows : Nat -> List (List Bool)`: the ROW-level generator - the
  census rows' first-occurrence dedup by recursion over the 298 gates
  (the step appends the next census row unless already generated). This is
  the group-scan's actual head family (the scan's forall-quantifier's own
  family).
- `censusGenGates : Nat -> List MidRich`: the GATE-level generator (the
  census class's prefix by recursion) - the `censusGen : Nat -> List
  MidRich`-shape def the G4 statement's `heads : List MidRich` binds.

THE INVARIANT (the group-scan's forall-form over the GENERATED family):
every generated head's scan holds - `scan_gen_full` /
`scan_universal_of_rows_generated`. THE STRUCTURAL CARRY (the
measurement-informed shape decision, probe `B5QCensusGenProbe`, log
`cgens_probe.log`): the compatible-and-jointly-p8-silent pair count over
the census product is 0 (the corrected scan's truth is GENUINE data), and
NO single gate-level slot fact carries it (every slot 0..14 has a
p8-silent census row firing; the label-true magic-slot candidate list is
EMPTY) - so the recursion cannot carry the scan predicate itself for
free. What the recursion DOES carry, structurally and with ZERO decides:
(1) SOUNDNESS - every generated row is a census row;
(2) COVERAGE - every census row (at every prefix stage) is generated;
(3) MONOTONICITY - the generated family grows with the recursion;
(4) the GENERATED = LANDED bridge - both mutual-subset directions, so the
    generated family is the landed head family by STRUCTURE, with no
    decide anywhere (no eraseDups decide, no big-literal decide).
Through that structural bridge the generated family's scan forall-form
inherits the LANDED certified scan mass (`scanAll8s2f2`, the Fixed2 chunk
chain's 154 per-head decides - already certified, consumed ONCE, never
re-decided). ZERO NEW DECIDES at this level; the 88804-pair product is
never decided here.

THE DECIDE-COST MAP (before the first compile - the discipline):
- the two generator defs + the step function: 0 decides (never decided;
  no #eval of the recursion in this file); the step's condition is the
  hand-rolled Bool membership (section 0.5) - computable, zero instance
  touches;
- the choice-free substrate (censusBeqB/censusRowEqB/censusRowMemB + six
  bridges): 0 decides (structural inductions, cases, simp over defuns);
- censusGenStep_mem_of / censusGenStep_sound: 0 (split + mem lemmas);
- the four recursion invariants (sound/cov/mono/lengths): 0 (structural
  inductions);
- `censusClass8_len` (the class's length): 1 decide - the length of the
  298-element literal (trivial kernel cost);
- `censusRowAt_len` (the uniform 16-slot row shape): 0 (simp over the
  cert8s2 literal's length);
- the two bridge subsets + the two banked-DLit subsets: 0 (membership
  lemmas + the LANDED `censusRows8s2D_eq_lit`);
- the scan forall-forms (scan_gen_full, scan_gen_all,
  scan_universal_of_rows_generated, scan_universal_of_gates_generated,
  scan_gates_gen_all): 0 (the landed scan mass through the bridge).
Chunking plan: NONE - no staged decide exceeds trivial bounds (the
chunk-before-first-compile law is honored with the plan stated).

THE HONEST LOAD: the scan's truth is consumed from the LANDED modules,
never re-proven here; this rung mints the SUBSTRATE - the generator as a
first-class recursive def whose structural invariants make the
forall-form over the generated family stateable and certifiable - which
is what the future (n, s)-window induction (the G4 ruling's section 4
shape) recurses on. NOT closed here: the per-window/rung induction, the
circuit-level coverage lift (the sigs-are-evals forall-form), the
generated family's CARDINALITY (154 - data, not structure), and the
GatesGenerated' wires-distinctness invariant slot (the class's literal
members' fields are not projectable at a symbolic getD index).

NO P=NP OR P!=NP CLAIM. Filters are never verdicts; the kernel is the
arbiter. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### 0. THE ACCESSORS (the mint's own names) -/

/-- The i-th census row (the row the generator's recursion emits at i). -/
def censusRowAt (i : Nat) : List Bool := censusRow8s2 (atG censusClass8 i)

/-- The census class's length (the recursion's domain bound; one cheap
decide - the length of the 298-element literal). -/
theorem censusClass8_len : censusClass8.length = 298 := by decide

/-- The uniform row shape: every census row is 16 slots (the 15 cert
points + p8) - the generated family's uniform-length invariant. -/
theorem censusRowAt_len (i : Nat) : (censusRowAt i).length = 16 := by
  simp [censusRowAt, censusRow8s2, cert8s2]

/-! ### 0.5 THE CHOICE-FREE ROW EQUALITY AND MEMBERSHIP (the step's
condition's substrate). MEASURED HAZARD (probes 3-5, logs cgens_probe3/
probe4/probe5*.log): on this toolchain the PROP-membership decidability
for `List (List Bool)` (`List.instDecidableMemOfLawfulBEq`) and even
`beq_iff_eq` over `List Bool` (the LawfulBEq chain) elaborate CLASSICALLY
- any by_cases/if_pos/decide touching them pulls Classical.choice into an
otherwise structural lemma (probe3: a content-free `by_cases` on
`r ∈ l` carries [propext, Classical.choice, Quot.sound]). The mint
therefore hand-rolls the Bool equality and Bool membership as defuns and
bridges them to `List.Mem` structurally - the certified chain's profiles
are [propext]-pure (probe5: all eight lemmas choice-free). -/

/-- The Bool equality defun (hand-rolled; no LawfulBEq touch). -/
def censusBeqB (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | _, _ => false

theorem censusBeqB_true (a b : Bool) (h : censusBeqB a b = true) : a = b := by
  cases a with
  | true =>
      cases b with
      | true => rfl
      | false => exact absurd h (by simp [censusBeqB])
  | false =>
      cases b with
      | true => exact absurd h (by simp [censusBeqB])
      | false => rfl

theorem censusBeqB_self (a : Bool) : censusBeqB a a = true := by cases a <;> rfl

/-- The rows' Bool equality defun (hand-rolled; element-wise over
censusBeqB). -/
def censusRowEqB : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => censusBeqB a b && censusRowEqB as bs

theorem censusRowEqB_true (r y : List Bool) (h : censusRowEqB r y = true) : r = y := by
  revert h y
  induction r with
  | nil =>
      intro y h
      cases y with
      | nil => rfl
      | cons b bs => simp only [censusRowEqB] at h; simp at h
  | cons a as ih =>
      intro y h
      cases y with
      | nil => simp only [censusRowEqB] at h; simp at h
      | cons b bs =>
          simp only [censusRowEqB, Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          rw [censusBeqB_true a b h1, ih bs h2]

theorem censusRowEqB_refl (l : List Bool) : censusRowEqB l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [censusRowEqB, censusBeqB_self, ih, Bool.true_and]

theorem censusRowEqB_of_eq (r y : List Bool) (h : r = y) : censusRowEqB r y = true := by
  rw [h]
  exact censusRowEqB_refl y

/-- The rows' Bool membership defun (over censusRowEqB; computable
throughout). -/
def censusRowMemB (r : List Bool) : List (List Bool) → Bool
  | [] => false
  | y :: ys => censusRowEqB r y || censusRowMemB r ys

/-- The bridge: the Bool defun's true is membership. -/
theorem censusRowMemB_true (r : List Bool) (l : List (List Bool))
    (h : censusRowMemB r l = true) : r ∈ l := by
  induction l with
  | nil => simp only [censusRowMemB] at h; simp at h
  | cons y ys ih =>
      simp only [censusRowMemB, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [censusRowEqB_true r y h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- The bridge: membership is the Bool defun's true. -/
theorem censusRowMemB_of_mem (r : List Bool) (l : List (List Bool)) (h : r ∈ l) :
    censusRowMemB r l = true := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with he | hys
      · rw [he]
        simp only [censusRowMemB, censusRowEqB_refl, Bool.true_or]
      · simp only [censusRowMemB, Bool.or_eq_true]
        exact Or.inr (ih hys)

/-! ### 1. THE GENERATOR'S STEP (the first-occurrence insertion) -/

/-- THE GENERATOR'S STEP: the row's first-occurrence insertion - append
unless already generated (the dedup-in-first-occurrence-order semantics,
one step at a time). The condition is the hand-rolled Bool membership
(the choice-free substrate; see section 0.5). -/
def censusGenStep (prev : List (List Bool)) (r : List Bool) : List (List Bool) :=
  if censusRowMemB r prev then prev else prev ++ [r]

/-- The step's membership: `x` is in the step iff `x` was already there or
`x` is the inserted row (the step's exact member semantics). -/
theorem censusGenStep_mem_of (l : List (List Bool)) (r x : List Bool)
    (hx : x ∈ l ∨ x = r) : x ∈ censusGenStep l r := by
  simp only [censusGenStep]
  split
  · next h =>
      rcases hx with hm | he
      · exact hm
      · rw [he]
        exact censusRowMemB_true r l h
  · rcases hx with hm | he
    · exact List.mem_append.mpr (Or.inl hm)
    · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr he))

/-- The step's soundness: every step member was already there or is the
inserted row. -/
theorem censusGenStep_sound (l : List (List Bool)) (r x : List Bool)
    (hm : x ∈ censusGenStep l r) : x ∈ l ∨ x = r := by
  simp only [censusGenStep] at hm
  split at hm
  · exact Or.inl hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (List.mem_singleton.mp hm)

/-! ### 2. THE ROW-LEVEL GENERATOR (the scan's own head family) -/

/-- THE CENSUS ROW GENERATOR (the mint's first-class recursive def): the
census rows' first-occurrence dedup by recursion over the 298 gates. The
def whose structure carries the invariant - the generated family at every
stage is the scan's actual head family's prefix. -/
def censusGenRows : Nat → List (List Bool)
  | 0 => [censusRowAt 0]
  | k+1 => censusGenStep (censusGenRows k) (censusRowAt (k+1))

/-- The recursion's step equation (the proofs' interface). -/
theorem censusGenRows_succ (k : Nat) : censusGenRows (k+1) =
    censusGenStep (censusGenRows k) (censusRowAt (k+1)) := rfl

/-- THE SOUNDNESS INVARIANT (structural, zero decides): every generated
row is a census row. -/
theorem censusGenRows_sound (k : Nat) : ∀ (hs : List Bool), hs ∈ censusGenRows k →
    ∃ i, i ≤ k ∧ hs = censusRowAt i := by
  induction k with
  | zero =>
      intro hs hm
      simp only [censusGenRows] at hm
      rcases List.mem_cons.mp hm with he | hnil
      · exact ⟨0, Nat.le_refl _, he⟩
      · cases hnil
  | succ k ih =>
      intro hs hm
      rw [censusGenRows_succ] at hm
      rcases censusGenStep_sound (censusGenRows k) (censusRowAt (k+1)) hs hm with hm | hm
      · obtain ⟨i, hi, heq⟩ := ih hs hm
        exact ⟨i, Nat.le_succ_of_le hi, heq⟩
      · exact ⟨k+1, Nat.le_refl _, hm⟩

/-- THE COVERAGE INVARIANT (structural, zero decides): every census row
at or below the stage is generated - the generator never loses a row. -/
theorem censusGenRows_cov (k : Nat) : ∀ (j : Nat), j ≤ k →
    censusRowAt j ∈ censusGenRows k := by
  induction k with
  | zero =>
      intro j hj
      have h0 : j = 0 := Nat.le_zero.mp hj
      subst h0
      simp only [censusGenRows]
      exact List.mem_cons.mpr (Or.inl rfl)
  | succ k ih =>
      intro j hj
      rw [censusGenRows_succ]
      simp only [censusGenStep]
      split
      · next hc =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · exact censusRowMemB_true _ _ hc
          · exact ih j (Nat.le_of_lt_succ hlt)
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
        · exact List.mem_append.mpr (Or.inl (ih j (Nat.le_of_lt_succ hlt)))

/-- THE MONOTONICITY INVARIANT (structural, zero decides): the generated
family grows with the recursion - one step. -/
theorem censusGenRows_mono_succ (k : Nat) (x : List Bool) (hm : x ∈ censusGenRows k) :
    x ∈ censusGenRows (k+1) := by
  rw [censusGenRows_succ]
  exact censusGenStep_mem_of (censusGenRows k) (censusRowAt (k+1)) x (Or.inl hm)

/-- The monotonicity invariant, chained (structural, zero decides): the
generated family at `a` is a subset of the generated family at `b` for
every `a ≤ b` - the recursion's stages are nested. -/
theorem censusGenRows_mono (a b : Nat) (hab : a ≤ b) :
    ∀ x, x ∈ censusGenRows a → x ∈ censusGenRows b := by
  induction hab with
  | refl => intro x hmem; exact hmem
  | step hle ih =>
      intro x hmem
      exact censusGenRows_mono_succ _ x (ih x hmem)

/-- The generated family's uniform row shape (structural, zero decides):
every generated row is 16 slots - the G4 invariant slot (1) at the row
level, carried by the soundness invariant. -/
theorem censusGenRows_len16 (k : Nat) : ∀ hs ∈ censusGenRows k, hs.length = 16 := by
  intro hs hm
  obtain ⟨i, _hi, heq⟩ := censusGenRows_sound k hs hm
  rw [heq]
  exact censusRowAt_len i

/-! ### 3. THE GENERATED = LANDED BRIDGE (structural, zero decides) -/

/-- THE BRIDGE, subset direction: every generated row (at the full
domain) is a landed head group - the soundness invariant + the
membership lemmas; NO decide (no eraseDups decide, no literal decide). -/
theorem censusGenRows297_sub_headGroups : ∀ hs, hs ∈ censusGenRows 297 →
    hs ∈ headGroups8s2 := by
  intro hs hm
  obtain ⟨i, _hi, heq⟩ := censusGenRows_sound 297 hs hm
  rw [heq]
  have hmem : atG censusClass8 i ∈ censusClass8 :=
    getD_mem censusClass8 G0 i (by rw [censusClass8_len]; omega)
  exact List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨atG censusClass8 i, hmem, rfl⟩)

/-- THE BRIDGE, cover direction: every landed head group is generated -
the coverage invariant + the membership lemmas; NO decide. -/
theorem headGroups_sub_censusGenRows297 : ∀ hs, hs ∈ headGroups8s2 →
    hs ∈ censusGenRows 297 := by
  intro hs hm
  simp only [headGroups8s2] at hm
  obtain ⟨g, hg, hrow⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
  obtain ⟨i, hi, hgi⟩ := mem_atG hg
  rw [← hgi] at hrow
  have hcov : censusRowAt i ∈ censusGenRows 297 := by
    have hi298 : i < 298 := by rw [censusClass8_len] at hi; exact hi
    exact censusGenRows_cov 297 i (by omega)
  rw [← hrow]
  exact hcov

/-- The generated family covers the BANKED distinct-census-rows literal
(the kernel-checked 154-row bank) - the coverage half of the G4
invariant slot (3), structural, zero decides. -/
theorem DLit_sub_censusGenRows297 : ∀ hs, hs ∈ censusRows8s2DLit →
    hs ∈ censusGenRows 297 := by
  intro hs hm
  have h2 : hs ∈ (censusClass8.map censusRow8s2).eraseDups := by
    rw [censusRows8s2D_eq_lit]
    exact hm
  exact headGroups_sub_censusGenRows297 hs h2

/-- The generated family's members all sit in the banked 154-row literal
- the soundness route through the LANDED kernel-checked tie-in. -/
theorem censusGenRows297_sub_DLit : ∀ hs, hs ∈ censusGenRows 297 →
    hs ∈ censusRows8s2DLit := by
  intro hs hm
  have h1 : hs ∈ headGroups8s2 := censusGenRows297_sub_headGroups hs hm
  simp only [headGroups8s2] at h1
  rw [← censusRows8s2D_eq_lit]
  exact h1

/-- Every census row is generated (the coverage at the full domain). -/
theorem censusRow_cov_297 (i : Nat) (hi : i < 298) : censusRowAt i ∈ censusGenRows 297 :=
  censusGenRows_cov 297 i (by omega)

/-- Every census row sits in the banked 154-row literal (the generated
family covers the kernel-checked census). -/
theorem censusRowAt_mem_DLit (i : Nat) (hi : i < 298) : censusRowAt i ∈ censusRows8s2DLit :=
  censusGenRows297_sub_DLit (censusRowAt i) (censusRow_cov_297 i hi)

/-! ### 4. THE SCAN'S FORALL-FORM OVER THE GENERATED FAMILY (the
invariant certified) -/

/-- **THE GROUP-SCAN'S FORALL-FORM OVER THE GENERATED FAMILY (THE
INVARIANT):** every row of the generated census family (at the full
domain) carries the corrected 8s2 group-scan - no compatible p-silent
rest pair. Structural: the generated=landed bridge + the LANDED
certified scan mass; ZERO new decides - the 88804-pair product is never
decided here. -/
theorem scan_gen_full : ∀ hs ∈ censusGenRows 297,
    restGroups8s2.all (scanPred8s2f2 hs) = true := by
  intro hs hm
  exact List.all_eq_true.mp scanAll8s2f2 hs (censusGenRows297_sub_headGroups hs hm)

/-- The invariant at EVERY prefix stage of the recursion (the forall-form
over the generated family at all stages, by the monotonicity invariant):
for every `k ≤ 297`, every row of `censusGenRows k` carries the scan. -/
theorem scan_gen_all (k : Nat) (hk : k ≤ 297) :
    ∀ hs ∈ censusGenRows k, restGroups8s2.all (scanPred8s2f2 hs) = true :=
  fun hs hm => scan_gen_full hs (censusGenRows_mono k 297 hk hs hm)

/-- **THE GENERATED-CENSUS INVARIANT AS A FIRST-CLASS PREDICATE (the
rows):** a row family is generated iff it IS the generator's fixed point
at the window's full domain - the G4 statement's
`CensusFamilyGenerated`'s honest rows-level specialization at the 8s2
window (the G4 def's own placeholder stays owned by the sibling ports). -/
def CensusRowsGenerated (rows : List (List Bool)) : Prop :=
  rows = censusGenRows 297

/-- **THE SCAN UNIVERSAL OVER THE GENERATED FAMILY (the invariant as a
first-class implication):** the generated census family carries the
corrected group-scan at every member. -/
theorem scan_universal_of_rows_generated (rows : List (List Bool))
    (hgen : CensusRowsGenerated rows) :
    ∀ hs ∈ rows, restGroups8s2.all (scanPred8s2f2 hs) = true := by
  rw [CensusRowsGenerated] at hgen
  subst hgen
  exact scan_gen_full

/-! ### 5. THE GATE-LEVEL GENERATOR (the `Nat -> List MidRich` shape) -/

/-- THE CENSUS GATE GENERATOR: the census class's prefix by recursion -
the `censusGen : Nat -> List MidRich`-shape def the G4 statement's
`heads : List MidRich` binds. -/
def censusGenGates : Nat → List MidRich
  | 0 => [atG censusClass8 0]
  | k+1 => censusGenGates k ++ [atG censusClass8 (k+1)]

/-- The recursion's step equation. -/
theorem censusGenGates_succ (k : Nat) : censusGenGates (k+1) =
    censusGenGates k ++ [atG censusClass8 (k+1)] := rfl

/-- The gate generator's coverage invariant (structural, zero decides). -/
theorem censusGenGates_cov (k : Nat) : ∀ (j : Nat), j ≤ k →
    atG censusClass8 j ∈ censusGenGates k := by
  induction k with
  | zero =>
      intro j hj
      have h0 : j = 0 := Nat.le_zero.mp hj
      subst h0
      simp only [censusGenGates]
      exact List.mem_cons.mpr (Or.inl rfl)
  | succ k ih =>
      intro j hj
      rw [censusGenGates_succ]
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      · exact List.mem_append.mpr (Or.inl (ih j (Nat.le_of_lt_succ hlt)))

/-- The gate generator's soundness invariant (structural, zero decides). -/
theorem censusGenGates_sound (k : Nat) : ∀ (g : MidRich), g ∈ censusGenGates k →
    ∃ i, i ≤ k ∧ g = atG censusClass8 i := by
  induction k with
  | zero =>
      intro g hm
      simp only [censusGenGates] at hm
      rcases List.mem_cons.mp hm with he | hnil
      · exact ⟨0, Nat.le_refl _, he⟩
      · cases hnil
  | succ k ih =>
      intro g hm
      rw [censusGenGates_succ] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨i, hi, heq⟩ := ih g hm
        exact ⟨i, Nat.le_succ_of_le hi, heq⟩
      · exact ⟨k+1, Nat.le_refl _, List.mem_singleton.mp hm⟩

/-- The gate generator's length invariant (structural, zero decides). -/
theorem censusGenGates_len (k : Nat) : (censusGenGates k).length = k + 1 := by
  induction k with
  | zero => simp only [censusGenGates]; simp
  | succ k ih =>
      rw [censusGenGates_succ]
      simp only [List.length_append, ih]
      simp

/-- **THE GENERATED-CENSUS INVARIANT AS A FIRST-CLASS PREDICATE (the
gates):** a head family is generated iff it IS the gate generator's
recursion's output at the full domain. -/
def CensusGatesGenerated (heads : List MidRich) : Prop :=
  heads = censusGenGates 297

/-- **THE SCAN UNIVERSAL OVER THE GENERATED GATE FAMILY:** every
generated gate's census row carries the corrected group-scan - the
forall-form over the `Nat -> List MidRich`-shape family (the pre-dedup
gate family; the dedup is the rows family's own recursion). -/
theorem scan_universal_of_gates_generated (heads : List MidRich)
    (hgen : CensusGatesGenerated heads) :
    ∀ g ∈ heads, restGroups8s2.all (scanPred8s2f2 (censusRow8s2 g)) = true := by
  rw [CensusGatesGenerated] at hgen
  subst hgen
  intro g hg
  obtain ⟨i, hi, heq⟩ := censusGenGates_sound 297 g hg
  subst heq
  exact scan_gen_full (censusRowAt i) (censusRow_cov_297 i (by omega))

/-- The scan forall-form over the generated gate family at every prefix
stage (structural, zero decides). -/
theorem scan_gates_gen_all (k : Nat) (hk : k ≤ 297) :
    ∀ g ∈ censusGenGates k, restGroups8s2.all (scanPred8s2f2 (censusRow8s2 g)) = true := by
  intro g hg
  obtain ⟨i, hi, heq⟩ := censusGenGates_sound k g hg
  subst heq
  have hcov : censusRowAt i ∈ censusGenRows 297 :=
    censusRow_cov_297 i (by omega)
  exact scan_gen_full (censusRowAt i) hcov

end B5Q

/- The axiom audit (the discipline: every new theorem audited).
   MEASURED PROFILE CLASSES (probes 3-6, logs cgens_probe3..probe6.log):
   1. [propext]-pure: the mint's OWN chain - the choice-free substrate
      (censusBeqB/censusRowEqB/censusRowMemB + bridges), the step lemmas,
      censusGenStep_mem_of/sound. ZERO Classical, ZERO Quot.sound.
   2. [propext, Quot.sound]: the decide/simp/omega-touching theorems
      (censusClass8_len's decide; censusRowAt_len's simp over the cert8s2
      literal; the recursion invariants' omega) - the tactic machinery's
      own kernel footprint, the landed norm.
   3. [propext, Classical.choice, Quot.sound]: the generated=landed
      bridge and the scan forall-forms. NAMED SOURCE (probe6): the
      Classical.choice is NOT minted here - it enters ONLY through the
      LANDED environment's own membership machinery for eraseDups
      (List.mem_eraseDups, classical on this toolchain: probe6's
      memEraseMpr/mpProbe) and the corpus's banked mem_atG - both
      unavoidable in any bridge through the landed headGroups8s2 (the
      eraseDups def's own body carries the classical DecidableEq
      instance: no choice-free route exists through it; probe3's
      content-free by_cases on `r ∈ l` already carries choice). The
      corpus's NAMED LEGITIMATE DEPENDENCY (run 694).
   NO sorryAx, NO ofReduceBool. The mint consumes ZERO new decides. -/

#print axioms B5Q.censusClass8_len
#print axioms B5Q.censusRowAt_len
#print axioms B5Q.censusBeqB_true
#print axioms B5Q.censusBeqB_self
#print axioms B5Q.censusRowEqB_true
#print axioms B5Q.censusRowEqB_refl
#print axioms B5Q.censusRowEqB_of_eq
#print axioms B5Q.censusRowMemB_true
#print axioms B5Q.censusRowMemB_of_mem
#print axioms B5Q.censusGenStep_mem_of
#print axioms B5Q.censusGenStep_sound
#print axioms B5Q.censusGenRows_sound
#print axioms B5Q.censusGenRows_cov
#print axioms B5Q.censusGenRows_mono_succ
#print axioms B5Q.censusGenRows_mono
#print axioms B5Q.censusGenRows_len16
#print axioms B5Q.censusGenRows297_sub_headGroups
#print axioms B5Q.headGroups_sub_censusGenRows297
#print axioms B5Q.DLit_sub_censusGenRows297
#print axioms B5Q.censusGenRows297_sub_DLit
#print axioms B5Q.censusRow_cov_297
#print axioms B5Q.censusRowAt_mem_DLit
#print axioms B5Q.scan_gen_full
#print axioms B5Q.scan_gen_all
#print axioms B5Q.scan_universal_of_rows_generated
#print axioms B5Q.censusGenGates_cov
#print axioms B5Q.censusGenGates_sound
#print axioms B5Q.censusGenGates_len
#print axioms B5Q.scan_universal_of_gates_generated
#print axioms B5Q.scan_gates_gen_all
