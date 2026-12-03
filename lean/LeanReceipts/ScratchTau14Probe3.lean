import LeanReceipts.Statement
import LeanReceipts.WeakDual
import LeanReceipts.BridgeAc0R
import Mathlib.Tactic

set_option maxHeartbeats 1000000

/- toy instance: n=3, core = ['100', '010'] (both ON), off = ['000'] (OFF),
   wt = const 1, mass 2 > 1. Triple: (a1, a2, o) with o between. -/

def toyCore : List (List Bool) :=
  [ [true, false, false],
    [false, true, false] ]

def toyOff : List (List Bool) :=
  [ [false, false, false] ]

def toyA : List (List Bool) := toyCore ++ toyOff

def toyWt : List Bool → Nat := fun _ => 1

def btwnOk : List Bool → List Bool → List Bool → Bool
  | [], [], [] => true
  | p :: ps, q :: qs, o :: os => ((o == p || o == q) && btwnOk ps qs os)
  | _, _, _ => false

theorem btwn_of_ok : ∀ (p q o : List Bool), btwnOk p q o = true → WeakDual.Btwn p q o := by
  intro p
  induction p with
  | nil =>
    intro q o h
    cases q with
    | nil =>
      cases o with
      | nil => exact .nil
      | cons c cs => simp [btwnOk] at h
    | cons b bs =>
      cases o with
      | nil => simp [btwnOk] at h
      | cons c cs => simp [btwnOk] at h
  | cons a as ih =>
    intro q o h
    cases q with
    | nil => simp [btwnOk] at h
    | cons b bs =>
      cases o with
      | nil => simp [btwnOk] at h
      | cons c cs =>
        simp only [btwnOk, Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq] at h
        obtain ⟨hve, hrest⟩ := h
        rcases hve with he | he
        · exact .cons (Or.inl he) (ih _ _ hrest)
        · exact .cons (Or.inr he) (ih _ _ hrest)

theorem toy_btwn_ok : btwnOk [true, false, false] [false, true, false] [false, false, false] = true := rfl

theorem toy_wit_mem : [false, false, false] ∈ toyOff := by decide

theorem toy_pairwise : ∀ p ∈ toyCore, ∀ q ∈ toyCore, p ≠ q → ∃ o ∈ toyOff, WeakDual.Btwn p q o := by
  intro p hp
  simp only [toyCore, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · intro q hq hpne
    simp only [toyCore, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hpne
    · exact ⟨[false, false, false], toy_wit_mem, btwn_of_ok _ _ _ toy_btwn_ok⟩
  · intro q hq hpne
    simp only [toyCore, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨[false, false, false], toy_wit_mem,
        btwn_of_ok _ _ _ (by
          show btwnOk [false, true, false] [true, false, false] [false, false, false] = true
          exact rfl)⟩
    · exact absurd rfl hpne

theorem toy_core_on : ∀ a ∈ toyCore, satOfBits a = true :=
  fun a ha => List.all_eq_true.mp (by
    decide : (toyCore.all (fun x => satOfBits x)) = true) a ha

theorem toy_AllOff : WeakDual.AllOff toyOff := by
  intro o ho
  have h := List.all_eq_true.mp (by
    decide : (toyOff.all (fun x => !satOfBits x)) = true) o ho
  cases hb : satOfBits o with
  | false => rfl
  | true => rw [hb] at h; simp at h

theorem toy_core_nodup : toyCore.Nodup := by decide

theorem toy_mass_eq : WeakDual.wtMass toyCore toyWt = 2 := by decide

theorem toy_cert : WeakDual.WeakDualCert toyOff toyCore toyWt 1 := by
  refine ⟨toy_core_on, toy_core_nodup, ?_, toy_pairwise, ?_⟩
  · intro a _
    exact Nat.le_refl 1
  · rw [toy_mass_eq]
    omega

theorem toy_core_mem_A : ∀ a ∈ toyCore, a ∈ toyA := fun a ha => List.mem_append.mpr (Or.inl ha)
theorem toy_off_mem_A : ∀ o ∈ toyOff, o ∈ toyA := fun o ho => List.mem_append.mpr (Or.inr ho)

/-- The toy receipt at s = 1. -/
theorem toy_receipt : B5C.ResistsC toyA 1 := by
  intro terms hlen
  by_cases hadm : ∀ t ∈ terms, WeakDual.admissible t toyOff = true
  · obtain ⟨a, ha, hne⟩ :=
      WeakDual.weak_dual_err_of_cert toyOff toyCore toyWt 1 toy_cert terms hlen hadm
    exact ⟨a, toy_core_mem_A a ha, hne⟩
  · push_neg at hadm
    obtain ⟨t, ht, hnot⟩ := hadm
    simp only [WeakDual.admissible] at hnot
    have hany : toyOff.any (fun o => WeakDual.covers t o) = true := by
      cases hb : toyOff.any (fun o => WeakDual.covers t o) with
      | true => rfl
      | false => rw [hb] at hnot; simp at hnot
    obtain ⟨o, ho, hcov⟩ := List.any_eq_true.mp hany
    have hoff : satOfBits o = false := toy_AllOff o ho
    refine ⟨o, toy_off_mem_A o ho, ?_⟩
    have hfire : termSat t o = true := hcov
    have hf : dnfVal terms o = true := List.any_eq_true.mpr ⟨t, ht, hfire⟩
    rw [hf, hoff]
    simp

theorem toy_unif : ∀ a ∈ toyA, a.length = 3 := by
  intro a ha
  have h := List.all_eq_true.mp (by
    decide : (toyA.all (fun x => x.length == 3)) = true) a ha
  exact beq_iff_eq.mp h

theorem toy_rich : ResistsRich toyA 1 1 3 :=
  resistsRich_of_resistsC 3 toyA 1 0 toy_unif toy_receipt
