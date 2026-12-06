import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QS2PortA

/-!
# B5QWL62RestCov — THE REST HALF OF THE TRANSFER AT THE SIX SIGNATURE POINTS

The OR-pair coverage at the 6s2 window's SIG level: for every two census
gates, some KEPT rest's signature row equals the componentwise OR of the two
gates' signature rows. Two kernel checks, BOTH verified on paper first
(PowerShell over the literal sig data):

- `orSigGrp6s2_true` (decideA): every OR of two head-group signatures IS a
  rest-group signature — 34 x 34 = 1156 group pairs, ZERO violations;
- `grpRep6s2_true` (decideB): every one of the 57 rest-group signatures is
  some kept rest's signature — the idxZip walk over the 6747 kept sigs,
  one bounded decide per group (memory-safe: no deep decide).

The composition `restSigCov62` lifts both to the census indices. The full
64-input OR-pair coverage (the ~2·10^10-step decide) is NOT staged — nothing
banked consumes it; the six signature points are what every banked consumer
reads (named, not glossed). NO P VS NP CLAIM.
-/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The componentwise OR of two 6-row signatures. -/
def zipOr6 (x y : List Bool) : List Bool :=
  [x.getD 0 false || y.getD 0 false,
   x.getD 1 false || y.getD 1 false,
   x.getD 2 false || y.getD 2 false,
   x.getD 3 false || y.getD 3 false,
   x.getD 4 false || y.getD 4 false,
   x.getD 5 false || y.getD 5 false]

theorem zipOr6_getD (x y : List Bool) (t : Nat) (ht : t < 6) :
    (zipOr6 x y).getD t false = (x.getD t false || y.getD t false) := by
  interval_cases t <;> rfl

/-- The idxZip reverse-membership (the member's index reads back the getD). -/
theorem idxFrom_mem_rev {α : Type} (d : α) : ∀ (l : List α) (k i : Nat) (x : α),
    (i, x) ∈ idxFrom d k l → ∃ j, i = k + j ∧ j < l.length ∧ l.getD j d = x := by
  intro l
  induction l generalizing k with
  | nil =>
    intro k i x hx
    simp only [idxFrom, List.mem_nil] at hx
    exact absurd hx (by simp)
  | cons y ys ih =>
    intro k i x hx
    simp only [idxFrom, List.mem_cons] at hx
    rcases hx with he | hx'
    · have h1 : i = k := congrArg Prod.fst he
      have h2 : x = y := congrArg Prod.snd he
      subst h1
      subst h2
      exact ⟨0, rfl, by simp, rfl⟩
    · obtain ⟨j, hij, hjl, hjget⟩ := ih (k + 1) i x hx'
      exact ⟨j + 1, by omega, by simp only [List.length_cons] at hjl ⊢; omega,
        by simp only [List.getD_cons_succ]; exact hjget⟩

theorem idxZip_mem_rev {α : Type} (d : α) : ∀ (l : List α) (i : Nat) (x : α),
    (i, x) ∈ idxZip d l → i < l.length ∧ l.getD i d = x := by
  intro l i x hx
  obtain ⟨j, hij, hjl, hjget⟩ := idxFrom_mem_rev d l 0 i x hx
  refine ⟨by rw [hij]; exact hjl, hjget⟩

/-! #### decideA: the OR-closure at the group level (paper-verified: 0/1156) -/

theorem orSigGrp6s2_true : ∀ gi : Nat, gi < headSigGrp6.length → ∀ gj : Nat,
    gj < headSigGrp6.length →
      zipOr6 (headSigGrp6.getD gi []) (headSigGrp6.getD gj []) ∈ restSigGrp6s2 := by
  have hlen : headSigGrp6.length = 34 := by decide
  intro gi hgi gj hgj
  rw [hlen] at hgi hgj
  interval_cases gi <;> interval_cases gj <;> decide

/-! #### decideB: every rest-group signature is a kept rest's signature -/

/-- The kept-index search for one rest group (the idxZip walk, O(6747) per
group — bounded decides only, memory-safe). -/
def grpRep6s2 (r : Nat) : Bool :=
  (idxZip ([] : List Bool) restSig6s2).any
    (fun e => e.2 == restSigGrp6s2.getD r [])

theorem grpRep6s2_true : ∀ r : Nat, r < restSigGrp6s2.length → grpRep6s2 r = true := by
  have hlen : restSigGrp6s2.length = 57 := by decide
  intro r hr
  rw [hlen] at hr
  interval_cases r
  all_goals decide

theorem grpRep6s2_extract (r : Nat) (hr : r < restSigGrp6s2.length) :
    ∃ k, k < restIdx6s2.length ∧ restSig6s2.getD k [] = restSigGrp6s2.getD r [] := by
  have hz := grpRep6s2_true r hr
  obtain ⟨e, hem, heth⟩ := List.any_eq_true.mp hz
  obtain ⟨k, hkl, hkeq⟩ := idxZip_mem_rev ([] : List Bool) restSig6s2 e.1 e.2 hem
  refine ⟨e.1, ?_, ?_⟩
  · rw [restSig6s2_len]; rw [← restIdx6s2_len]; exact hkl
  · rw [← hkeq]
    exact beq_iff_eq.mp heth

/-! #### THE COMPOSITION: the OR-pair coverage at the census indices -/

/-- **THE REST HALF OF THE TRANSFER AT THE SIG LEVEL (PROVEN):** for every two
census gates there is a kept rest whose signature rows equal the componentwise
OR of the two gates' signature rows — decideA at the group level + decideB's
kept-index extraction + the banked head coverage. -/
theorem restSigCov62 : ∀ i : Nat, i < censusClass6.length → ∀ j : Nat,
    j < censusClass6.length →
    ∃ k, k < restIdx6s2.length ∧
      ∀ t : Nat, t < 6 → (restSig6s2.getD k []).getD t false
        = ((headSig6.getD i []).getD t false || (headSig6.getD j []).getD t false) := by
  intro i hi j hj
  have hsi : headSig6.getD i [] ∈ headSigGrp6 :=
    of_decide_eq_true
      (all_atD (fun hs => decide (hs ∈ headSigGrp6)) headSig6 [] headCov6_true i hi)
  have hsj : headSig6.getD j [] ∈ headSigGrp6 :=
    of_decide_eq_true
      (all_atD (fun hs => decide (hs ∈ headSigGrp6)) headSig6 [] headCov6_true j hj)
  obtain ⟨gi, hgil, hgi⟩ := mem_getD (d := ([] : List Bool)) hsi
  obtain ⟨gj, hgjl, hgj⟩ := mem_getD (d := ([] : List Bool)) hsj
  have hmem := orSigGrp6s2_true gi hgil gj hgjl
  rw [hgi, hgj] at hmem
  obtain ⟨r, hrl, hre⟩ := mem_getD (d := ([] : List Bool)) hmem
  obtain ⟨k, hkl, hkeq⟩ := grpRep6s2_extract r hrl
  refine ⟨k, hkl, ?_⟩
  rw [hkeq, ← hre]
  intro t ht
  exact zipOr6_getD (headSig6.getD i []) (headSig6.getD j []) t ht

end B5Q
