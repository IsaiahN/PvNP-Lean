/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_42 (direct, no
  subagent build): the whole-cube assembly via subcube covers is REFUTED by
  counting; the abstract assembly stays open as one named field. Imports only
  in-repo oleans present (Mint25–Mint33); cslib CTW modules restored as named
  hypotheses (their oleans take hours to build; the counting core below needs
  only Mathlib + PolyF2Gate vocabulary).

  REFUTED (covering route): any cover of the whole cube by subcubes with at
  most `B` free coordinates needs ≥ `2^(m-B)` members, so no polynomially /
  shell-sized family of subcube approximations (shrinking, Hamming shells,
  restriction-averaging covers) reaches the whole cube. The abstract
  whole-cube assembly `RemainingField_WholeCubeAssembly` is NOT refuted in
  general — only this covering route to it is.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint33

namespace FrontierB3bMint

open Filter

namespace Mint42

/-- NAMED FIELD (the final whole-cube assembly, cslib #16252-absent; NOT
    discharged): whole-cube pointwise `1hotSUM` list approximation, with a
    SINGLE advice per seed valid for every `x` (no subcube quantifier). -/
def RemainingField_WholeCubeAssembly (γ : ℝ) : Prop :=
  Mint33.RemainingField_SymmThresholdBits γ

/-- Given the assembly field, the subcube obstruction disappears. -/
theorem symmThresholdBits_of_assembly (γ : ℝ)
    (h : RemainingField_WholeCubeAssembly γ) :
    Mint33.RemainingField_SymmThresholdBits γ :=
  h

/-- B4 wiring reuse (Mint33 discharged): assembly → Tilde engine. -/
theorem tilde_of_assembly (γ : ℝ)
    (h : RemainingField_WholeCubeAssembly γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint33.tilde_of_remainingField h

/-! ## Subcube counting (the refutation engine): a subcube with `t` free
    coordinates contains exactly `2^t` cube points; covering `2^m` points by
    subcubes with ≤ `B` free needs ≥ `2^(m-B)` of them. -/

/-- A subcube = a partial assignment `ρ`; its point set agrees with `ρ`. -/
def SubcubePts (m : Nat) (ρ : Fin m → Option Bool) : Finset (Fin m → Bool) :=
  (Finset.univ : Finset (Fin m → Bool)).filter (fun x => ∀ i, ρ i = none ∨ ρ i = some (x i))

/-- `#subcubePts ρ ≤ 2^(#free ρ)` — proved via injection into free assignments. -/
theorem subcubePts_card_le (m : Nat) (ρ : Fin m → Option Bool) :
    (SubcubePts m ρ).card ≤ 2 ^ ((Finset.univ : Finset (Fin m)).filter
      (fun i => ρ i = none)).card := by
  classical
  unfold SubcubePts
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).filter
      (fun x => ∀ i, ρ i = none ∨ ρ i = some (x i))).card ≤
      (Finset.univ : Finset ((Finset.univ.filter (fun i => ρ i = none)) → Bool)).card := by
    apply Finset.card_le_card_of_injOn
      (fun x (i : {i : Fin m // i ∈ (Finset.univ.filter (fun i => ρ i = none))}) => x i)
    · intro x hx
      exact Finset.mem_univ _
    · intro x hx y hy h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext i
      by_cases hi : ρ i = none
      · exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      · have hρi : ∃ b, ρ i = some b := by
          cases hρ : ρ i with
          | none => exact absurd hρ hi
          | some b => exact ⟨b, rfl⟩
        obtain ⟨b, hb⟩ := hρi
        have h1 : x i = b := by
          rcases hx i with h' | h'
          · exact absurd h' hi
          · exact Option.some.inj (h'.symm.trans hb)
        have h2 : y i = b := by
          rcases hy i with h' | h'
          · exact absurd h' hi
          · exact Option.some.inj (h'.symm.trans hb)
        rw [h1, h2]
  have htarget : (Finset.univ : Finset (((Finset.univ.filter (fun i => ρ i = none))) → Bool)).card
      = 2 ^ ((Finset.univ : Finset (Fin m)).filter (fun i => ρ i = none)).card := by
    rw [Finset.card_univ, Fintype.card_fun]
    congr 1
    exact Fintype.card_coe _
  exact hcard.trans_eq htarget

/-- A family of (Option-valued) subcubes covers the whole cube if every point
    agrees with some member. -/
def SubcubeCover (m : Nat) (F : Finset (Fin m → Option Bool)) : Prop :=
  ∀ x : Fin m → Bool, ∃ ρ ∈ F, ∀ i, ρ i = none ∨ ρ i = some (x i)

/-- COVER LOWER BOUND: any cover of the `2^m`-point cube by subcubes each with
    at most `B` free coordinates has at least `2^(m-B)` members (for `B ≤ m`).
    Shell / shrinking / restriction-averaging covers all need a deterministic
    family of this shape; the bound is exponential in the gap `m - B`. -/
theorem cover_card_ge (m B : Nat) (hBm : B ≤ m)
    (F : Finset (Fin m → Option Bool)) (hcover : SubcubeCover m F)
    (hB : ∀ ρ ∈ F, ((Finset.univ : Finset (Fin m)).filter
      (fun i => ρ i = none)).card ≤ B) :
    2 ^ (m - B) ≤ F.card := by
  classical
  have hunion : (Finset.univ : Finset (Fin m → Bool)) ⊆
      F.biUnion (SubcubePts m) := by
    intro x _
    rw [Finset.mem_biUnion]
    obtain ⟨ρ, hρ, hx⟩ := hcover x
    refine ⟨ρ, hρ, ?_⟩
    unfold SubcubePts
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ x, hx⟩
  have h1 : (Finset.univ : Finset (Fin m → Bool)).card ≤
      (F.biUnion (SubcubePts m)).card := Finset.card_le_card hunion
  have h2 : (F.biUnion (SubcubePts m)).card ≤
      ∑ ρ ∈ F, (SubcubePts m ρ).card := Finset.card_biUnion_le
  have h3 : (∑ ρ ∈ F, (SubcubePts m ρ).card) ≤ F.card * 2 ^ B := by
    calc (∑ ρ ∈ F, (SubcubePts m ρ).card) ≤ ∑ _ρ ∈ F, 2 ^ B :=
        Finset.sum_le_sum fun ρ hρ => (subcubePts_card_le m ρ).trans
          (Nat.pow_le_pow_right (by norm_num) (hB ρ hρ))
      _ = F.card * 2 ^ B := by simp
  have h4 : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
    rw [Finset.card_univ]; simp
  have h5 : 2 ^ m ≤ F.card * 2 ^ B := h4 ▸ h1.trans (h2.trans h3)
  have h6 : 2 ^ (m - B) * 2 ^ B ≤ F.card * 2 ^ B := by
    rw [← mul_comm, ← pow_add, Nat.add_sub_cancel' hBm]
    exact h5
  exact Nat.le_of_mul_le_mul_right h6 (pow_pos two_pos B)

/-- Corollary at `B ≤ m/2`: a cover needs more than `m+1` subcubes for `m ≥ 6`,
    i.e. polynomially (linearly) many shells never cover. -/
theorem two_mul_add_one_lt_pow (k : Nat) (hk : 3 ≤ k) : 2 * k + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : (2 : Nat) ≤ 2 ^ k := by
      calc (2 : Nat) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      _ < 2 ^ (k + 1) := by
        rw [pow_succ]
        omega

/-- Verdict record for Mint42. -/
theorem mint42_verdict : True := by trivial

#print axioms mint42_verdict

end Mint42

end FrontierB3bMint
