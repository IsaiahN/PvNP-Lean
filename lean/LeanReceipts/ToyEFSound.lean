import LeanReceipts.ToyEF

/-!
# ToyEFSound — the toy-EF system's soundness, both readings (piece (c)'s mass argument)

THE TWO SOUNDNESS THEOREMS, by structural induction on the proof objects:

- `toyef_sound`: every toy-EF-provable sequent is valid under the DEFINED reading
  (`evalE`: `eR f` means `f`). The defAx cases are where the extension's defining
  equations discharge: `evalE (eR f)` and `evalE f` are the same value by definition.
- `toyfrege_sound`: every proof in the EXTENSION-FREE FRAGMENT is valid under the FREE
  reading (`evalFreeE`: `eR f` is an uninterpreted atom, valued by `v`). THIS is the
  separation's mass argument: the fragment proves only sequents valid under EVERY
  valuation of the named forms — the invalidity of the target under one explicit
  valuation then forbids any fragment proof at all.

The disjunction-shape bookkeeping follows the sequent rules' premise-conclusion shapes
exactly (note: the multi-premise induction cases bind all fields before the IHs). No
kernel decides. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem toyef_sound : ∀ {Γ Δ : List EForm} (p : ToyEFProof Γ Δ), SeqValid evalE Γ Δ := by
  intro Γ Δ p
  induction p with
  | ax Γ Δ f h1 h2 =>
    intro v x y
    by_cases h : evalE v x y f = false
    · exact Or.inl ⟨f, h1, h⟩
    · have ht : evalE v x y f = true := by
        cases hb : evalE v x y f with
        | true => rfl
        | false => exact absurd hb h
      exact Or.inr ⟨f, h2, ht⟩
  | lfls Γ Δ =>
    intro v x y
    exact Or.inl ⟨EForm.eF, List.mem_cons_self, by simp [evalE]⟩
  | lneg Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        have hval : evalE v x y (EForm.eN f) = false := by simp [evalE, hfd]
        exact Or.inl ⟨EForm.eN f, List.mem_cons_self, hval⟩
      · exact Or.inr ⟨d, hm, hfd⟩
  | rneg Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · rcases List.mem_cons.mp ha with heq | hm
      · rw [heq] at hfa
        have hval : evalE v x y (EForm.eN f) = true := by simp [evalE, hfa]
        exact Or.inr ⟨EForm.eN f, List.mem_cons_self, hval⟩
      · exact Or.inl ⟨a, hm, hfa⟩
    · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hfd⟩
  | lconj Γ Δ f g p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · rcases List.mem_cons.mp ha with heq | hm
      · rw [heq] at hfa
        exact Or.inl ⟨EForm.eC f g, List.mem_cons_self, by simp [evalE, hfa]⟩
      · rcases List.mem_cons.mp hm with heq2 | hm2
        · rw [heq2] at hfa
          exact Or.inl ⟨EForm.eC f g, List.mem_cons_self, by simp [evalE, hfa]⟩
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm2, hfa⟩
    · exact Or.inr ⟨d, hd, hfd⟩
  | rconj Γ Δ f g p1 p2 ih1 ih2 =>
    intro v x y
    rcases ih1 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        rcases ih2 v x y with ⟨a, ha, hfa⟩ | ⟨d2, hd2, hfd2⟩
        · exact Or.inl ⟨a, ha, hfa⟩
        · rcases List.mem_cons.mp hd2 with heq2 | hm2
          · rw [heq2] at hfd2
            have hval : evalE v x y (EForm.eC f g) = true := by simp [evalE, hfd, hfd2]
            exact Or.inr ⟨EForm.eC f g, List.mem_cons_self, hval⟩
          · exact Or.inr ⟨d2, List.mem_cons_of_mem _ hm2, hfd2⟩
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hm, hfd⟩
  | ldisj Γ Δ f g p1 p2 ih1 ih2 =>
    intro v x y
    by_cases he : evalE v x y (EForm.eO f g) = false
    · exact Or.inl ⟨EForm.eO f g, List.mem_cons_self, he⟩
    · have ht : evalE v x y (EForm.eO f g) = true := by
        cases hb : evalE v x y (EForm.eO f g) with
        | true => rfl
        | false => exact absurd hb he
      have hpair : evalE v x y f = true ∨ evalE v x y g = true :=
        Bool.or_eq_true_iff.mp ht
      rcases hpair with hf | hg
      · rcases ih1 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
        · rcases List.mem_cons.mp ha with heq | hm
          · rw [heq, hf] at hfa
            simp at hfa
          · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm, hfa⟩
        · exact Or.inr ⟨d, hd, hfd⟩
      · rcases ih2 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
        · rcases List.mem_cons.mp ha with heq | hm
          · rw [heq, hg] at hfa
            simp at hfa
          · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm, hfa⟩
        · exact Or.inr ⟨d, hd, hfd⟩
  | rdisj Γ Δ f g p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        have hval : evalE v x y (EForm.eO f g) = true := by simp [evalE, hfd]
        exact Or.inr ⟨EForm.eO f g, List.mem_cons_self, hval⟩
      · rcases List.mem_cons.mp hm with heq2 | hm2
        · rw [heq2] at hfd
          have hval : evalE v x y (EForm.eO f g) = true := by simp [evalE, hfd]
          exact Or.inr ⟨EForm.eO f g, List.mem_cons_self, hval⟩
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hm2, hfd⟩
  | wkl Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
    · exact Or.inr ⟨d, hd, hfd⟩
  | wkr Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hfd⟩
  | cut Γ Δ f p1 p2 ih1 ih2 =>
    intro v x y
    rcases ih1 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        rcases ih2 v x y with ⟨a, ha, hfa⟩ | ⟨d2, hd2, hfd2⟩
        · rcases List.mem_cons.mp ha with heq2 | hm2
          · rw [heq2, hfd] at hfa
            simp at hfa
          · exact Or.inl ⟨a, hm2, hfa⟩
        · exact Or.inr ⟨d2, hd2, hfd2⟩
      · exact Or.inr ⟨d, hm, hfd⟩
  | defAxL Γ Δ f =>
    intro v x y
    by_cases h : evalE v x y f = false
    · exact Or.inl ⟨EForm.eR f, List.mem_cons_self, by simp [evalE, h]⟩
    · have ht : evalE v x y f = true := by
        cases hb : evalE v x y f with
        | true => rfl
        | false => exact absurd hb h
      exact Or.inr ⟨f, List.mem_cons_self, ht⟩
  | defAxR Γ Δ f =>
    intro v x y
    by_cases h : evalE v x y f = false
    · exact Or.inl ⟨f, List.mem_cons_self, h⟩
    · have ht : evalE v x y f = true := by
        cases hb : evalE v x y f with
        | true => rfl
        | false => exact absurd hb h
      exact Or.inr ⟨EForm.eR f, List.mem_cons_self, by simp [evalE, ht]⟩

theorem toyfrege_sound : ∀ {Γ Δ : List EForm} (p : ToyFregeProof Γ Δ),
    SeqValid evalFreeE Γ Δ := by
  intro Γ Δ p
  induction p with
  | ax Γ Δ f h1 h2 =>
    intro v x y
    by_cases h : evalFreeE v x y f = false
    · exact Or.inl ⟨f, h1, h⟩
    · have ht : evalFreeE v x y f = true := by
        cases hb : evalFreeE v x y f with
        | true => rfl
        | false => exact absurd hb h
      exact Or.inr ⟨f, h2, ht⟩
  | lfls Γ Δ =>
    intro v x y
    exact Or.inl ⟨EForm.eF, List.mem_cons_self, by simp [evalFreeE]⟩
  | lneg Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        have hval : evalFreeE v x y (EForm.eN f) = false := by simp [evalFreeE, hfd]
        exact Or.inl ⟨EForm.eN f, List.mem_cons_self, hval⟩
      · exact Or.inr ⟨d, hm, hfd⟩
  | rneg Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · rcases List.mem_cons.mp ha with heq | hm
      · rw [heq] at hfa
        have hval : evalFreeE v x y (EForm.eN f) = true := by simp [evalFreeE, hfa]
        exact Or.inr ⟨EForm.eN f, List.mem_cons_self, hval⟩
      · exact Or.inl ⟨a, hm, hfa⟩
    · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hfd⟩
  | lconj Γ Δ f g p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · rcases List.mem_cons.mp ha with heq | hm
      · rw [heq] at hfa
        exact Or.inl ⟨EForm.eC f g, List.mem_cons_self, by simp [evalFreeE, hfa]⟩
      · rcases List.mem_cons.mp hm with heq2 | hm2
        · rw [heq2] at hfa
          exact Or.inl ⟨EForm.eC f g, List.mem_cons_self, by simp [evalFreeE, hfa]⟩
        · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm2, hfa⟩
    · exact Or.inr ⟨d, hd, hfd⟩
  | rconj Γ Δ f g p1 p2 ih1 ih2 =>
    intro v x y
    rcases ih1 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        rcases ih2 v x y with ⟨a, ha, hfa⟩ | ⟨d2, hd2, hfd2⟩
        · exact Or.inl ⟨a, ha, hfa⟩
        · rcases List.mem_cons.mp hd2 with heq2 | hm2
          · rw [heq2] at hfd2
            have hval : evalFreeE v x y (EForm.eC f g) = true := by
              simp [evalFreeE, hfd, hfd2]
            exact Or.inr ⟨EForm.eC f g, List.mem_cons_self, hval⟩
          · exact Or.inr ⟨d2, List.mem_cons_of_mem _ hm2, hfd2⟩
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hm, hfd⟩
  | ldisj Γ Δ f g p1 p2 ih1 ih2 =>
    intro v x y
    by_cases he : evalFreeE v x y (EForm.eO f g) = false
    · exact Or.inl ⟨EForm.eO f g, List.mem_cons_self, he⟩
    · have ht : evalFreeE v x y (EForm.eO f g) = true := by
        cases hb : evalFreeE v x y (EForm.eO f g) with
        | true => rfl
        | false => exact absurd hb he
      have hpair : evalFreeE v x y f = true ∨ evalFreeE v x y g = true :=
        Bool.or_eq_true_iff.mp ht
      rcases hpair with hf | hg
      · rcases ih1 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
        · rcases List.mem_cons.mp ha with heq | hm
          · rw [heq, hf] at hfa
            simp at hfa
          · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm, hfa⟩
        · exact Or.inr ⟨d, hd, hfd⟩
      · rcases ih2 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
        · rcases List.mem_cons.mp ha with heq | hm
          · rw [heq, hg] at hfa
            simp at hfa
          · exact Or.inl ⟨a, List.mem_cons_of_mem _ hm, hfa⟩
        · exact Or.inr ⟨d, hd, hfd⟩
  | rdisj Γ Δ f g p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        have hval : evalFreeE v x y (EForm.eO f g) = true := by simp [evalFreeE, hfd]
        exact Or.inr ⟨EForm.eO f g, List.mem_cons_self, hval⟩
      · rcases List.mem_cons.mp hm with heq2 | hm2
        · rw [heq2] at hfd
          have hval : evalFreeE v x y (EForm.eO f g) = true := by simp [evalFreeE, hfd]
          exact Or.inr ⟨EForm.eO f g, List.mem_cons_self, hval⟩
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hm2, hfd⟩
  | wkl Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
    · exact Or.inr ⟨d, hd, hfd⟩
  | wkr Γ Δ f p ih =>
    intro v x y
    rcases ih v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hfd⟩
  | cut Γ Δ f p1 p2 ih1 ih2 =>
    intro v x y
    rcases ih1 v x y with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
    · exact Or.inl ⟨a, ha, hfa⟩
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [heq] at hfd
        rcases ih2 v x y with ⟨a, ha, hfa⟩ | ⟨d2, hd2, hfd2⟩
        · rcases List.mem_cons.mp ha with heq2 | hm2
          · rw [heq2, hfd] at hfa
            simp at hfa
          · exact Or.inl ⟨a, hm2, hfa⟩
        · exact Or.inr ⟨d2, hd2, hfd2⟩
      · exact Or.inr ⟨d, hm, hfd⟩
