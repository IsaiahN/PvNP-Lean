import LeanReceipts.Statement

/-!
# Q5LiftProbe — the padding-lift substrate's PROBE (the fiddliest lemmas first)

(1) `parseLenF_pad`: the padding-invariance of the SUCCESSFUL decodes — the parse of
`s` succeeding at fuel `fuel` implies the parse of `s ++ zeros m` at the fuel
`fuel + m` returns the SAME `(f, j)`. THE F-CLASS MECHANISM'S MIRROR: the failed
decodes are NOT covered (the padding can complete them — the Q11 width-flip's
obstruction — hence the success-hypothesis's exactness).
(2) `termSat_append`: the term-sat's split at the coordinate boundary.
(3) The tail lemmas: the padding-tail's termSat on `zeros m` is false iff the tail
contains a `one` literal (the tail-dichotomy's two sides).
(4) `parseLenF_fuel_bound`: the successful parse consumes at most the string's
length (the AND/OR arms' drop-arithmetic's input).

NO P VS NP CLAIM.
-/

/-- THE PADDING-INVARIANCE OF THE SUCCESSFUL DECODES: if the greedy parse of `s`
succeeds at `fuel` (returning `(f, j)`), then the parse of `s ++ zeros m` at the
fuel `fuel + m` returns the same `(f, j)` — the zero-padding never changes a
successful decode (the F-class mechanism's exact complement: the FAILED decodes
may complete at wider windows — not covered by this lemma, by design). -/
theorem parseLenF_pad (fuel : Nat) :
    ∀ (s : List Bool) (m : Nat) (f : Form) (j : Nat),
      parseLenF fuel s = some (f, j) →
      parseLenF (fuel + m) (s ++ zeros m) = some (f, j) := by
  induction fuel with
  | zero =>
      intro s m f j h
      simp only [parseLenF] at h
      exact absurd h (by simp)
  | succ k ih =>
      intro s m f j h
      revert h
      cases m with
      | zero =>
          intro h
          simpa [parseLenF, zeros, List.append_nil, Nat.add_zero] using h
      | succ m' =>
          intro h
          cases s with
          | nil => simp [parseLenF] at h
          | cons b1 tl1 =>
              cases b1 with
              | false =>
                  cases tl1 with
                  | nil => simp [parseLenF] at h
                  | cons b2 tl2 =>
                      cases b2 with
                      | false =>
                          simp only [parseLenF, List.cons_append, Nat.add_succ,
                            Nat.succ_add, Nat.add_zero, zeros, List.replicate_succ,
                            List.cons_append] at h ⊢
                          obtain ⟨rfl⟩ := h
                          rfl
                      | true =>
                          simp only [parseLenF, List.cons_append, Nat.add_succ,
                            Nat.succ_add, Nat.add_zero, zeros, List.replicate_succ,
                            List.cons_append] at h ⊢
                          obtain ⟨rfl⟩ := h
                          rfl
              | true =>
                  cases tl1 with
                  | nil => simp [parseLenF] at h
                  | cons b2 tl2 =>
                      cases b2 with
                      | false =>
                          -- the NOT arm: the inner parse's IH
                          simp only [parseLenF, List.cons_append, Nat.add_succ,
                            Nat.succ_add, Nat.add_zero, zeros, List.replicate_succ,
                            List.cons_append] at h ⊢
                          split at h
                          · rename_i g k' hg
                            have hg' := ih tl2 (succ m') g k' hg
                            rw [hg']
                            exact h
                          · exact absurd h (by simp)
                      | true =>
                          cases tl2 with
                          | nil => simp [parseLenF] at h
                          | cons b3 tl3 =>
                              cases b3 with
                              | false =>
                                  -- the AND arm: the two inner parses' IHs
                                  simp only [parseLenF, List.cons_append, Nat.add_succ,
                                    Nat.succ_add, Nat.add_zero, zeros,
                                    List.replicate_succ, List.cons_append] at h ⊢
                                  split at h
                                  · rename_i g1 k1 hg1
                                    split at h
                                    · rename_i g2 k2 hg2
                                      have hg1' := ih tl3 (succ m') g1 k1 hg1
                                      have hlen1 : k1 ≤ tl3.length := by
                                        have hb := parseLenF_fuel_bound k tl3 g1 k1 hg1
                                        omega
                                      have hd := List.drop_append_of_le (h := hlen1)
                                      rw [hd]
                                      simp only [zeros, List.replicate_succ,
                                        List.cons_append]
                                      have hg2' := ih (tl3.drop k1) (succ m') g2 k2 hg2
                                      rw [hg2']
                                      simp
                                    · exact absurd h (by simp)
                                  · exact absurd h (by simp)
                              | true =>
                                  -- the OR arm: the AND's mirror
                                  simp only [parseLenF, List.cons_append, Nat.add_succ,
                                    Nat.succ_add, Nat.add_zero, zeros,
                                    List.replicate_succ, List.cons_append] at h ⊢
                                  split at h
                                  · rename_i g1 k1 hg1
                                    split at h
                                    · rename_i g2 k2 hg2
                                      have hg1' := ih tl3 (succ m') g1 k1 hg1
                                      have hlen1 : k1 ≤ tl3.length := by
                                        have hb := parseLenF_fuel_bound k tl3 g1 k1 hg1
                                        omega
                                      have hd := List.drop_append_of_le (h := hlen1)
                                      rw [hd]
                                      simp only [zeros, List.replicate_succ,
                                        List.cons_append]
                                      have hg2' := ih (tl3.drop k1) (succ m') g2 k2 hg2
                                      rw [hg2']
                                      simp
                                    · exact absurd h (by simp)
                                  · exact absurd h (by simp)

/-- THE PARSE'S CONSUMED-LENGTH BOUND: a successful parse at `fuel` consumes at
most the string's length (the AND/OR arms' drop-arithmetic's input). -/
theorem parseLenF_fuel_bound (fuel : Nat) :
    ∀ (s : List Bool) (f : Form) (j : Nat),
      parseLenF fuel s = some (f, j) → j ≤ s.length := by
  induction fuel with
  | zero =>
      intro s f j h
      simp only [parseLenF] at h
      exact absurd h (by simp)
  | succ k ih =>
      intro s f j h
      revert h
      cases s with
      | nil => intro h; simp [parseLenF] at h
      | cons b1 tl1 =>
          cases b1 with
          | false =>
              cases tl1 with
              | nil => intro h; simp [parseLenF] at h
              | cons b2 tl2 =>
                  cases b2 with
                  | false =>
                      intro h
                      simp only [parseLenF] at h
                      obtain ⟨rfl⟩ := h
                      simp
                  | true =>
                      cases tl2 with
                      | nil => intro h; simp [parseLenF] at h
                      | cons b3 tl3 =>
                          intro h
                          simp only [parseLenF] at h
                          obtain ⟨rfl⟩ := h
                          simp
          | true =>
              cases tl1 with
              | nil => intro h; simp [parseLenF] at h
              | cons b2 tl2 =>
                  cases b2 with
                  | false =>
                      -- the NOT arm
                      intro h
                      simp only [parseLenF] at h
                      split at h
                      · rename_i g k' hg
                        have hb := ih tl2 g k' hg
                        obtain ⟨rfl⟩ := h
                        simp only [List.length_cons]
                        omega
                      · simp at h
                  | true =>
                      cases tl2 with
                      | nil => intro h; simp [parseLenF] at h
                      | cons b3 tl3 =>
                          cases b3 with
                          | false =>
                              -- the AND arm
                              intro h
                              simp only [parseLenF] at h
                              split at h
                              · rename_i g1 k1 hg1
                                split at h
                                · rename_i g2 k2 hg2
                                  have hb1 := ih tl3 g1 k1 hg1
                                  have hb2 := ih (tl3.drop k1) g2 k2 hg2
                                  obtain ⟨rfl⟩ := h
                                  have hdz : (tl3.drop k1).length ≤ tl3.length := by
                                    rw [List.length_drop]; omega
                                  simp only [List.length_cons]
                                  omega
                                · simp at h
                              · simp at h
                          | true =>
                              -- the OR arm: the AND's mirror
                              intro h
                              simp only [parseLenF] at h
                              split at h
                              · rename_i g1 k1 hg1
                                split at h
                                · rename_i g2 k2 hg2
                                  have hb1 := ih tl3 g1 k1 hg1
                                  have hb2 := ih (tl3.drop k1) g2 k2 hg2
                                  obtain ⟨rfl⟩ := h
                                  have hdz : (tl3.drop k1).length ≤ tl3.length := by
                                    rw [List.length_drop]; omega
                                  simp only [List.length_cons]
                                  omega
                                · simp at h
                              · simp at h

/-- THE TERM-SAT SPLIT: the term-sat over the concatenated term and input splits
at the coordinate boundary (the lengths aligned). -/
theorem termSat_append (t u : List Lit) (x y : List Bool) (h : t.length = x.length) :
    termSat (t ++ u) (x ++ y) = termSat t x && termSat u y := by
  induction t generalizing x with
  | nil =>
      cases x with
      | nil => simp [termSat, Bool.true_and]
      | cons b bs => simp [termSat] at h; omega
  | cons l ls ih =>
      cases x with
      | nil => simp [termSat] at h; omega
      | cons b bs =>
          have hlen : ls.length = bs.length := by
            simp only [List.length_cons] at h; omega
          rw [ih bs hlen]
          simp [termSat]

/-- THE TAIL-DICHOTOMY, refusing side: a padding-tail containing a `one` literal
covers no all-zero input. -/
theorem termSat_zeros_false_of_one (u : List Lit) (m : Nat) (hm : u.length = m)
    (h : Lit.one ∈ u) : termSat u (zeros m) = false := by
  induction u generalizing m with
  | nil => simp [termSat] at h
  | cons l us ih =>
      cases m with
      | zero => simp at hm
      | succ m' =>
          have hz : zeros (m' + 1) = false :: zeros m' := by
            simp [zeros, List.replicate_succ]
          have hlen : us.length = m' := by
            simp only [List.length_cons] at hm; omega
          cases l with
          | zero =>
              simp only [hz, termSat, litSat]
              simp only [List.mem_cons] at h
              rcases h with he | hus
              · exact absurd he (by simp)
              · exact ih m' hlen hus
          | one =>
              simp only [hz, termSat, litSat]
              simp
          | any =>
              simp only [hz, termSat, litSat]
              simp only [List.mem_cons] at h
              rcases h with he | hus
              · exact absurd he (by simp)
              · exact ih m' hlen hus

/-- THE TAIL-DICHOTOMY, accepting side: a padding-tail of `zero`/`any` literals
covers the all-zero input. -/
theorem termSat_zeros_true_of_gentle (u : List Lit) (m : Nat) (hm : u.length = m)
    (h : ∀ l ∈ u, l = Lit.any ∨ l = Lit.zero) : termSat u (zeros m) = true := by
  induction u generalizing m with
  | nil => simp [termSat]
  | cons l us ih =>
      cases m with
      | zero => simp at hm
      | succ m' =>
          have hz : zeros (m' + 1) = false :: zeros m' := by
            simp [zeros, List.replicate_succ]
          have hlen : us.length = m' := by
            simp only [List.length_cons] at hm; omega
          simp only [hz, termSat]
          have hl := h l (List.mem_cons.mpr (Or.inl rfl))
          rcases hl with he | he
          · simp only [he, litSat]
          · simp only [he, litSat]
          rw [ih m' hlen (fun l2 hl2 => h l2 (List.mem_cons_of_mem _ hl2))]
          simp

#print axioms parseLenF_pad
#print axioms parseLenF_fuel_bound
#print axioms termSat_append
#print axioms termSat_zeros_false_of_one
#print axioms termSat_zeros_true_of_gentle
