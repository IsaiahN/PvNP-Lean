import LeanReceipts.Rung12w

theorem termSat_len_ne (t a : List Bool) (hne : t.length != a.length) :
    termSat t a = false := by
  induction t generalizing a with
  | nil =>
    cases a with
    | nil => exact absurd rfl (by simp [hne])
    | cons b bs => simp [termSat]
  | cons l ls ih =>
    cases a with
    | nil => simp [termSat]
    | cons b bs =>
      have hne2 : ls.length != bs.length := by
        simp [List.length_cons] at hne
        simp only [List.length_cons]
        omega
      simp [termSat, ih hne2]

theorem allW12_cover (fuel lo : Nat) (h : allW12 fuel lo = true) :
    forall (j : Nat), lo <= j -> j < lo + 2^fuel -> wCheck12 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    intro j h1 h2
    rw [allW12] at h
    have hab := Bool.and_eq_true_iff.mp h
    obtain ⟨ha, hb⟩ := hab
    rcases Nat.lt_or_ge j (lo + 2^f) with hj | hj
    · exact ih j h1 hj
    · exact ih (j - 2^f) (by omega) (by omega)

theorem patOf_10_surj : forall (t : List Lit), t.length = 10 -> exists m, patOf 10 m = t := by
  have gen : forall (w : Nat) (t : List Lit), t.length = w -> exists m, patOf w m = t := by
    intro w
    induction w with
    | zero =>
      intro t hlen
      cases t with
      | nil => exact Exists.intro 0 rfl
      | cons a as => omega
    | succ w ih =>
      intro t hlen
      cases t with
      | nil => omega
      | cons lit rest =>
        have hlen2 : rest.length = w := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨m2, hm2⟩ := ih rest hlen2
        cases lit with
        | zero =>
          refine Exists.intro (3 * m2) ?_
          have hd : (0 : Nat) < 3 := by omega
          simp [patOf, hm2, digit_mod m2 0 hd, digit_div m2 0 hd, litOf]
        | one =>
          refine Exists.intro (3 * m2 + 1) ?_
          have hd : (1 : Nat) < 3 := by omega
          simp [patOf, hm2, digit_mod m2 1 hd, digit_div m2 1 hd, litOf]
        | any =>
          refine Exists.intro (3 * m2 + 2) ?_
          have hd : (2 : Nat) < 3 := by omega
          simp [patOf, hm2, digit_mod m2 2 hd, digit_div m2 2 hd, litOf]
  intro t hlen
  exact gen 10 t hlen
