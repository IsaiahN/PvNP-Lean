from pathlib import Path

content = """import LeanReceipts.Rung12w

theorem digit_mod (m2 d : Nat) (hd : d < 3) : (3 * m2 + d) % 3 = d := by omega
theorem digit_div (m2 d : Nat) (hd : d < 3) : (3 * m2 + d) / 3 = m2 := by omega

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
        obtain \u27e8m2, hm2\u27e9 := ih rest hlen2
        cases lit with
        | zero =>
          refine Exists.intro (3 * m2) ?_
          simp [patOf, hm2, digit_mod m2 0 (by omega), digit_div m2 0 (by omega), litOf]
        | one =>
          refine Exists.intro (3 * m2 + 1) ?_
          simp [patOf, hm2, digit_mod m2 1 (by omega), digit_div m2 1 (by omega), litOf]
        | any =>
          refine Exists.intro (3 * m2 + 2) ?_
          simp [patOf, hm2, digit_mod m2 2 (by omega), digit_div m2 2 (by omega), litOf]
  intro t hlen
  exact gen 10 t hlen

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
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_ge j (lo + 2^f) with hj | hj
    · exact ih j h1 hj
    · exact ih (j - 2^f) (by omega) (by omega)

theorem foldl_acc_mono (f g : List (List Bool × Nat) -> Nat) :
    forall (l : List (List Bool × Nat)) (acc acc2 : Nat),
    acc <= acc2 -> (l.foldl (fun a pr => a + f pr) acc) <= (l.foldl (fun a pr => a + g pr) acc2) := by
  intro l
  induction l with
  | nil => intro acc acc2 _; omega
  | cons pr rest ih =>
    intro acc acc2 hle
    simp only [List.foldl_cons]
    exact ih (acc + f pr) (acc2 + g pr) (by omega)

theorem foldl_le_of_pointwise (f g : List (List Bool × Nat) -> Nat) :
    forall (l : List (List Bool × Nat)) (acc : Nat),
    (forall pr, pr ∈ l -> f pr <= g pr) ->
    (l.foldl (fun a pr => a + f pr) acc) <= (l.foldl (fun a pr => a + g pr) acc) := by
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons pr rest ih =>
    intro acc h
    have hpr := h pr (List.mem_cons_self _ _)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    have hcross := foldl_acc_mono f g rest (acc + f pr) (acc + g pr) (by omega)
    exact hcross

theorem load12_eq_loadSingle (t : List Lit) : load12 t = loadSingle t := rfl
"""
p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
p.write_text(content, encoding='utf-8')
print('fresh scratch written:', len(content.split(chr(10))), 'lines')
