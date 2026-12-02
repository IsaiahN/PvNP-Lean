from pathlib import Path

ROOT = Path(r'C:\Users\Admin\Desktop\decode')

# ---------- the ScratchS.lean: the definitive content (the pair-level f/g types) ----------
content = """import LeanReceipts.Rung12w

def loadSingle (t : List Lit) : Nat :=
  (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0

def coveredW12 (terms : List (List Lit)) : Nat :=
  (wpts12.zip wts12).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem load12_eq_loadSingle (t : List Lit) : load12 t = loadSingle t := rfl

theorem foldl_acc_mono (f g : List Bool × Nat → Nat) (h : ∀ pr, f pr ≤ g pr) :
    ∀ (l : List (List Bool × Nat)) (acc acc2 : Nat),
    acc ≤ acc2 → (l.foldl (fun a pr => a + f pr) acc) ≤ (l.foldl (fun a pr => a + g pr) acc2) := by
  intro l acc acc2 hle
  induction l with
  | nil => exact hle
  | cons pr rest ih =>
    simp only [List.foldl_cons]
    have hstep : acc + f pr ≤ acc2 + g pr := by omega
    exact ih (acc + f pr) (acc2 + g pr) hstep

theorem foldl_le_of_pointwise (f g : List Bool × Nat → Nat)
    (hpoint : ∀ pr, f pr ≤ g pr) :
    ∀ (l : List (List Bool × Nat)) (acc : Nat),
    (l.foldl (fun a pr => a + f pr) acc) ≤ (l.foldl (fun a pr => a + g pr) acc) := by
  intro l acc
  induction l generalizing acc with
  | nil => simp
  | cons pr rest ih =>
    simp only [List.foldl_cons]
    have hpr := hpoint pr
    have hrest := ih (acc + f pr)
    have hshift := foldl_acc_mono f g hpoint rest (acc + f pr) (acc + g pr) hstep_ok
    exact hshift

theorem foldl_add (f g : List Bool × Nat → Nat) :
    ∀ (l : List (List Bool × Nat)) (acc : Nat),
    (l.foldl (fun a pr => a + (f pr + g pr)) acc) + acc
      = (l.foldl (fun a pr => a + f pr) acc) + (l.foldl (fun a pr => a + g pr) acc) := by
  intro l acc
  induction l generalizing acc with
  | nil => simp
  | cons pr rest ih =>
    simp only [List.foldl_cons]
    have h := ih (f pr + g pr)
    omega

/-- The pointwise OR-split. -/
theorem or_split (t : List Lit) (rest : List (List Lit)) (pr : List Bool × Nat) :
    (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
      ≤ (if termSat t pr.1 then pr.2 else 0)
       + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
  by_cases h1 : termSat t pr.1
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]

/-- The covered weight of (t :: rest) is at most load12 t plus the covered weight of rest. -/
theorem covered_split (t : List Lit) (rest : List (List Lit)) :
    coveredW12 (t :: rest) ≤ load12 t + coveredW12 rest := by
  unfold coveredW12 load12
  have hpoint : ∀ (pr : List Bool × Nat),
      (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
        ≤ (if termSat t pr.1 then pr.2 else 0)
         + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
    intro pr
    by_cases h1 : termSat t pr.1
    · by_cases h2 : rest.any (fun x => termSat x pr.1)
      · simp [h1, h2]
      · simp [h1, h2]
    · by_cases h2 : rest.any (fun x => termSat x pr.1)
      · simp [h1, h2]
      · simp [h1, h2]
  have hfold := foldl_le_of_pointwise
    (fun pr => (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0))
    (fun pr => ((if termSat t pr.1 then pr.2 else 0) + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0)))
    (wpts12.zip wts12) 0 (fun pr hpr => hpoint pr)
  have hadd := foldl_add (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun x => termSat x pr.1) then pr.2 else 0)) (wpts12.zip wts12)
  simp only [List.any_cons] at hfold
  linarith [hfold, hadd]

/-- THE UNION-BOUND by the terms-induction. -/
theorem covered_le_sum (terms : List (List Lit)) :
    coveredW12 terms ≤ (terms.map load12).sum := by
  induction terms with
  | nil => simp [coveredW12]
  | cons t rest ih =>
    have hsplit := covered_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem termSat_len_ne (t : List Lit) (a : List Bool) (hne : t.length ≠ a.length) :
    termSat t a = false := by
  induction t generalizing a with
  | nil =>
    cases a with
    | nil => exact absurd rfl hne
    | cons b bs => simp [termSat]
  | cons l ls ih =>
    cases a with
    | nil => simp [termSat]
    | cons b bs =>
      have hne2 : ls.length ≠ bs.length := by
        simp only [List.length_cons] at hne
        omega
      simp [termSat, ih bs hne2]

theorem allW12_cover (fuel lo : Nat) (h : allW12 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2^fuel → wCheck12 j = true := by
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
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2^f) hb j (by omega) (by omega)

theorem patOf_10_surj : ∀ (t : List Lit), t.length = 10 → ∃ m, patOf 10 m = t := by
  have gen : ∀ (w : Nat) (t : List Lit), t.length = w → ∃ m, patOf w m = t := by
    intro w
    induction w with
    | zero =>
      intro t hlen
      cases t with
      | nil => exact ⟨0, rfl⟩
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
          refine ⟨3 * m2, ?_⟩
          simp [patOf, hm2, digit_mod m2 0 (by omega), digit_div m2 0 (by omega), litOf]
        | one =>
          refine ⟨3 * m2 + 1, ?_⟩
          simp [patOf, hm2, digit_mod m2 1 (by omega), digit_div m2 1 (by omega), litOf]
        | any =>
          refine ⟨3 * m2 + 2, ?_⟩
          simp [patOf, hm2, digit_mod m2 2 (by omega), digit_div m2 2 (by omega), litOf]
  intro t hlen
  exact gen 10 t hlen
"""
p = ROOT / 'LeanReceipts' / 'LeanReceipts' / 'ScratchS.lean'
p.write_text(content, encoding='utf-8')
print('ScratchS written:', len(content.split(chr(10))), 'lines')
