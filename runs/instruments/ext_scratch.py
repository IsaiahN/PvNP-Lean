from pathlib import Path

p = Path('LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')
s += """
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
        simp [List.length_cons]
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

theorem load_bound (t : List Lit) (havoid : forall o, o ∈ off12 -> termSat t o = false) :
    load12 t <= 2 := by
  by_cases hlen : t.length = 10
  · obtain ⟨m, hm⟩ := patOf_10_surj t hlen
    have h316 : (3:Nat)^10 < 2^16 := by decide
    have hscan := allW12_cover 16 0 receipt_scan_rung12w m (by omega) (by omega)
    rw [hm] at hscan
    simp [wCheck12, havoid] at hscan
    exact Nat.le_of_decide_eq_true hscan
  · -- the length mismatch: the term covers nothing, so the load is 0
    have hzero : load12 t = 0 := by
      unfold load12
      apply List.foldl_eq_of_cons_indicator  -- placeholder
      sorry
    omega
"""
p.write_text(s, encoding='utf-8')
print('extended')
