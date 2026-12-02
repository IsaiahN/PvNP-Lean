from pathlib import Path

# 1. the loadSingle def into Rung12w.lean (after load12)
rung = Path('LeanReceipts/LeanReceipts/Rung12w.lean')
s = rung.read_text(encoding='utf-8')
if 'def loadSingle' not in s:
    anchor = 'theorem load12_eq_loadSingle (t : List Lit) : load12 t = loadSingle t := rfl'
    assert anchor in s, 'load12 anchor missing'
    s = s.replace(anchor,
        'def loadSingle (t : List Lit) : Nat :=\n'
        '  (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0\n\n'
        + anchor)
    rung.write_text(s, encoding='utf-8')
    print('loadSingle def added')

# 2. the fixes in ScratchS.lean
p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')
# the != -> the Ne form
s = s.replace('(hne : t.length != a.length)', '(hne : t.length \u2260 a.length)')
# the termSat_len_ne's body fixes
s = s.replace("""  | nil =>
    cases a with
    | nil => exact absurd rfl (by simp [hne])
    | cons b bs => simp [termSat]
  | cons l ls ih =>
    cases a with
    | nil => simp [termSat]
    | cons b bs =>
      have hne2 : ls.length \u2260 bs.length := by
        simp [List.length_cons] at hne
        simp only [List.length_cons]
        omega
      simp [termSat, ih hne2]""",
"""  | nil =>
    cases a with
    | nil => exact absurd rfl hne
    | cons b bs => simp [termSat]
  | cons l ls ih =>
    cases a with
    | nil => simp [termSat]
    | cons b bs =>
      have hne2 : ls.length \u2260 bs.length := by
        simp only [List.length_cons] at hne
        omega
      simp [termSat, ih bs hne2]""")
# the allW12_cover's ih-application fixes
s = s.replace('    · exact ih j h1 hj\n    · exact ih (j - 2^f) (by omega) (by omega)',
              '    · exact ih lo j h1 hj\n    · exact ih (lo + 2^f) (j - 2^f) (by omega) (by omega)')
# the foldl_acc_mono's statement: the pointwise-hypothesis
s = s.replace("""theorem foldl_acc_mono (f g : List Bool × Nat → Nat) :
    ∀ (l : List (List Bool × Nat)) (acc acc2 : Nat),
    acc ≤ acc2 → (l.foldl (fun a pr => a + f pr) acc) ≤ (l.foldl (fun a pr => a + g pr) acc2) := by
  intro l
  induction l with
  | nil => intro acc acc2 _; omega""",
"""theorem foldl_acc_mono (f g : List Bool × Nat → Nat) (h : ∀ pr, f pr ≤ g pr) :
    ∀ (l : List (List Bool × Nat)) (acc acc2 : Nat),
    acc ≤ acc2 → (l.foldl (fun a pr => a + f pr) acc) ≤ (l.foldl (fun a pr => a + g pr) acc2) := by
  intro l
  induction l with
  | nil => intro acc acc2 _; omega""")
# the foldl_le_of_pointwise's ih-application: the acc + the pointwise-restriction
s = s.replace("""    have hpr := h pr (List.mem_cons_self _ _)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    have hcross := foldl_acc_mono f g rest (acc + f pr) (acc + g pr) (by omega)
    exact hcross""",
"""    have hpr := h pr (List.mem_cons_self _ _)
    have hrest := ih (acc + f pr) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    have hshift := foldl_acc_mono f g rest (acc + f pr) (acc + g pr) (by omega)
    exact hshift""")
p.write_text(s, encoding='utf-8')
print('scratch fixed')
