from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')
changed = []

# 1. the loadSingle def after the import
imp = 'import LeanReceipts.Rung12w'
if 'def loadSingle' not in s:
    s = s.replace(imp, imp + '\n\ndef loadSingle (t : List Lit) : Nat :=\n'
                  '  (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0')
    changed.append('loadSingle def')

# 2. the f/g types: the pair-level
n1 = s.count('(f g : List (List Bool × Nat) → Nat)')
s = s.replace('(f g : List (List Bool × Nat) → Nat)', '(f g : List Bool × Nat → Nat)')
changed.append(f'f/g types x{n1}')

# 3. the termSat_len_ne's ih-application: the a-arg
s = s.replace('simp [termSat, ih hne2]', 'simp [termSat, ih bs hne2]')
changed.append('termSat ih arg')

# 4. the allW12_cover's ih-applications: the lo-arg first
s = s.replace('    · exact ih j h1 hj\n    · exact ih (j - 2^f) (by omega) (by omega)',
              '    · exact ih lo j h1 hj\n    · exact ih (lo + 2^f) (j - 2^f) (by omega) (by omega)')
changed.append('allW12_cover ih args')

# 5. the foldl_le_of_pointwise's ih: the acc-args + the acc-shift chain
old_pw = """    have hpr := h pr (List.mem_cons_self _ _)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    have hcross := foldl_acc_mono f g rest (acc + f pr) (acc + g pr) (by omega)
    exact hcross"""
new_pw = """    have hpr := h pr (List.mem_cons_self _ _)
    have hrest := ih (acc + f pr) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    have hshift := foldl_acc_mono f g rest (acc + f pr) (acc + g pr) (by omega)
    exact hshift"""
if old_pw in s:
    s = s.replace(old_pw, new_pw)
    changed.append('pointwise ih')

p.write_text(s, encoding='utf-8')
print('changed:', changed)
