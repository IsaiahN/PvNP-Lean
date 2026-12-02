import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')

# 1. delete allW12_cover (its statement doesn't match the 3-ary def's gapped coverage)
i = s.find('theorem allW12_cover')
j = s.find('theorem patOf_10_surj')
assert i != -1 and j != -1, 'allW12 region'
s = s[:i] + s[j:]

# 2. delete patOf_10_surj (already declared in Rung12w)
i = s.find('theorem patOf_10_surj')
assert i != -1
s = s[:i].rstrip() + '\n'

# 3. re-add the nil-lemmas before covered_le_sum
anchor = '/-- THE UNION-BOUND by the terms-induction. -/'
assert anchor in s
lemmas = '''/-- The foldl with a constantly-false condition adds nothing. -/
theorem foldl_add_if_false (q : List Bool \u00d7 Nat \u2192 Bool)
    (l : List (List Bool \u00d7 Nat)) (hq : \u2200 pr, q pr = false) :
    l.foldl (fun acc pr => acc + if q pr then pr.2 else 0) 0 = 0 := by
  induction l with
  | nil => simp
  | cons pr rest ih =>
    have hz : (if q pr then pr.2 else 0) = 0 := by simp [hq pr]
    simp only [List.foldl_cons, hz, zero_add]
    exact ih

theorem coveredW12_nil : coveredW12 [] = 0 := by
  unfold coveredW12
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (wpts12.zip wts12)
  intro pr
  simp

'''
s = s.replace(anchor, lemmas + anchor, 1)
p.write_text(s, encoding='utf-8')
print('cleaned: allW12_cover + patOf_10_surj out, nil-lemmas in')
