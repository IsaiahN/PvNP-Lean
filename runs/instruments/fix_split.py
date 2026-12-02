import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')

i = s.find('/-- The covered weight of (t :: rest)')
j = s.find('/-- THE UNION-BOUND')
assert i != -1 and j != -1
new = '''/-- The covered weight of (t :: rest) is at most load12 t plus the covered weight of rest. -/
theorem covered_split (t : List Lit) (rest : List (List Lit)) :
    coveredW12 (t :: rest) \u2264 load12 t + coveredW12 rest := by
  rw [load12_eq_loadSingle]
  unfold coveredW12 loadSingle
  show (wpts12.zip wts12).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    \u2264 (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (wpts12.zip wts12).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
  have hpoint : \u2200 pr : List Bool \u00d7 Nat,
      (if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0)
        \u2264 (if termSat t pr.1 then pr.2 else 0)
         + (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) := by
    intro pr
    by_cases h1 : termSat t pr.1 <;> by_cases h2 : rest.any (fun t' => termSat t' pr.1) <;> simp [h1, h2]
  have hfold := foldl_le_of_pointwise
    (fun pr => (if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0))
    (fun pr => ((if termSat t pr.1 then pr.2 else 0)
      + (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0)))
    hpoint (wpts12.zip wts12) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (wpts12.zip wts12)
  omega

'''
s = s[:i] + new + s[j:]
p.write_text(s, encoding='utf-8')
print('covered_split rewritten with the show-anchor')
