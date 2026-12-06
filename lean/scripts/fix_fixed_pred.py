import sys
sys.stdout.reconfigure(encoding='utf-8')
pf = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Scan8s2Fixed.lean'
t = open(pf, encoding='utf-8').read()
i = t.find('end B5Q')
assert i >= 0
add = '''/-- The scan's predicate per group pair. -/
def scanPred8s2 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compatS8 hs rs) || pFireS8 hs rs

/-- The corrected scan's truth: no 8-point-compatible p-silent group pair
exists at the 8s2 window (the decide-first route, the 265k pair-evals). -/
theorem grpScan8s2_fixed_true : grpScan8s2_fixed = true := by
  decide

'''
t = t[:i] + add + t[i:]
open(pf, 'w', encoding='utf-8', newline='\n').write(t)
print('the scanPred8s2 + the truth theorem moved into the Fixed')
