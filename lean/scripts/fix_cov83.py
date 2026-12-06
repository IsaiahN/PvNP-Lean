import sys, re
sys.stdout.reconfigure(encoding='utf-8')
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Coverage8s3.lean'
t = open(p, encoding='utf-8').read()
# 1. the unicode escapes -> literals (the generic re.sub)
t = re.sub(r'\\u\(?([0-9a-fA-F]{4})\)?', lambda m: chr(int(m.group(1), 16)), t)
# 2. the sigRow8s3_restOf duplicate: B5QRowAlgebra already certifies it - drop the copy
old_dup = """/-- THE COMPONENTWISE-OR DECOMPOSITION at the 8s3 window: the three-gate
rest's signature row is the componentwise-OR of its three census gates'
rows (the certified row-algebra's core, instantiated at the 8s3 window). -/
theorem sigRow8s3_restOf (i j k : Nat) :
    sigRow8s3 (restOf8s3 (i, j, k)) =
      orRow8s3 (orRow8s3 (censusRow8s3 (atG censusClass8 i))
        (censusRow8s3 (atG censusClass8 j))) (censusRow8s3 (atG censusClass8 k)) := by
  simp [sigRow8s3, restOf8s3, censusRow8s3, orRow8s3, evalRich, Ac0Rich.gates, atG,
    List.zipWith_append, Bool.or_assoc, cert8s2]

"""
assert old_dup in t, "dup miss"
t = t.replace(old_dup, "-- sigRow8s3_restOf is certified in B5QRowAlgebra.\n\n", 1)
open(p, 'w', encoding='utf-8', newline='\n').write(t)
print('the unicode fixed + the duplicate dropped')
