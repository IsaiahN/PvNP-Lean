import sys
sys.stdout.reconfigure(encoding='utf-8')
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Scan8s2Fixed.lean'
t = open(p, encoding='utf-8').read()
if 'import LeanReceipts.B5QS2Scan8s2' not in t:
    t = t.replace('import LeanReceipts.B5QRowAlgebra', 'import LeanReceipts.B5QRowAlgebra\nimport LeanReceipts.B5QS2Scan8s2')
    open(p, 'w', encoding='utf-8', newline='\n').write(t)
    print('the scan file imported')
else:
    print('already imported')
