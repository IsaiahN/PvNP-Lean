import sys, re
sys.stdout.reconfigure(encoding='utf-8')
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Scan8s2Neg.lean'
t = open(p, encoding='utf-8').read()
print('BEFORE:', repr(t[600:900]))
t = re.sub(r'\\u\{?([0-9a-fA-F]{4})\}?', lambda m: chr(int(m.group(1), 16)), t)
print('AFTER:', repr(t[600:900]))
open(p, 'w', encoding='utf-8', newline='\n').write(t)
print('done')
