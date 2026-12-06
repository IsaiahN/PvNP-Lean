import sys, re
sys.stdout.reconfigure(encoding='utf-8')
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Coverage6s3.lean'
t = open(p, encoding='utf-8').read()
t = re.sub(r'\\u\(?([0-9a-fA-F]{4})\)?', lambda m: chr(int(m.group(1), 16)), t)
open(p, 'w', encoding='utf-8', newline='\n').write(t)
print('backslashes now:', t.count(chr(92)))
