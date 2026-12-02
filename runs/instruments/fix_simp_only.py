import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/Rung12Assembly.lean')
s = p.read_text(encoding='utf-8')
count = 0
for d in ['0', '1', '2']:
    old = f"simp [patOf, hm2, digit_mod m2 {d} (by omega), digit_div m2 {d} (by omega), litOf]"
    new = f"simp only [patOf, hm2, digit_mod m2 {d} (by omega), digit_div m2 {d} (by omega), litOf]"
    if old in s:
        count += 1
    s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('simp-only conversions:', count)
