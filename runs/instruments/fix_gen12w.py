from pathlib import Path

p = Path('gen_rung12w.py')
s = p.read_text(encoding='utf-8')
bad = 'R.append("theorem receipt_scan_rung12w : ReceiptRung12w := rfl")R.append("")'
good = 'R.append("theorem receipt_scan_rung12w : ReceiptRung12w := rfl")\nR.append("")'
assert bad in s, 'glued lines found'
s = s.replace(bad, good)
p.write_text(s, encoding='utf-8')
print('newline restored')
