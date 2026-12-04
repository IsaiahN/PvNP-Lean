import io
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\emit_block5q.py'
t = io.open(p, encoding='utf-8').read()
a = "    subs['PT8S3_12'] = pt_lit(R8[3]['A'][12])"
b = ("    for i in (11, 12, 13, 14):\n"
     "        subs['PT8S3_%d' % i] = pt_lit(R8[3]['A'][i])")
n = t.count(a)
t = t.replace(a, b)
io.open(p, 'w', encoding='utf-8').write(t)
print('applied', n)
