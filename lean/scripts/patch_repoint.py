p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()
old = '''for fn in files:
    path = os.path.join(outdir, fn)
    if not os.path.exists(path):
        print(fn, ": MISSING"); continue'''
new = '''for fn in files:
    if fn == "Block5q.lean": continue
    path = os.path.join(outdir, fn)
    if not os.path.exists(path):
        print(fn, ": MISSING"); continue'''
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("guard added (Block5q.lean excluded from the auto re-point)")
