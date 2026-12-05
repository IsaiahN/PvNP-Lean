p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()

old = '    f.write("import LeanReceipts.Block5qDataDefs\\n")'
new = '    f.write("import LeanReceipts.B5QDataDefsAll\\n")'
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("B5QFix import emission fixed")
