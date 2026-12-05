p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QDataDefsAll.lean"
t = open(p, encoding="utf-8").read()
lines = t.split("\n")
# move the docstring after the imports
doc = lines[0]
imports = [l for l in lines if l.startswith("import")]
rest = [l for l in lines[1:] if not l.startswith("import")]
new = imports + [""] + [doc] + [""] + rest
open(p, "w", encoding="utf-8").write("\n".join(new))
print("B5QDataDefsAll: the imports moved first, the docstring after")
