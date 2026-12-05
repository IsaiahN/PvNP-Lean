p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QDataDefsAll.lean"
lines = open(p, encoding="utf-8").read().split("\n")
# remove the docstring (a re-export umbrella doesn't need one, and a /-- -/
# docstring can't precede a namespace keyword)
new = [l for l in lines if not (l.strip().startswith("/--") or l.strip().startswith("by-decides") or l.strip().endswith("-/"))]
open(p, "w", encoding="utf-8").write("\n".join(new))
print("docstring removed")
