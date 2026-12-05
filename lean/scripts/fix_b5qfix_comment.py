import os
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
path = os.path.join(outdir, "B5QFix.lean")
lines = open(path, encoding="utf-8").read().split("\n")
# line 9 (idx 8): strip the leading '/- ' opener, keep the doc comment
lines[8] = lines[8].replace("/- /-- B5QFix:", "/-- B5QFix:", 1)
# line 10 (idx 9): the bare '/-' opener - drop it
if lines[9].strip() == "/-":
    del lines[9]
open(path, "w", encoding="utf-8").write("\n".join(lines))
print("B5QFix.lean fixed:")
for i, l in enumerate(open(path, encoding="utf-8").read().split("\n")[:12]):
    print(i+1, repr(l))
