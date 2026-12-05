import os
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

# 1. strip BOMs from every .lean in the dir
count = 0
for fn in os.listdir(outdir):
    if not fn.endswith(".lean"):
        continue
    path = os.path.join(outdir, fn)
    raw = open(path, "rb").read()
    if raw[:3] == b"\xef\xbb\xbf":
        open(path, "wb").write(raw[3:])
        count += 1
        print(fn, ": BOM stripped")
print("BOMs stripped:", count)

# 2. fix the unterminated comment in B5QFix.lean (line 286 opener)
path = os.path.join(outdir, "B5QFix.lean")
lines = open(path, encoding="utf-8").read().split("\n")
for i, ln in enumerate(lines):
    if ln.strip() == "/-" or ln.strip().startswith("/- /--"):
        print("B5QFix.lean line", i+1, ":", repr(ln))
    if ln.count("/-") > ln.count("-/"):
        print("B5QFix.lean line", i+1, "unbalanced:", repr(ln[:80]))
