import sys
sys.stdout.reconfigure(encoding="utf-8")

# A: strip the four duplicate defs (the closure supplies them); keep the
#    lengths + headSigOk6_true + the extracts (not in the closure)
pa = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2PortA.lean"
ta = open(pa, encoding="utf-8").read()
lines = ta.split("\n")
out = []
skip = False
for l in lines:
    if l.startswith("def headData6") or l.startswith("def restData6s2") or \
       l.startswith("def headSigOk6 ") or l.startswith("def headSigOk6:") or \
       l.startswith("def restSigOk6s2 "):
        skip = True
        continue
    if skip:
        if l.strip() == "":
            skip = False
            continue
        continue
    out.append(l)
open(pa, "w", encoding="utf-8", newline="\n").write("\n".join(out))
print("A: the duplicate defs stripped,", len(out), "lines")

# delete the old monolith port (superseded by the split)
import os
po = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Port.lean"
if os.path.exists(po):
    os.remove(po)
    print("the old monolith B5QS2Port.lean deleted")
