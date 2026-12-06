import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\split_port3.py"
t = open(p, encoding="utf-8").read()
anchor = 'blockA = tA.split("\\n")'
assert anchor in t, "anchor miss"
strip = '''# strip the duplicate defs (the closure supplies them): each def + its
# continuation lines; the blank or the next decl ends the def's block
outA = []
skip = False
for l in tA.split("\\n"):
    s = l.strip()
    if s.startswith("def headData6") or s.startswith("def restData6s2") or \\
       s.startswith("def headSigOk6 ") or s.startswith("def restSigOk6s2 "):
        skip = True
        continue
    if skip:
        if s == "" or s.startswith("theorem") or s.startswith("--"):
            skip = False
        else:
            continue
    outA.append(l)
tA = "\\n".join(outA)

blockA = tA.split("\\n")'''
t = t.replace(anchor, strip, 1)
open(p, "w", encoding="utf-8").write(t)
print("the strip added to split_port3")
