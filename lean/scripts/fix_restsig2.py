p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QFixRestSig.lean"
t = open(p, encoding="utf-8").read()
lines = t.split("\n")

# find and remove everything from 'theorem resist6s2_l2_exhibited' to 'end B5Q'
# then append a clean end
out = []
skip = False
for ln in lines:
    if "theorem resist6s2_l2_exhibited" in ln:
        skip = True
        continue
    if skip and ln.strip() == "end B5Q":
        skip = False
        out.append("end B5Q")
        continue
    if not skip:
        out.append(ln)

open(p, "w", encoding="utf-8").write("\n".join(out))
print("the exhibited theorem removed (the corrupted Unicode); the file ends at the machinery")
