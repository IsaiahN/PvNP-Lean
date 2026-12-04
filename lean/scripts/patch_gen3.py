p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()

old = "umbrella_blocks.append(blk); continue"
new = "umbrella_blocks.append((kind, name, blk, 0)); continue"
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("the second append fixed")
