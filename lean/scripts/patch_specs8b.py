import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_v4c.py"
t = open(p, encoding="utf-8").read()
for tag in ["v4rs", "v4e2", "v4s2", "v4e3", "v4s3"]:
    old = f'"{tag}")],'
    new = f'"{tag}", True)],'
    assert old in t, tag
    t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("all 6 specs now carry the dropform flag")
