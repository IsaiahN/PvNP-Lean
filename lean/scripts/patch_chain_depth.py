import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_v4c.py"
t = open(p, encoding="utf-8").read()

# the CHAIN files get a much higher recursion budget (the deep
# take_append_all_split applications at scale a); the chunk files keep
# the current header. The chain-file header is emitted in the chain loop.
old = '''        f.write("set_option maxHeartbeats 100000000\\nset_option maxRecDepth 100000\\n\\n")
        tag, list_name, P, total, c = m["tag"], m["list"], m["P"], m["total"], m["c"]'''
new = '''        f.write("set_option maxHeartbeats 1000000000\\nset_option maxRecDepth 5000000\\n\\n")
        tag, list_name, P, total, c = m["tag"], m["list"], m["P"], m["total"], m["c"]'''
assert old in t
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("chain-file header: maxRecDepth 5000000")
