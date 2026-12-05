import re, sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_v4c.py"
t = open(p, encoding="utf-8").read()

def fix(m):
    inner = m.group(1)
    if inner.count(",") == 6:  # 7 elements -> add the dropform flag
        return "[" + inner + ", True]"
    return m.group(0)

# match each FAM_SPECS tuple list element: [ "..." , None, name, Pname, N, N, "tag" ]
pat = re.compile(r"\[((?:\"[^\"]+\"|None|[A-Za-z_][A-Za-z_0-9]*|\d+)(?:\s*,\s*(?:\"[^\"]+\"|None|[A-Za-z_][A-Za-z_0-9]*|\d+))*)\](?=\])")
t = pat.sub(fix, t)
open(p, "w", encoding="utf-8").write(t)
for l in t.split("\n"):
    if "\": [" in l:
        print(l.strip()[:110])
