import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\monotone_harness.py")
s = p.read_text(encoding="utf-8")
i = s.find("def formulas_of_size")
j = s.find("def main()")
assert i >= 0 and j > i, (i, j)

lines = [
    "def formulas_of_size(n, size):",
    '    """All monotone formulas with exactly `size` internal gates, over n vars."""',
    "    if size == 0:",
    "        for k in range(n):",
    '            yield ("var", k)',
    "        return",
    "    for sz1 in range(size):",
    "        sz2 = size - 1 - sz1",
    "        for f1 in formulas_of_size(n, sz1):",
    "            for f2 in formulas_of_size(n, sz2):",
    '                yield ("and", f1, f2)',
    '                yield ("or", f1, f2)',
    "",
    "",
]
new_enum = "\n".join(lines)

s = s[:i] + new_enum + s[j:]
old2 = "            distinct.add(evaluate_hash := (f, tuple("
assert old2 in s
s = s.replace(old2, "            distinct.add((f, tuple(")
p.write_text(s, encoding="utf-8")
print("the enumeration replaced cleanly (line-list form, no quote clashes)")
