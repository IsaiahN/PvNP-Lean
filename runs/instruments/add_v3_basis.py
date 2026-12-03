import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\monotone_harness.py")
s = p.read_text(encoding="utf-8")

# the v3: the literal-leaves (x_i and NOT x_i) - the expressive family
addition = '''

def lit_formulas_of_size(n, size):
    """The formulas over the LITERAL leaves (x_i and NOT x_i) - the
    {AND2, OR2, NOT}-basis family (the AC0-style restricted class)."""
    if size == 0:
        for k in range(n):
            yield ("var", k)
            yield ("not", ("var", k))
        return
    for sz1 in range(size):
        sz2 = size - 1 - sz1
        for f1 in lit_formulas_of_size(n, sz1):
            for f2 in lit_formulas_of_size(n, sz2):
                yield ("and", f1, f2)
                yield ("or", f1, f2)


def eval_lit_formula(f, bits):
    kind = f[0]
    if kind == "var":
        return int(bits[f[1]])
    if kind == "not":
        return 1 - int(bits[f[1]])
    if kind == "and":
        return eval_lit_formula(f[1], bits) & eval_lit_formula(f[2], bits)
    if kind == "or":
        return eval_lit_formula(f[1], bits) | eval_lit_formula(f[2], bits)
    raise ValueError(kind)

'''

anchor = "def truth_table(n)"
i = s.find(anchor)
assert i >= 0
s = s[:i] + addition + "\n\n" + s[i:]

# the v3 coverage check appended to main
main_add = '''
    # the v3: the LITERAL-leaves family's coverage (the expressive basis)
    print("the v3: the {AND2, OR2, NOT}-basis family (the literal leaves):")
    target = tuple(T[format(i, f"0{n}b")] for i in range(1 << n))
    for size in range(0, 3):
        count = 0
        tables = set()
        hit = False
        for f in lit_formulas_of_size(n, size):
            count += 1
            tt = tuple(eval_lit_formula(f, format(i, f"0{n}b")) for i in range(1 << n))
            tables.add(tt)
            if tt == target:
                hit = True
        print(f"  size {size}: {count} formulas, {len(tables)} DISTINCT functions, "
              f"SAT_5 expressible: {hit}")
'''
old_tail = '''    print("the coverage census complete - the R1's counting-volume shadow "
          "is the v2's first datum")'''
assert old_tail in s
s = s.replace(old_tail, old_tail + main_add)
p.write_text(s, encoding="utf-8")
print("the v3 basis + the coverage check added")
