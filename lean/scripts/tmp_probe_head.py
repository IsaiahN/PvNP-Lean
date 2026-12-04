import importlib.util

spec = importlib.util.spec_from_file_location(
    'dce_lib', r'C:\Users\Admin\Desktop\decode\PvNP-Lean\runs\instruments\dag_census_ext.py')
dce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dce)


# Statement.lean's parseLenF, prefix-greedy: the first complete token fires
# (fls/va/vb ignore the remainder); neg/conj/disj recurse on the remainder,
# requiring the inner formulas to parse.  Returns (form, consumed) or None.
def parseL(bits):
    n = len(bits)
    if n == 0:
        return None
    if not bits[0]:
        if n < 2:
            return None
        if not bits[1]:
            return ('fls', 2)
        if n >= 3:
            return ('va' if not bits[2] else 'vb', 3)
        return None
    if n < 2:
        return None
    if not bits[1]:
        if n < 3:
            return None
        sub = parseL(bits[2:])
        return None if sub is None else (('neg', sub[0]), sub[1] + 2)
    if n < 3:
        return None
    op = 'conj' if not bits[2] else 'disj'
    a = parseL(bits[3:])
    if a is None:
        return None
    b = parseL(bits[3 + a[1]:])
    return None if b is None else ((op, a[0], b[0]), 3 + a[1] + b[1])


def ev(f, x, y):
    # evalF (Statement.lean): fls=0, va=x, vb=y, neg, conj, disj
    if f == 'fls':
        return 0
    if f == 'va':
        return x
    if f == 'vb':
        return y
    if f[0] == 'neg':
        return 1 - ev(f[1], x, y)
    if f[0] == 'conj':
        return ev(f[1], x, y) & ev(f[2], x, y)
    return ev(f[1], x, y) | ev(f[2], x, y)


def sat(f):
    # satF: evaluated over ALL FOUR assignments (satF's disjunction)
    return any(ev(f, x, y) for x in (0, 1) for y in (0, 1))


def satOf(s):
    d = parseL([bool(int(c)) for c in s])
    return bool(sat(d[0])) if d is not None else False


allok = True
for n in (4, 5):
    inputs, T, Tarr, N = dce.build_T(n)
    bad = [(x, int(T[x]), int(satOf(x))) for x in inputs if bool(T[x]) != satOf(x)]
    oncount = sum(1 for x in inputs if satOf(x))
    print('n=%d mismatches: %d' % (n, len(bad)), bad[:8],
          '| ON lean-sim %d, instrument %d' % (oncount, int(Tarr.sum())))
    allok = allok and not bad

for x in ['0100', '0000', '1000', '1001', '0101', '1010']:
    print('n4', x, int(satOf(x)))
for x in ['01000', '00000', '10000', '10100', '01100', '11000']:
    print('n5', x, int(satOf(x)))
# the exhibit leaf rows (wires 0,1,2; true rows 2,3,4) vs satOfBits over all 32
mism = []
for i in range(32):
    x = format(i, '05b')
    row = (int(x[0]) * 4 + int(x[1]) * 2 + int(x[2]))
    want = row in (2, 3, 4)
    if want != satOf(x):
        mism.append(x)
print('exhibit leaf vs satOfBits over 32: mismatches', mism)
print('ALL OK' if allok and not mism else 'PROBE FAILED')
