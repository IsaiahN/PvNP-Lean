import importlib.util

spec = importlib.util.spec_from_file_location(
    'dce_lib', r'C:\Users\Admin\Desktop\decode\PvNP-Lean\runs\instruments\dag_census_ext.py')
dce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dce)


# the CORRECT prefix-greedy simulation of Statement.lean's parseLenF:
# the first complete token fires (fls/va/vb ignore the remainder); neg/conj/disj
# recurse on the remainder, requiring the inner formulas to parse.
def parseL(bits):
    n = len(bits)
    if n == 0:
        return None
    if not bits[0]:
        if not bits[1]:
            return (('fls',), 2)
        if n >= 3:
            return ((('va',) if not bits[2] else ('vb',)), 3)
        return None
    if not bits[1]:
        if n < 3:
            return None
        sub = parseL(bits[2:])
        return None if sub is None else ((('neg', sub[0]),), sub[1] + 2)
    if n < 3:
        return None
    op = 'conj' if not bits[2] else 'disj'
    a = parseL(bits[3:])
    if a is None:
        return None
    b = parseL(bits[3 + a[1]:])
    return None if b is None else (((op, a[0], b[0]),), 3 + a[1] + b[1])


def sat(f):
    if f in (('fls',), ('va',), ('vb',)):
        return False
    if f[0] == 'neg':
        return not sat(f[1])
    if f[0] == 'conj':
        return sat(f[1]) and sat(f[2])
    return sat(f[1]) or sat(f[2])


def satOf(s):
    d = parseL([bool(int(c)) for c in s])
    return bool(sat(d[0])) if d is not None else False


for n in (4, 5):
    inputs, T, Tarr, N = dce.build_T(n)
    bad = [(x, int(T[x]), int(satOf(x))) for x in inputs if bool(T[x]) != satOf(x)]
    print('n=%d mismatches: %d' % (n, len(bad)), bad[:8])
    print('  ON count lean-sim:', sum(1 for x in inputs if satOf(x)),
          'instrument:', int(Tarr.sum()))

# the cert points' statuses under the fixed simulation
for x in ['0100', '0000', '1000', '1001', '0101', '1010']:
    print('n4', x, satOf(x))
for x in ['01000', '00000', '10000', '10100', '01100', '11000']:
    print('n5', x, satOf(x))
