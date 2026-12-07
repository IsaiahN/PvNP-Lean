#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE L3-TOY GROUND TRUTH (TASK: the A->Boolean crossing's toy instance, step 4 —
the Python ground BEFORE any Lean).

The question: does the toy's n=8 certificate (Cert5, the landed rung-5 set, 10 rows)
RESIST every LCirc circuit of size <= 3 (the circuit instrument's exact catalog: the
vz/tt/ff atoms, the ng/cj/ds gates, tree size = node count)?

The enumeration (size-exact, mirroring the Lean allE construction):
  size-1: the 8 input wires + the two constants = 10
  size-k+1: ng of size-k; cj(c1,c2) and ds(c1,c2) with |c1|+|c2| = k+1 over the
  size-exact lists (the split enumeration).

The scan: a circuit is CORRECT on Cert5 iff its values on the 10 rows equal
satOfBits on those rows (the toy's own parser/eval). The resistance datum: NO
size-<=3 circuit is correct on Cert5 (else the datum banks as the negative — the
pre-registered refuter).

Also counted: the dedup by cert-value-vector (what the Lean flat decide will
carry), and the size-4 count (the scale probe: the decide-cost's growth).

NO P=NP CLAIM: toy stratum content, the filters are never verdicts.
"""
import itertools, json

N = 8
CERT = [
    '01100000', '10000001', '10100100', '10101000', '11100010', '11101100',
    '00000000', '10100000', '11100000', '10101100',
]

# ---- the toy's parser/eval (the correct bool-semantics verifier) ----
def parse(s, fuel=None):
    if fuel is None: fuel = len(s)
    if fuel <= 0: return None
    if len(s) >= 2 and s[0] == 0 and s[1] == 0: return ('fls', 2)
    if len(s) >= 3 and s[0] == 0 and s[1] == 1 and s[2] == 0: return ('va', 3)
    if len(s) >= 3 and s[0] == 0 and s[1] == 1 and s[2] == 1: return ('vb', 3)
    if len(s) >= 2 and s[0] == 1 and s[1] == 0:
        r = parse(s[2:], fuel - 1)
        if r is not None: return (('neg', r[0]), r[1] + 2)
        return None
    if len(s) >= 3 and s[0] == 1 and s[1] == 1 and s[2] == 0:
        r1 = parse(s[3:], fuel - 1)
        if r1 is not None:
            r2 = parse(s[3 + r1[1]:], fuel - 1)
            if r2 is not None: return (('and', r1[0], r2[0]), r1[1] + r2[1] + 3)
        return None
    if len(s) >= 3 and s[0] == 1 and s[1] == 1 and s[2] == 1:
        r1 = parse(s[3:], fuel - 1)
        if r1 is not None:
            r2 = parse(s[3 + r1[1]:], fuel - 1)
            if r2 is not None: return (('or', r1[0], r2[0]), r1[1] + r2[1] + 3)
        return None
    return None

def evalF(f, x, y):
    if f == 'fls': return False
    if f == 'va': return x
    if f == 'vb': return y
    if f[0] == 'neg': return not evalF(f[1], x, y)
    if f[0] == 'and': return evalF(f[1], x, y) and evalF(f[2], x, y)
    if f[0] == 'or':  return evalF(f[1], x, y) or evalF(f[2], x, y)
    raise ValueError(f)

def sat_f(f):
    return any(evalF(f, x, y) for x in (False, True) for y in (False, True))

def sat_of_bits(bl):
    r = parse(bl)
    return sat_f(r[0]) if r is not None else False

SAT_COL = [sat_of_bits([c == '1' for c in row]) for row in CERT]
print('SAT column on Cert5:', SAT_COL, flush=True)

# ---- the circuit representation: nested tuples; eval over the cert rows ----
# a circuit is ('vz', i) | ('tt',) | ('ff',) | ('ng', c) | ('cj', c1, c2) | ('ds', c1, c2)

def ev(c, row):
    t = c[0]
    if t == 'vz': return row[c[1]]
    if t == 'tt': return True
    if t == 'ff': return False
    if t == 'ng': return not ev(c[1], row)
    if t == 'cj': return ev(c[1], row) and ev(c[2], row)
    if t == 'ds': return ev(c[1], row) or ev(c[2], row)
    raise ValueError(c)

def size(c):
    t = c[0]
    if t in ('vz', 'tt', 'ff'): return 1
    if t == 'ng': return 1 + size(c[1])
    return 1 + size(c[1]) + size(c[2])

def build_exact(k, exact_lists):
    """All size-EXACT k circuits (children's sizes summing to k)."""
    if k == 1:
        return [('vz', i) for i in range(N)] + [('tt',), ('ff',)]
    out = [('ng', c) for c in exact_lists[k - 1]]
    for i in range(1, k):
        j = k - i  # i >= 1, j >= 1
        for c1 in exact_lists[i]:
            for c2 in exact_lists[j]:
                out.append(('cj', c1, c2))
                out.append(('ds', c1, c2))
    return out

exact = {1: build_exact(1, None)}
print('size-1 count:', len(exact[1]), flush=True)
for k in range(2, 5):
    exact[k] = build_exact(k, exact)
    print(f'size-{k} count: {len(exact[k])}', flush=True)

# ---- the resistance scan over size <= 3 ----
fails = []
seen_vecs = set()
total_scan = 0
for k in range(1, 4):
    for c in exact[k]:
        total_scan += 1
        vec = tuple(ev(c, [ch == '1' for ch in row]) for row in CERT)
        seen_vecs.add(vec)
        if vec == tuple(SAT_COL):
            fails.append((k, c))
print(f'scanned {total_scan} size-<=3 circuits; distinct cert-vectors: {len(seen_vecs)}')
print('refuter hits (correct-on-Cert5 size-<=3 circuits):', len(fails))
if fails:
    print('  !! the resistance FAILS; the first refuters:', fails[:5])

# the SAT-column's own vector's presence (the negative datum's shape check)
satvec = tuple(SAT_COL)
print('the SAT-column vector is realized by some size-<=3 circuit:', satvec in seen_vecs)

report = dict(n=N, cert='Cert5', cert_pts=len(CERT),
              counts={str(k): len(exact[k]) for k in exact},
              scanned=total_scan, distinct_vecs=len(seen_vecs),
              refuter_hits=len(fails),
              resistance_holds=(len(fails) == 0),
              b_max=3)
with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\l3toy_ground.json', 'w') as f:
    json.dump(report, f, indent=1)
print('DUMPED l3toy_ground.json')
print('ALL-OK' if len(fails) == 0 else 'RESISTANCE-FAILED', flush=True)
