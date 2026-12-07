#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Per-stratum scan ground truth (the gen_scan_s2_map.py verifier, parameterized).
Usage: python gen_scan_stratum_map.py <s>   (s in {3,4,5})
Verifies BEFORE any Lean is written: labels, the full 3^8 scan (0 fails),
max admissible load, the mass bound (s+1 > s*1), the size bound (pts <= 2(s+1)).
NO P=NP CLAIM: toy stratum content, the filters are never verdicts.
"""
import json, sys

LIT_ZERO, LIT_ONE, LIT_ANY = 0, 1, 2

def lit_sat(l, b):
    if l == LIT_ZERO: return not b
    if l == LIT_ONE: return b
    return True

def term_sat(t, a):
    if len(t) != len(a): return False
    return all(lit_sat(t[i], a[i]) for i in range(len(t)))

def pat_of(w, j):
    out = []
    for _ in range(w):
        out.append(j % 3)
        j //= 3
    return out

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

def sat_of_bits(bits):
    r = parse(list(bits))
    return sat_f(r[0]) if r is not None else False

def bits(s): return [c == '1' for c in s]

# the landed Statement.lean DEFINITIONS (not the comments) at n=8
CERTS = {
    3: dict(n=8, cert='A6',
            on=[bits('01000000'), bits('10000000'), bits('10100100'), bits('10101000')],
            off=[bits('00000000'), bits('10100000')]),
    4: dict(n=8, cert='A7',
            on=[bits('01000000'), bits('10000001'), bits('10100100'),
                bits('10101000'), bits('11100010')],
            off=[bits('00000000'), bits('10100000'), bits('00010000'),
                 bits('00001000'), bits('11000000')]),
    5: dict(n=8, cert='Cert5',
            on=[bits('01100000'), bits('10000001'), bits('10100100'),
                bits('10101000'), bits('11100010'), bits('11101100')],
            off=[bits('00000000'), bits('10100000'), bits('11100000'),
                 bits('10101100')]),
}

def main():
    s = int(sys.argv[1])
    c = CERTS[s]
    lab_on = [sat_of_bits(p) for p in c['on']]
    lab_off = [sat_of_bits(p) for p in c['off']]
    assert all(lab_on), (s, 'ON label fail', lab_on)
    assert not any(lab_off), (s, 'OFF label fail', lab_off)
    n = c['n']; off = c['off']; on = c['on']
    total = len(on); b = 1
    fails = []
    maxload = 0
    leafcost = len(off) * n + len(on) * n + 2
    for j in range(3 ** n):
        p = pat_of(n, j)
        hits_off = any(term_sat(p, o) for o in off)
        load = sum(1 for q in on if term_sat(p, q))
        maxload = max(maxload, load if not hits_off else 0)
        if not (hits_off or load <= b):
            fails.append(j)
    pts = len(on) + len(off)
    size_ok = pts <= 2 * (s + 1)
    mass_ok = total > s * b
    print(f"s={s} ({c['cert']}, n={n}): on={len(on)} off={len(off)} pts={pts} "
          f"size_ok={size_ok} total={total}>{s}*{b}={mass_ok} "
          f"scan_fails={len(fails)} max_admissible_load={maxload} "
          f"leaf_evals={leafcost}")
    if fails:
        print(f"  !! FAILS: {fails[:10]}")
        sys.exit(1)
    report = dict(s=s, cert=c['cert'], n=n, on=len(on), off=len(off), pts=pts,
                  size_bound=2 * (s + 1), size_ok=size_ok, total=total, b=b,
                  mass_ok=mass_ok, scan_fails=0, max_admissible_load=maxload,
                  leaf_evals=leafcost, patterns=3 ** n,
                  chunks_2048=-(-3 ** n // 2048))
    with open(rf'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\scan_s{s}_map.json', 'w') as f:
        json.dump(report, f, indent=1)
    print(f"OK - ground truth verified, scan_s{s}_map.json written.")

if __name__ == '__main__':
    main()
