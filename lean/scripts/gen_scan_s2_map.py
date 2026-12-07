#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""The s=2 stratum's scan receipt ground-truth + the decide-cost map (s=2..5, then the
n=10 strata). NO P=NP CLAIM: toy stratum content, the filters are never verdicts.

Mirrors Statement.lean's landed definitions exactly:
  Lit = 0/1/any ; litSat ; termSat (position-wise, wrong length -> false)
  dnfVal = any term
  satOfBits = parseLenF prefix decode -> satF over the 4 assignments
  patOf w j = base-3 digits of j, LSB first (litOf: 0->zero, 1->one, 2->any)
"""
import json, itertools, sys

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
    return out  # index 0 = first position (matches patOf's litOf (j%3) head)

# ---------- the toy formula decode (parseLenF, prefix, deterministic) ----------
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

# ---------- the landed Statement.lean certificates ----------
def bits(s): return [c == '1' for c in s]

def rep(k, c='0'): return c * k

CERTS = {
    # s=2 (A5, n=8): 3 ON + 2 OFF, uniform weight 1, b=1  [Statement.lean L226-230]
    2: dict(n=8,
            on=[bits('01000000'), bits('10000000'), bits('10100100')],
            off=[bits('00000000'), bits('10100000')]),
    # s=3 (A6, n=8): 4 ON + 2 OFF  [Statement.lean L244-250]
    3: dict(n=8,
            on=[bits('01000000'), bits('10000000'), bits('10100100'), bits('10101000')],
            off=[bits('00000000'), bits('10100000')]),
    # s=4 (A7, n=8): 5 ON + 5 OFF  [Statement.lean L269-278 - the DEFS, not the comments]
    4: dict(n=8,
            on=[bits('01000000'), bits('10000001'), bits('10100100'),
                bits('10101000'), bits('11100010')],
            off=[bits('00000000'), bits('10100000'), bits('00010000'),
                 bits('00001000'), bits('11000000')]),
    # s=5 (Cert5, n=8): 6 ON + 4 OFF  [Statement.lean L299-308 - the DEFS]
    5: dict(n=8,
            on=[bits('01100000'), bits('10000001'), bits('10100100'),
                bits('10101000'), bits('11100010'), bits('11101100')],
            off=[bits('00000000'), bits('10100000'), bits('11100000'),
                 bits('10101100')]),
}

def label(c, p):
    """the cert's label at point p: satOfBits (all cert points are concrete)."""
    return sat_of_bits(p)

def scan(c):
    """the full wCheck scan over all 3^n patterns; returns (pass, leafcost, maxload)."""
    n = c['n']; off = c['off']; on = c['on']
    total = len(on)          # uniform weight 1
    b = 1                    # the claimed per-term load bound
    fails = []
    leafcost = len(off) * n + len(on) * n + 2  # litSat evals + the <= decide
    maxload = 0
    for j in range(3 ** n):
        p = pat_of(n, j)
        hits_off = any(term_sat(p, o) for o in off)
        load = sum(1 for q in on if term_sat(p, q))
        maxload = max(maxload, load if not hits_off else 0)
        ok = hits_off or load <= b
        if not ok:
            fails.append(j)
    return fails, leafcost, maxload, total, len(on) + len(off)

def main():
    report = {}
    for s in (2, 3, 4, 5):
        c = CERTS[s]
        # 0) the labels: ON points true, OFF points false
        lab_on = [sat_of_bits(p) for p in c['on']]
        lab_off = [sat_of_bits(p) for p in c['off']]
        assert all(lab_on), (s, 'ON label fail', lab_on)
        assert not any(lab_off), (s, 'OFF label fail', lab_off)
        # 1) the full scan (the receipt's ground truth)
        fails, leafcost, maxload, total, pts = scan(c)
        size_ok = pts <= 2 * (s + 1)
        mass_ok = total > s * 1
        report[s] = dict(
            n=c['n'], on=len(c['on']), off=len(c['off']), pts=pts,
            size_bound=2 * (s + 1), size_ok=size_ok,
            total=total, b=1, s_times_b=s, mass_ok=mass_ok,
            scan_fails=len(fails), max_admissible_load=maxload,
            leaf_cost_evals=leafcost,
            patterns=3 ** c['n'],
        )
        print(f"s={s}: n={c['n']} on={len(c['on'])} off={len(c['off'])} pts={pts} "
              f"size_ok={size_ok} total={total}>{s}*1={mass_ok} "
              f"scan_fails={len(fails)} max_admissible_load={maxload}")
        if fails:
            print(f"  !! FAILS: {fails[:10]}")
    # 2) the decide-cost map: chunk = 2^fuel patterns; chunk decides per file <= 40
    print("\nDECIDE-COST MAP (chunk fuel 11 = 2048 patterns/decide, as Rung12w):")
    for s, r in report.items():
        chunks = -(-r['patterns'] // 2048)
        # relative leaf weight vs the landed s=12 chunk (its leaf = (33+18)*10 evals)
        rel = r['leaf_cost_evals'] / 510.0
        print(f"  s={s}: {r['patterns']} patterns, {chunks} chunks of 2048, "
              f"leaf={r['leaf_cost_evals']} evals (rel-to-12w-chunk {rel:.2f}), "
              f"~{max(1, -(-chunks // 4))} file(s) at <=4 heavy decides/file")
    with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\scan_s2_map.json', 'w') as f:
        json.dump(report, f, indent=1)
    print("\nOK - the s=2..5 scan ground truth + cost map written.")

if __name__ == '__main__':
    main()
