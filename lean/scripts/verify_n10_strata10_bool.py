#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE n=10 STRATA BOOL-SEMANTICS RE-VERIFICATION (TASK D step 1, the Run 804b caveat).

Run 804b banked: gen_n10_strata.py's scan verifier tested STRING literals (its
lit_sat returned not-'0'/truthy-'1' garbage — the dumped n10_scan_maps.json's
max_admissible_load = 0 for every stratum is the bug's signature, impossible data:
the all-any pattern covers the sep set). THE MAPS ARE VOID.

This driver re-derives the scan maps with gen_scan_stratum_map.py's BOOL-semantics
verifier (the correct one), over the point data in n10_strata.json (the run-194
pipeline's certificates), for s = 6..11 at n = 10:

- the labels: every sep point satOfBits = true; every off point satOfBits = false;
  sep subset-of on (the data's integrity);
- the FULL 3^10 = 59,049-pattern scan per stratum with the LEAN termSat semantics
  (length mismatch = false — though every pattern and point here is length 10):
  a pattern is admissible iff it errs on no OFF point; an admissible pattern's load
  = the number of sep points it covers; the scan FAILS iff some admissible pattern
  has load > 1 (the Stratum-I invariant: max admissible load <= 1);
- the mass bound: total = |sep| = s+1 > s * 1 (the mass-only WCert route);
- the size bound: |sep| + |off| vs 2(s+1) — EXPECTED FALSE for s=6..11 (the record's
  own residual (i), run 194: the strata land as WCert MASS-ONLY members, the s=12
  shape — NOT PackingCert members).

Dumps n10_strata10_maps.json (a NEW file — the void maps are never overwritten).
NO P=NP CLAIM: toy stratum content, the filters are never verdicts.
"""
import json, itertools

N = 10

# ---- the toy's parser/eval (gen_scan_stratum_map.py's verifier, verbatim) ----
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
    if len(s) >= 3 and s[0] == 1 and s[1] == 0:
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

def bits(s): return [c == '1' for c in s]

# ---- the LEAN termSat semantics (bool literals; length mismatch = false) ----
def lit_sat(l, b):
    if l == 0: return not b
    if l == 1: return b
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

def point_cover_set(pt):
    """The set of pattern-indices covering the point (the point as a list of bools,
    length N): a pattern covers pt iff for each position i the literal is any(2) or
    matches pt[i]. Enumerated via the point's any-positions."""
    any_pos = [i for i in range(N) if pt[i] is None]
    fixed = [(i, pt[i]) for i in range(N) if pt[i] is not None]
    out = set()
    for combo in itertools.product((0, 1), repeat=len(any_pos)):
        p = [2] * N
        for (i, b) in fixed:
            p[i] = int(b)
        for i, b in zip(any_pos, combo):
            p[i] = int(b)
        # pattern index: base-3, LSB first (the landed patOf)
        idx = 0
        for i in range(N - 1, -1, -1):
            idx = idx * 3 + p[i]
        out.add(idx)
    return out

def main():
    data = json.load(open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata.json'))
    maps = {}
    ok_all = True
    for s in range(6, 12):
        d = data[str(s)]
        sep = [bits(x) for x in d['sep']]
        on  = [bits(x) for x in d['on']]
        off = [bits(x) for x in d['off']]
        total = len(sep)
        # the labels
        lab_ok = (all(sat_of_bits(p) for p in sep)
                  and all(sat_of_bits(p) for p in on)
                  and not any(sat_of_bits(o) for o in off))
        # sep subset-of on (the data's integrity)
        on_set = set(tuple(p) for p in on)
        sub_ok = all(tuple(p) in on_set for p in sep)
        assert lab_ok, (s, 'label fail')
        assert sub_ok, (s, 'sep not subset of on')
        # the coverage sets (the fast membership route)
        offhit = set()
        for o in off:
            offhit |= point_cover_set(o)
        sepsets = [point_cover_set(q) for q in sep]
        # the full scan over all 3^10 patterns
        fails = []
        maxload = 0
        for j in range(3 ** N):
            if j in offhit:
                continue
            load = sum(1 for qs in sepsets if j in qs)
            if load > maxload:
                maxload = load
            if load > 1:
                fails.append(j)
        pts = total + len(off)
        size_ok = pts <= 2 * (s + 1)
        mass_ok = total > s * 1
        rep = dict(s=s, sep=total, off=len(off), total=total, mass_ok=mass_ok,
                   size=pts, size_bound=2 * (s + 1), size_ok=size_ok,
                   scan_fails=len(fails), max_admissible_load=maxload,
                   leaf_evals=(len(off) + total) * 10, patterns=3 ** N,
                   chunks_2048=-(-3 ** N // 2048), labels_ok=lab_ok, sub_ok=sub_ok,
                   wcert_status=(mass_ok and len(fails) == 0 and maxload <= 1))
        maps[str(s)] = rep
        line = (f"s={s}: total={total}>{s}={mass_ok} scan_fails={len(fails)} "
                f"max_admissible_load={maxload} size={pts} vs 2(s+1)={2 * (s + 1)} "
                f"size_ok={size_ok} leaf_evals={rep['leaf_evals']} "
                f"chunks={rep['chunks_2048']} wcert={rep['wcert_status']}")
        print(line, flush=True)
        if fails:
            print(f"  !! FAILS: {fails[:10]}", flush=True)
            ok_all = False
    with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata10_maps.json', 'w') as f:
        json.dump(maps, f, indent=1)
    print('DUMPED n10_strata10_maps.json (the bool-semantics maps)')
    print('ALL-OK' if ok_all else 'SOME-STRATUM-FAILED', flush=True)

if __name__ == '__main__':
    main()
