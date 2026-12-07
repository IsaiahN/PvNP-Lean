#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""GROUND TRUTH for ConditionalComplementSeal.lean's finite claims.
The toy tautology language: tautOfBits(s) = 1 iff s decodes to a toy formula true
under ALL FOUR assignments (the dual of the landed satOfBits/satF).
Verified BEFORE the Lean is written:
  (1) the concrete 4-bit tautology: NOT-FALSE = '1000' -> taut = true
  (2) exhaustive: every tautology over all 2^L strings, L <= 14, has length >= 4
      (the minimum tautology length - the constant the Lean lemma relies on)
  (3) the small-case statuses: '00' (fls) not taut, '010' (va) not taut,
      '011' (vb) not taut; spot duality vs satF on the decoded formulas
NO P VS NP CLAIM. The filters remain filters.
"""
import json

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
    return any(evalF(f, x, y) for x in (0, 1) for y in (0, 1))

def taut_f(f):
    return all(evalF(f, x, y) for x in (0, 1) for y in (0, 1))

def taut_of_bits(bits):
    r = parse(list(bits))
    return taut_f(r[0]) if r is not None else False

report = {}
# (1) the concrete 4-bit tautology: NOT fls = 1,0,0,0
report['not_fls_taut'] = taut_of_bits([1, 0, 0, 0])
assert report['not_fls_taut'] is True
# (2) exhaustive minimum tautology length
min_len = None
taut_count = 0
for L in range(0, 15):
    for mask in range(1 << L):
        bits = [(mask >> (L - 1 - i)) & 1 for i in range(L)]
        if taut_of_bits(bits):
            taut_count += 1
            if min_len is None:
                min_len = L
    if min_len is not None:
        break
report['min_taut_length'] = min_len
report['taut_count_to_min'] = taut_count
assert min_len == 4, min_len
# (3) small-case statuses
report['fls_taut'] = taut_of_bits([0, 0])
report['va_taut'] = taut_of_bits([0, 1, 0])
report['vb_taut'] = taut_of_bits([0, 1, 1])
assert not report['fls_taut'] and not report['va_taut'] and not report['vb_taut']
# spot duality: for every decoded string up to length 12,
# taut(f) == not sat(neg f)  (the correct dual: all-true vs any-false-of-the-negation)
dual_bad = 0
checked = 0
for L in range(0, 13):
    for mask in range(1 << L):
        bits = [(mask >> (L - 1 - i)) & 1 for i in range(L)]
        r = parse(bits)
        if r is None:
            continue
        checked += 1
        if taut_of_bits(bits) != (not sat_f(('neg', r[0]))):
            dual_bad += 1
report['dual_checked'] = checked
report['dual_violations'] = dual_bad
assert dual_bad == 0, dual_bad
print(json.dumps(report, indent=1))
with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\seal_groundtruth.json', 'w') as f:
    json.dump(report, f, indent=1)
print("OK - ground truth verified (the 4-bit tautology, min length 4, duality spot-checked).")
