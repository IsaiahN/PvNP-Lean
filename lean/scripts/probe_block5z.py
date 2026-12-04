#!/usr/bin/env python3
"""probe_block5z.py — the pre-flight probe for Block5z.

Re-derives every needed fact from the banks (dnf_intersection.json +
d_checker_results.json) with its own reimplementation of Statement.lean's toy
semantics, and reports per window (n, s) in {(8,2),(8,3),(10,2),(10,3),(12,2),
(12,3)}:
  - the full A-set, ON/OFF partition, tip; cert == A[:-1] vs Block5w's
    emitted literals; heads/pick/FS-cover vs the bank;
  - the SPREAD datum: no pattern fires on >= 2 ON points of A without firing
    on some OFF point of A (the resistance carrier);
  - the KEY datum: the ON points of A with NO pattern firing on them while
    silent on all OFF(A) and at the pick (the misclassification carrier);
  - the heads-fire-at-pick datum (the DnfDatum discharge carrier);
  - refutation pairs for hcert-as-named and HeadsComplete-as-named;
  - exact defPairF-pair counts per window (inclusion-exclusion; no blowup).
Exit 1 on any mismatch. NO P vs NP claim anywhere.
"""
import json, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DATA = os.path.join(ROOT, 'record', 'data')

# ------------------------------------------------------------------ semantics
def parseLenF(bits):
    if not bits: return None
    b0 = bits[0]
    if b0 == False:
        if len(bits) >= 2 and bits[1] == False: return ('F', 2)
        if len(bits) >= 3 and bits[1] == True and bits[2] == False: return ('V', 3)
        if len(bits) >= 3 and bits[1] == True and bits[2] == True: return ('B', 3)
        return None
    if len(bits) >= 2 and bits[1] == False:
        r = parseLenF(bits[2:])
        if r: return (('N', r[0]), r[1] + 2)
        return None
    if len(bits) >= 3 and bits[1] == True and bits[2] in (False, True):
        op = 'C' if bits[2] == False else 'D'
        r = parseLenF(bits[3:])
        if r:
            f, k = r
            r2 = parseLenF(bits[3 + k:])
            if r2:
                g, m = r2
                return ((op, f, g), k + m + 3)
        return None
    return None

def evalF(f, x, y):
    t = f[0]
    if t == 'F': return False
    if t == 'V': return x
    if t == 'B': return y
    if t == 'N': return not evalF(f[1], x, y)
    if t == 'C': return evalF(f[1], x, y) and evalF(f[2], x, y)
    if t == 'D': return evalF(f[1], x, y) or evalF(f[2], x, y)
    raise AssertionError('bad form')

def satF(f):
    return any(evalF(f, x, y) for x in (False, True) for y in (False, True))

def bits_of_str(s):   # '1' -> True, MSB-first
    return [c == '1' for c in s]

def str_of_bits(b):
    return ''.join('1' if x else '0' for x in b)

def satOfBits(s):
    b = bits_of_str(s) if isinstance(s, str) else list(s)
    r = parseLenF(b)
    if r is None: return False
    return satF(r[0])

def termSat(t, a):
    # t: pattern string ('0','1','*') or bool list; a: point bit string or bool list
    if isinstance(t, str):
        a = bits_of_str(a) if isinstance(a, str) else list(a)
        if len(t) == 0: return len(a) == 0
        if len(a) == 0: return False
        l, b = t[0], a[0]
        if l == '0': sat = (b == False)
        elif l == '1': sat = (b == True)
        elif l == '*': sat = True
        else: raise AssertionError('bad pattern char ' + l)
        if not sat: return False
        return termSat(t[1:], a[1:])
    if len(t) == 0: return len(a) == 0
    if len(a) == 0: return False
    l, b = t[0], a[0]
    sat = (b == False) if l == 0 else (b == True) if l == 1 else True
    return sat and termSat(t[1:], a[1:])

def dnfVal(terms, a):
    return any(termSat(t, a) for t in terms)

def bitsOf(w, k):
    return ''.join('1' if (k // 2 ** (w - 1 - i)) % 2 == 1 else '0' for i in range(w))

def lit_leans(t):
    return '[' + ', '.join('Lit.zero' if c == '0' else 'Lit.one' if c == '1' else 'Lit.any'
                           for c in t) + ']'

def die(msg):
    print('PROBE MISMATCH: ' + msg, file=sys.stderr)
    sys.exit(1)

# ------------------------------------------------------------------ the banks
di = json.load(open(os.path.join(DATA, 'dnf_intersection.json')))
dc = json.load(open(os.path.join(DATA, 'd_checker_results.json')))

runs = {}
for ri, rc in zip(di['runs'], dc['runs']):
    runs[(ri['n'], ri['s'])] = (ri, rc)

WINDOWS = [(8,2),(8,3),(10,2),(10,3),(12,2),(12,3)]

# Block5w's emitted literals (cross-checked against the banks here)
EMIT_CERT = {
 (8,2):  ['01000000','00000000','10000000','10100000'],
 (8,3):  ['01000000','00000000','10000000','10100000','10100100','00000100'],
 (10,2): ['0100000000','0000000000','1000000000','1010000000'],
 (10,3): ['0100000000','0000000000','1000000000','1010000000','1010010000','0000010000'],
 (12,2): ['010000000000','000000000000','100000000000','101000000000'],
 (12,3): ['010000000000','000000000000','100000000000','101000000000','101001000000','000001000000'],
}
EMIT_PICK = {(8,2):192,(8,3):196,(10,2):768,(10,3):784,(12,2):3072,(12,3):3136}

def bank_record(ri, rc):
    """The window record exactly as gen_block5w.py re-derives it."""
    newd, repd = [], []
    for e in rc['cover_events']:
        for t in e['new_terms']:
            if t not in newd: newd.append(t)
        for t in e['repair_terms']:
            if t not in repd: repd.append(t)
    if newd != repd:
        die(f"run (n={ri['n']},s={ri['s']}): NEW heads != REPAIR heads")
    return dict(A=ri['reconstruction']['A'], FS=ri['FINAL-STEP']['terms_sample'],
                heads=newd, inter=ri['FINAL-STEP']['variant_NEW']['intersection']['points'],
                count=ri['FINAL-STEP']['variant_NEW']['intersection']['count'])

def patterns(n):
    """All 3^n full-width patterns as (fixedmask, vals) int pairs (bit i of the
    point ints = position i)."""
    for mask in range(3 ** n):
        fm, fv, m = 0, 0, mask
        for i in range(n):
            d = m % 3
            bit = n - 1 - i
            if d == 1: fv |= (1 << bit); fm |= (1 << bit)
            elif d == 2: fm |= (1 << bit)
            m //= 3
        yield fm, fv

def fires(fm, fv, pt):
    return (fv & ~pt & fm) == 0

def pat_str(n, fm, fv):
    return ''.join(('*' if not (fm >> (n-1-i)) & 1 else
                    ('1' if (fv >> (n-1-i)) & 1 else '0')) for i in range(n))

def restpool_silent(offs, n):
    """All patterns silent on every point of offs, as (fm, fv); exact via
    enumeration of the 3^n patterns is fine at n <= 12 for the pool COUNT but
    we build the pool by filtering the 3^n enumeration once."""
    for fm, fv in patterns(n):
        if all(not fires(fm, fv, o) for o in offs):
            yield fm, fv

def pair_count(heads, cert, s, n):
    """Exact count of defPairF pairs (t, rest): t in heads, rest an ordered
    s-tuple of full-width patterns, t::rest defeats cert (correct at every
    cert point). Inclusion-exclusion over the ON points the rest must cover:
    the rest pool = patterns silent on every OFF cert point (t must be silent
    there too, so heads not silent on some OFF point contribute 0 pairs)."""
    lab = [satOfBits(a) for a in cert]
    offsI = [int(a, 2) for a in cert if not lab[a and True] if False] if False else None
    offsI = [int(cert[i], 2) for i in range(len(cert)) if not lab[i]]
    onsI = [int(cert[i], 2) for i in range(len(cert)) if lab[i]]
    pool = [(fm, fv) for fm, fv in restpool_silent(offsI, n)]
    total = 0
    for t in heads:
        # t must be silent on all OFF cert points, else no pair has this head
        tb = [c for c in t]
        t_silent = all(termSat(t, a) == False for a in cert if not satOfBits(a))
        if not t_silent:
            continue
        # the ON points t does NOT cover must be covered by the rest terms
        unc = [o for o in onsI if not termSat(t, str_of_bitsbin(o, n))]
        # count s-tuples from pool covering every o in unc
        # #covers = sum_{V subseteq unc} (-1)^|V| * |pool avoiding V|^s
        # pool avoiding V = patterns firing on NO point of V
        m = len(unc)
        cnt = 0
        for V in range(1 << m):
            avoid = [fmv for fmv in pool
                     if not any(fires(fmv[0], fmv[1], unc[j]) for j in range(m) if (V >> j) & 1)]
            term_ = (-1) ** (bin(V).count('1')) * (len(avoid) ** s)
            cnt += term_
        total += cnt
    return total, len(pool)

def str_of_bitsbin(v, n):
    return ''.join('1' if (v >> (n-1-i)) & 1 else '0' for i in range(n))

def report():
    out = {}
    for (n, s) in WINDOWS:
        ri, rc = runs[(n, s)]
        rec = bank_record(ri, rc)
        A = rec['A']
        cert = A[:-1]
        tag = '%d_%d' % (n, s)
        if cert != EMIT_CERT[(n, s)]:
            die(f'({tag}) bank cert != Block5w emitted cert')
        heads = rec['heads']
        cov = rec['FS']
        pick_idx = int(rec['inter'][0], 2)
        if pick_idx != EMIT_PICK[(n, s)]:
            die(f'({tag}) bank pick != Block5w emitted pick')
        p = bitsOf(n, pick_idx)
        Aint = [int(x, 2) for x in A]
        lab = [satOfBits(x) for x in A]
        ons = [A[i] for i in range(len(A)) if lab[i]]
        offs = [A[i] for i in range(len(A)) if not lab[i]]
        onsI = [Aint[i] for i in range(len(A)) if lab[i]]
        offsI = [Aint[i] for i in range(len(A)) if not lab[i]]
        tip = A[-1]
        # FS cover correct on the entering cert, s terms (the hcert refutation's carrier)
        for a in cert:
            if dnfVal(cov, a) != satOfBits(a):
                die(f'({tag}) FS cover not correct on {a}')
        if len(cov) != s:
            die(f'({tag}) FS cover term count != s')
        heads_fire = all(termSat(t, p) for t in heads)
        p_fresh_A = p not in A
        p_lab = satOfBits(p)
        # SPREAD
        spread_bad = []
        for fm, fv in patterns(n):
            cnt = sum(1 for o in onsI if fires(fm, fv, o))
            if cnt >= 2 and not any(fires(fm, fv, o) for o in offsI):
                spread_bad.append(pat_str(n, fm, fv))
        # KEY: ON points uncovered by patterns silent on OFF(A) and at p
        key_report = {}
        pI = int(p, 2)
        for oi, o in enumerate(onsI):
            bad = None
            for fm, fv in patterns(n):
                if fires(fm, fv, o) and not any(fires(fm, fv, q) for q in offsI) \
                        and not fires(fm, fv, pI):
                    bad = pat_str(n, fm, fv); break
            key_report[ons[oi]] = bad
        a0 = None
        for o in ons:
            if o[0] == '1' and o[1] == '0' and key_report[o] is None:
                a0 = o; break
        if a0 is None:
            for o in ons:
                if key_report[o] is None: a0 = o; break
        # the HeadsComplete refutation pair
        t_cand = '1*00' + '*' * (n - 4)
        rest = ['*1' + '*' * (n - 2)] * s
        defeats = all(dnfVal([t_cand] + rest, a) == satOfBits(a) for a in cert)
        hc_bad = (t_cand, rest) if (t_cand not in heads and defeats) else None
        # pair counts (the honest size report)
        pc, pool = pair_count(heads, cert, s, n)
        out[(n, s)] = dict(A=A, tip=tip, ons=ons, offs=offs, pick=p, pick_idx=pick_idx,
                           pick_label=p_lab, p_fresh_A=p_fresh_A, heads_fire=heads_fire,
                           spread_bad=spread_bad, key=key_report, a0=a0, hc_bad=hc_bad,
                           pair_count=pc, pool_size=pool, heads=heads, cov=cov)
        print(f"== ({n},{s}): |A|={len(A)} on={len(ons)} off={len(offs)} tip={tip}")
        print(f"   ons:  {ons}")
        print(f"   offs: {offs}")
        print(f"   pick {p} (idx {pick_idx}) label={'ON' if p_lab else 'OFF'} fresh_vs_A={p_fresh_A} heads_fire={heads_fire}")
        print(f"   spread violations: {len(spread_bad)}")
        print(f"   key (None = uncovered/double-silent-free): {key_report}")
        print(f"   chosen a0: {a0}")
        print(f"   HeadsComplete refutation pair: {hc_bad}")
        print(f"   defPairF pair count (exact): {pc}   silent-pool size: {pool}")
    return out

if __name__ == '__main__':
    report()
    print('probe ok')
