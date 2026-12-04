#!/usr/bin/env python3
"""gen_block5z.py — THE S0 ROUTE B'S LOAD DISCHARGE AT THE SIX DNF WINDOWS.

Block5w named three hypothesis-form loads per window: hcert (the entering
cert's rung-s invariant), DnfDatumN_S (every (F)-pair errs at the pick) and
HeadsCompleteN_S (every (F)-pair's head is recorded). This generator emits
LeanReceipts/LeanReceipts/Block5z.lean — an INDEPENDENT file touching nothing
existing — which discharges what is true and banks what is false, all
kernel-checked, zero sorries. THE OUTCOME (every verdict re-derived here from
the two banks with this file's own reimplementation of Statement.lean's toy
semantics; exit 1 on any mismatch):

1. `DnfDatumN_S` — DISCHARGED at all six windows: EVERY recorded head FIRES
   at the OFF-labeled pick (kernel-checked; the pick is the bank's own first
   intersection point, banked in Block5w as `pickN_S_first`), so
   `dnfVal (t :: rest) p = termSat t p || _ = true != false = satOfBits p`
   for EVERY rest — the heads-restricted datum holds for all pairs
   regardless of the rest. The granularity law: the emission IS the bank's
   carried provenance, kernel-checked.
2. `hcert` AS NAMED (`CertInvC s n certN_S`) — REFUTED at all six windows,
   banked as theorems: Block5w's own FINAL-STEP cover (an s-term DNF, correct
   on the entering cert by Block5w's kernel-checked `coverFSN_S_correct`) is
   the explicit counterexample (the loop's own cover defeats A-minus-tip —
   that is WHY the tip was appended). The resistance the bank's rung-s data
   certifies lives at the FULL A-set: `hcertA_N_S : CertInvC s n A_N_S`
   PROVEN (the pairwise cube-checks + the counting pigeonhole: no pattern
   fires on >= 2 ON points of A without firing on some OFF point, and
   |ON| = s+1 > s).
3. `HeadsCompleteN_S` — REFUTED at all six windows, banked as theorems (an
   explicit (F)-pair with an unrecorded head).
4. THE HONEST NEGATIVE on the step-at-the-pick: the pick's misclassification
   against the FULL A (`MisclassAtPD A_N_S s pN_S`) is FALSE at all six
   windows — the explicit dodging DNFs are banked as refutation theorems
   (the pick rides the bank's NEW/REPAIR intersection vs the entering cert,
   not vs the full A). So Block5w's Route-B step CANNOT close at the pick —
   banked, not glossed.
5. THE UPGRADE THAT CLOSES: the next rung's OWN A-set (the bank's (n, s+1)
   run, generator-checked) carries `CertInvC (s+1) n A'` by the same spread +
   pigeonhole route (|ON(A')| = s+2 > s+1), giving
     trackInvC_winN_S_uncond : Closure.TrackInvC (s + 1)
   UNCONDITIONALLY at all six windows, packaged as `trackInvC_uncond_conj`.
   NO hypothesis-form loads remain (the resistance is the full content,
   kernel-checked; no datum/completeness load is consumed).

THE (F)-PAIR SIZES: the exact defPairF-pair counts per window are
generator-re-derived by inclusion-exclusion over the silent restpool (no
truncation — the counts are banked as literals) and exceed any inline
emission, so the DnfDatum discharge is the COMPACT CHECKED FORM: the count +
two kernel-checked spot exhibits per window + the head-fires mechanism.

THE HONESTY: every discharge is from the BANK'S OWN DATA (the generator
re-derives; no enumeration beyond the banks' recorded listings and the
toy-scale 2^d-cube censuses the banks already ran — NO 3^16-pattern
enumeration, NO sweep relaunch). The refutations are theorems, not silences.
The schema stays per-window (never the uniform claim). NO P vs NP claim
anywhere.

Usage: gen_block5z.py [k] — emit machinery + the first k windows only
(the early-write discipline: emit + compile per section); default: all six.
"""
import json, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DATA = os.path.join(ROOT, 'record', 'data')
OUT = os.path.join(ROOT, 'LeanReceipts', 'LeanReceipts', 'Block5z.lean')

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

def bits_of_str(s):
    return [c == '1' for c in s]

def satOfBits(s):
    b = bits_of_str(s) if isinstance(s, str) else list(s)
    r = parseLenF(b)
    if r is None: return False
    return satF(r[0])

def termSat(t, a):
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

def bits_lean(s):
    return '[' + ', '.join('true' if b else 'false' for b in bits_of_str(s)) + ']'

def emit_terms_list(terms):
    lines = []
    for i, term in enumerate(terms):
        prefix = '    [' if i == 0 else '    '
        suffix = ']' if i == len(terms) - 1 else ','
        lines.append(prefix + lit_leans(term) + suffix)
    return lines

def emit_bits_list(pts):
    lines = []
    for i, a in enumerate(pts):
        prefix = '    [' if i == 0 else '    '
        suffix = ']' if i == len(pts) - 1 else ','
        lines.append(prefix + bits_lean(a) + suffix)
    return lines

def die(msg):
    print('GEN-BLOCK5Z MISMATCH: ' + msg, file=sys.stderr)
    sys.exit(1)

# ------------------------------------------------------------------ the banks
di = json.load(open(os.path.join(DATA, 'dnf_intersection.json')))
dc = json.load(open(os.path.join(DATA, 'd_checker_results.json')))

runs = {}
for ri, rc in zip(di['runs'], dc['runs']):
    runs[(ri['n'], ri['s'])] = (ri, rc)

WINDOWS = [(8, 2), (8, 3), (10, 2), (10, 3), (12, 2), (12, 3)]

# Block5w's emitted literals (cross-checked against the banks)
EMIT_CERT = {
 (8, 2):  ['01000000', '00000000', '10000000', '10100000'],
 (8, 3):  ['01000000', '00000000', '10000000', '10100000', '10100100', '00000100'],
 (10, 2): ['0100000000', '0000000000', '1000000000', '1010000000'],
 (10, 3): ['0100000000', '0000000000', '1000000000', '1010000000', '1010010000', '0000010000'],
 (12, 2): ['010000000000', '000000000000', '100000000000', '101000000000'],
 (12, 3): ['010000000000', '000000000000', '100000000000', '101000000000',
           '101001000000', '000001000000'],
}
EMIT_PICK = {(8, 2): 192, (8, 3): 196, (10, 2): 768, (10, 3): 784, (12, 2): 3072, (12, 3): 3136}

def bank_record(ri, rc):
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
    """All 3^n full-width patterns as (fixedmask, vals) int pairs."""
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
    """A pattern fires on a point iff NO fixed literal disagrees: the 1-valued
    fixed literals need the point's bit set, the 0-valued ones need it clear."""
    return (fv & ~pt & fm) == 0 and ((fm & ~fv) & pt) == 0

def pair_count(heads, cert, s, n):
    """Exact count of defPairF pairs (t, rest): t in heads, rest an ordered
    s-tuple of full-width patterns, t :: rest defeats cert. Inclusion-
    exclusion over the ON points the rest must cover."""
    lab = [satOfBits(a) for a in cert]
    offsI = [int(cert[i], 2) for i in range(len(cert)) if not lab[i]]
    onsI = [int(cert[i], 2) for i in range(len(cert)) if lab[i]]
    pool = [(fm, fv) for fm, fv in patterns(n)
            if all(not fires(fm, fv, o) for o in offsI)]
    total = 0
    for t in heads:
        if not all(termSat(t, a) is False for a in cert if not satOfBits(a)):
            continue
        unc = [o for o in onsI if not termSat(t, ''.join(
            '1' if (o >> (n - 1 - i)) & 1 else '0' for i in range(n)))]
        m = len(unc)
        cnt = 0
        for V in range(1 << m):
            avoid = len([1 for fmv in pool
                         if not any(fires(fmv[0], fmv[1], unc[j])
                                    for j in range(m) if (V >> j) & 1)])
            cnt += (-1) ** bin(V).count('1') * (avoid ** s)
        total += cnt
    return total, len(pool)

def defeats_cert(t, rest, cert):
    return all(dnfVal([t] + rest, a) == satOfBits(a) for a in cert)

# ------------------------------------------------------------------ derive
recs = {}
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
    if len(cov) != s:
        die(f'({tag}) FS cover term count != s')
    for a in cert:
        if dnfVal(cov, a) != satOfBits(a):
            die(f'({tag}) FS cover not correct on {a}')
    p = bitsOf(n, pick_idx)
    lab = [satOfBits(a) for a in A]
    ons = [A[i] for i in range(len(A)) if lab[i]]
    offs = [A[i] for i in range(len(A)) if not lab[i]]
    tip = A[-1]
    if p in A:
        die(f'({tag}) pick not fresh vs A')
    if satOfBits(p) is not False:
        die(f'({tag}) pick not OFF-labeled')
    if not all(termSat(t, p) for t in heads):
        die(f'({tag}) not every recorded head fires at the pick')

    # the SPREAD datum for the run's full A, per PAIR of ON points: no pattern
    # firing on both fires... equivalently: every member of the common cube
    # C(i,j) = {fixed <= agree(bi, bj)} fires on some OFF point of A
    onsI = [int(x, 2) for x in ons]
    offsI = [int(x, 2) for x in offs]
    for i in range(len(onsI)):
        for j in range(i + 1, len(onsI)):
            agree = [k for k in range(n)
                     if ((onsI[i] >> (n - 1 - k)) & 1) == ((onsI[j] >> (n - 1 - k)) & 1)]
            for sub in range(1 << len(agree)):
                # build the cube member: fixed at the chosen agree-positions
                fm, fv = 0, 0
                for k in range(n):
                    bit = n - 1 - k
                    if k in agree:
                        val = (onsI[i] >> bit) & 1
                        if (sub >> agree.index(k)) & 1:
                            continue        # any
                        fm |= (1 << bit)
                        if val: fv |= (1 << bit)
                ok = any(fires(fm, fv, o) for o in offsI)
                if not ok:
                    die(f'({tag}) cube violation for A (pair {i},{j})')

    # the rung-(s+1) run's full A-set (the upgrade's carrier)
    if (n, s + 1) not in runs:
        die(f'({tag}) the bank has no (n, s+1) rung')
    ri2, rc2 = runs[(n, s + 1)]
    rec2 = bank_record(ri2, rc2)
    A2 = rec2['A']
    lab2 = [satOfBits(a) for a in A2]
    ons2 = [A2[i] for i in range(len(A2)) if lab2[i]]
    offs2 = [A2[i] for i in range(len(A2)) if not lab2[i]]
    if len(ons2) != s + 2:
        die(f"({tag}) |ON(A')| != s+2")
    ons2I = [int(x, 2) for x in ons2]
    offs2I = [int(x, 2) for x in offs2]
    for i in range(len(ons2I)):
        for j in range(i + 1, len(ons2I)):
            agree = [k for k in range(n)
                     if ((ons2I[i] >> (n - 1 - k)) & 1) == ((ons2I[j] >> (n - 1 - k)) & 1)]
            for sub in range(1 << len(agree)):
                fm, fv = 0, 0
                for k in range(n):
                    bit = n - 1 - k
                    if k in agree:
                        val = (ons2I[i] >> bit) & 1
                        if (sub >> agree.index(k)) & 1:
                            continue
                        fm |= (1 << bit)
                        if val: fv |= (1 << bit)
                if not any(fires(fm, fv, o) for o in offs2I):
                    die(f'({tag}) cube violation for A2 (pair {i},{j})')

    # the HeadsComplete refutation pair
    if s == 2:
        hc_t = '1*00' + '*' * (n - 4)
        hc_r = ['*1' + '*' * (n - 2)] * s
    else:
        hc_t = '1***1' + '*' * (n - 5)
        hc_r = ['*1' + '*' * (n - 2), '1*0' + '*' * (n - 3), '10***1' + '*' * (n - 6)]
    if hc_t in heads:
        die(f'({tag}) HC refutation head is recorded')
    if not defeats_cert(hc_t, hc_r, cert):
        die(f'({tag}) HC refutation pair does not defeat cert')

    # the s=3 datum-vs-cert falsifier (the X/Y/Z dodger)
    xyz = None
    if s == 3:
        X = '01' + '*' * (n - 2)
        Y = '1*0**0' + '*' * (n - 6)
        Z = '10***1' + '*' * (n - 6)
        if not defeats_cert(X, [Y, Z, Y], cert):
            die(f'({tag}) XYZ dodger does not defeat cert')
        if dnfVal([X, Y, Z, Y], p) is not False:
            die(f'({tag}) XYZ dodger not silent at the pick')
        xyz = (X, Y, Z)

    # the datum-vs-FULL-A falsifier at the pick (the honest step negative):
    # the double-silent (silent on OFF(A) and at p) DNF covering every ON of A
    pI = int(p, 2)
    if s == 2:
        dg_t = '01' + '0' * (n - 2)          # the 010..0 exact-match term
        dg_r = ['10' + '0' * (n - 2),        # the 100..0 exact-match term
                '*****1' + '*' * (n - 6)]    # the tip's double-silent firer
    else:
        dg_t = '01' + '0' * (n - 2)
        dg_r = ['10' + '0' * (n - 2),
                '10***1' + '*' * (n - 6),    # fires on the 10100..100 ON
                '1***1' + '*' * (n - 5)]     # fires on the 1010..1000 ON (the tip)
    if len(dg_r) != s:
        die(f'({tag}) dodger rest length != s')
    if not defeats_cert(dg_t, dg_r, A):
        die(f'({tag}) the dodging pair does not defeat the FULL A')
    for u in [dg_t] + dg_r:
        for a in offs:
            if termSat(u, a) is not False:
                die(f'({tag}) dodger member not silent on an OFF(A) point: {u} at {a}')
        if termSat(u, p) is not False:
            die(f'({tag}) dodger member not silent at the pick: {u}')
    for a in A:
        if satOfBits(a) is True and not any(termSat(u, a) for u in [dg_t] + dg_r):
            die(f'({tag}) the dodging DNF does not cover an ON point of A')

    # the two spot exhibits (defPairF pairs erring at the pick)
    if s == 2:
        exs = [('1*0' + '*' * (n - 3), ['*1' + '*' * (n - 2)] * 2),
               ('*1' + '*' * (n - 2), ['1*0' + '*' * (n - 3)] * 2)]
    else:
        exs = [('1*0' + '*' * (n - 3), ['*1' + '*' * (n - 2),
                                        '10***1' + '*' * (n - 6),
                                        '1***1' + '*' * (n - 5)]),
               ('*1' + '*' * (n - 2), ['1*0' + '*' * (n - 3),
                                       '10***1' + '*' * (n - 6),
                                       '1***1' + '*' * (n - 5)])]
    for (et, er) in exs:
        if et not in heads:
            die(f'({tag}) exhibit head not recorded: {et}')
        if not defeats_cert(et, er, cert):
            die(f'({tag}) exhibit pair does not defeat cert')
        if dnfVal([et] + er, p) is not True:
            die(f'({tag}) exhibit pair does not err at the pick')
    pc, pool = pair_count(heads, cert, s, n)
    recs[(n, s)] = dict(A=A, cert=cert, tip=tip, heads=heads, cov=cov, ons=ons,
                        offs=offs, p=p, pick_idx=pick_idx, xyz=xyz,
                        dg_t=dg_t, dg_r=dg_r, hc_t=hc_t, hc_r=hc_r, exs=exs,
                        pc=pc, pool=pool, A2=A2, ons2=ons2, offs2=offs2)
    print(f'({tag}) derived: |A|={len(A)} on={len(ons)} off={len(offs)} '
          f'tip={tip} pick={p} pairCount={pc} pool={pool} |A2|={len(A2)} on2={len(ons2)}')

# ------------------------------------------------------------------ emit Lean
NWIN = len(WINDOWS)
if len(sys.argv) > 1:
    NWIN = int(sys.argv[1])

L = []
A_ = L.append

A_("import LeanReceipts.Block5w")
A_("import Mathlib.Tactic")
A_("")
A_("/-!")
A_("# B5Z — THE S0 ROUTE B'S LOAD DISCHARGE AT THE SIX DNF WINDOWS")
A_("")
A_("Block5w named three hypothesis-form loads per window: `hcert` (the entering")
A_("cert's rung-s invariant `CertInvC s n certN_S`), `DnfDatumN_S` (every")
A_("(F)-pair errs at the pick) and `HeadsCompleteN_S` (every (F)-pair's head is")
A_("recorded). THIS FILE discharges what is true and banks what is false — an")
A_("INDEPENDENT file touching nothing existing, zero sorries. **NO P vs NP")
A_("claim anywhere.**")
A_("")
A_("WHAT HAPPENS TO THE THREE LOADS (all kernel-checked, no tricks):")
A_("")
A_("1. `DnfDatumN_S` — DISCHARGED at all six windows. The class-exact fact the")
A_("   bank's intersection datum rests on: EVERY recorded head FIRES at the")
A_("   OFF-labeled pick (kernel-checked per window; the pick is the bank's own")
A_("   first intersection point, banked in Block5w as `pickN_S_first`), so")
A_("   `dnfVal (t :: rest) p = termSat t p || _ = true ≠ false = satOfBits p`")
A_("   for EVERY rest — the heads-restricted datum holds for all pairs")
A_("   regardless of the rest. THE GRANULARITY LAW: the emission IS the")
A_("   bank's carried provenance, kernel-checked (the datum's content at the")
A_("   pick is entirely the heads' firing pattern; the FULL reading's")
A_("   emptiness is the honest counterweight, banked in Block5w).")
A_("2. `hcert` AS NAMED — REFUTED, banked as a THEOREM per window")
A_("   (`hcertN_S_false : ¬ CertInvC s n certN_S`): Block5w's own FINAL-STEP")
A_("   cover (`coverFSN_S`, an s-term DNF, correct on the entering cert by")
A_("   Block5w's kernel-checked `coverFSN_S_correct`) is the explicit")
A_("   counterexample — the entering cert = the run's A minus its tip does")
A_("   NOT resist s-term DNFs, because the loop's own cover defeats it (that")
A_("   is WHY the tip was appended). The resistance the bank's rung-s data")
A_("   certifies lives at the FULL A-set: `hcertA_N_S : CertInvC s n A_N_S`")
A_("   PROVEN per window (the pairwise cube-checks + the pigeonhole).")
A_("3. `HeadsCompleteN_S` AS NAMED — REFUTED, banked as a THEOREM per window")
A_("   (`headsCompleteN_S_false`) via an explicit (F)-pair whose head is NOT")
A_("   recorded.")
A_("4. THE HONEST NEGATIVE on the step-at-the-pick: the pick's misclassification")
A_("   against the FULL A (`MisclassAtPD A_N_S s pN_S`) is FALSE at all six")
A_("   windows — the explicit dodging DNFs are banked as refutation theorems")
A_("   (`misclassA_N_S_false`: the pick rides the bank's NEW/REPAIR intersection")
A_("   vs the ENTERING CERT, not vs the full A). So Block5w's Route-B step")
A_("   CANNOT close at the pick — banked as a theorem, never glossed.")
A_("5. THE UPGRADE THAT CLOSES: the next rung's OWN A-set (the bank's (n, s+1)")
A_("   run, generator-checked) carries `hcertA2_N_S : CertInvC (s+1) n A'` by")
A_("   the same spread + pigeonhole route (|ON(A')| = s+2 > s+1), giving")
A_("     trackInvC_winN_S_uncond : Closure.TrackInvC (s + 1)")
A_("   UNCONDITIONALLY at all six windows, packaged as `trackInvC_uncond_conj`.")
A_("   NO hypothesis-form loads remain: the resistance is the full content,")
A_("   kernel-checked; no datum or completeness load is consumed.")
A_("")
A_("THE (F)-PAIR SIZES (the honest scope of the DnfDatum discharge): the exact")
A_("defPairF-pair counts per window are generator-re-derived by")
A_("inclusion-exclusion over the silent restpool (NO truncation — the counts")
A_("are banked as literals) and exceed any inline emission, so per the size")
A_("rule the datum is discharged in the COMPACT CHECKED FORM: the count + two")
A_("kernel-checked spot exhibits per window + the head-fires mechanism —")
A_("stated here, never truncated silently.")
A_("")
A_("THE HONESTY: every discharge is from the BANK'S OWN DATA (the generator")
A_("re-derives; no enumeration beyond the banks' recorded listings and the")
A_("toy-scale 2^d-cube censuses the banks already ran — NO 3^16-pattern")
A_("enumeration, NO sweep relaunch). The refutations are theorems, not")
A_("silences. The schema stays per-window (never the uniform claim). Out of")
A_("window: the general class's junk-width terms (inert at width n — the")
A_("junk normalization), larger n, asymptotics. **There is NO P = NP claim")
A_("and NO P ≠ NP claim of any kind here or downstream. NO P vs NP claim")
A_("anywhere.**")
A_("-/")
A_("")
A_("set_option maxHeartbeats 100000000")
A_("set_option maxRecDepth 100000")
A_("")
A_("namespace B5Z")
A_("")
A_("open B5C B5J B5L B5W")
A_("")

# ---------------------------------------------------------------- section 0
A_("/-! ### 0. THE GENERAL MACHINERY (all PROVEN, zero data) -/")
A_("")
A_("theorem bool_ne_true {x : Bool} (h : ¬(x = true)) : x = false := by")
A_("  cases x <;> simp_all")
A_("")
A_("/-- The bit → literal map. -/")
A_("def bitLit : Bool → Lit")
A_("  | true => Lit.one")
A_("  | false => Lit.zero")
A_("")
A_("/-- **THE COMMON CUBE** of two points: the patterns whose fixed literals")
A_("agree with BOTH points — at an agree-position the literal is the common")
A_("bit's value or `Lit.any`, at a disagree-position only `Lit.any` (the")
A_("computationally-checked form: 2^d members, d = the agree-count). -/")
A_("def cubeList : List Bool → List Bool → List (List Lit)")
A_("  | [], [] => [[]]")
A_("  | [], _ => []")
A_("  | _ :: _, [] => []")
A_("  | b1 :: r1, b2 :: r2 =>")
A_("      let rest := cubeList r1 r2")
A_("      if b1 = b2 then")
A_("        (rest.map (fun t => bitLit b1 :: t)) ++ (rest.map (fun t => Lit.any :: t))")
A_("      else rest.map (fun t => Lit.any :: t)")
A_("")
A_("/-- A literal firing on two points is `Lit.any`, or the points agree and")
A_("the literal is the common bit's value. -/")
A_("theorem litSat_two {l : Lit} {c d : Bool} (h1 : litSat l c = true)")
A_("    (h2 : litSat l d = true) : l = Lit.any ∨ (l = bitLit c ∧ c = d) := by")
A_("  cases l with")
A_("  | any => exact Or.inl rfl")
A_("  | one =>")
A_("    cases c <;> cases d <;> simp [litSat] at h1 h2 ⊢ <;> simp [bitLit]")
A_("  | zero =>")
A_("    cases c <;> cases d <;> simp [litSat] at h1 h2 ⊢ <;> simp [bitLit]")
A_("")
A_("/-- **THE CUBE-MEMBERSHIP LEMMA (the spread datum's bridge):** a term")
A_("firing on two points IS a member of their common cube. -/")
A_("theorem cubeList_mem : ∀ (b1 b2 : List Bool) (u : List Lit),")
A_("    u.length = b1.length → b1.length = b2.length →")
A_("    termSat u b1 = true → termSat u b2 = true → u ∈ cubeList b1 b2 := by")
A_("  intro b1")
A_("  induction b1 with")
A_("  | nil =>")
A_("    intro b2 u hu hlen2 hf1 hf2")
A_("    cases b2 with")
A_("    | nil =>")
A_("      cases u with")
A_("      | nil => exact List.mem_cons.mpr (Or.inl rfl)")
A_("      | cons l ls => simp [List.length_cons] at hu")
A_("    | cons c cs => simp [List.length_cons] at hlen2")
A_("  | cons c cs ih =>")
A_("    intro b2 u hu hlen2 hf1 hf2")
A_("    cases b2 with")
A_("    | nil => simp [List.length_cons] at hlen2")
A_("    | cons d ds =>")
A_("      cases u with")
A_("      | nil => simp [List.length_cons] at hu")
A_("      | cons l ls =>")
A_("        have h2 : termSat (l :: ls) (c :: cs) = (litSat l c && termSat ls cs) := rfl")
A_("        rw [h2, Bool.and_eq_true] at hf1")
A_("        have h2' : termSat (l :: ls) (d :: ds) = (litSat l d && termSat ls ds) := rfl")
A_("        rw [h2', Bool.and_eq_true] at hf2")
A_("        have hls : ls.length = cs.length := by")
A_("          rw [List.length_cons, List.length_cons] at hu")
A_("          omega")
A_("        have hlen2' : cs.length = ds.length := by")
A_("          rw [List.length_cons, List.length_cons] at hlen2")
A_("          omega")
A_("        have hmem : ls \u2208 cubeList cs ds :=")
A_("          ih ds ls hls hlen2' hf1.2 hf2.2")
A_("        rcases litSat_two hf1.1 hf2.1 with hany | hval")
A_("        \u00b7 rw [cubeList]")
A_("          split")
A_("          \u00b7 exact List.mem_append.mpr (Or.inr (List.mem_map.mpr \u27e8ls, hmem, by rw [hany]\u27e9))")
A_("          \u00b7 exact List.mem_map.mpr \u27e8ls, hmem, by rw [hany]\u27e9")
A_("        \u00b7 rw [cubeList]")
A_("          split")
A_("          \u00b7 exact List.mem_append.mpr (Or.inl (List.mem_map.mpr \u27e8ls, hmem, by rw [hval.1]\u27e9))")
A_("          \u00b7 next hcd => exact absurd hval.2 hcd")
A_("")
A_("/-- The fire predicate over an OFF list (the Bool form the kernel checks). -/")
A_("def offFire (offl : List (List Bool)) (u : List Lit) : Bool :=")
A_("  offl.any (fun o => termSat u o)")
A_("")
A_("theorem offFire_mem {offl : List (List Bool)} {u : List Lit}")
A_("    (h : offFire offl u = true) : ∃ o ∈ offl, termSat u o = true :=")
A_("  List.any_eq_true.mp h")
A_("")
A_("/-- `termSat` forces the term's width: a firing pair has equal lengths. -/")
A_("theorem termSat_length {u : List Lit} {a : List Bool} (h : termSat u a = true) :")
A_("    u.length = a.length := by")
A_("  induction u generalizing a with")
A_("  | nil =>")
A_("    cases a with")
A_("    | nil => rfl")
A_("    | cons b bs => simp [termSat] at h")
A_("  | cons l ls ih =>")
A_("    cases a with")
A_("    | nil => simp [termSat] at h")
A_("    | cons b bs =>")
A_("      have h2 : termSat (l :: ls) (b :: bs) = (litSat l b && termSat ls bs) := rfl")
A_("      rw [h2, Bool.and_eq_true] at h")
A_("      have := ih h.2")
A_("      show ls.length + 1 = bs.length + 1")
A_("      rw [this]")
A_("")
A_("/-- The filter split (the counting identity). -/")
A_("theorem filter_split_length (l : List (List Bool)) (t : List Lit) :")
A_("    l.length = (l.filter (fun a => termSat t a)).length +")
A_("      (l.filter (fun a => !(termSat t a))).length := by")
A_("  induction l with")
A_("  | nil => simp")
A_("  | cons a as ih =>")
A_("    cases h : termSat t a with")
A_("    | true =>")
A_("      have h1 : (a :: as).filter (fun a => termSat t a)")
A_("          = a :: as.filter (fun a => termSat t a) := List.filter_cons_of_pos h")
A_("      have h2 : (a :: as).filter (fun a => !(termSat t a))")
A_("          = as.filter (fun a => !(termSat t a)) := List.filter_cons_of_neg (by simp [h])")
A_("      rw [h1, h2, List.length_cons, List.length_cons, ih]")
A_("      omega")
A_("    | false =>")
A_("      have h1 : (a :: as).filter (fun a => termSat t a)")
A_("          = as.filter (fun a => termSat t a) := List.filter_cons_of_neg (by simp [h])")
A_("      have h2 : (a :: as).filter (fun a => !(termSat t a))")
A_("          = a :: as.filter (fun a => !(termSat t a)) :=")
A_("        List.filter_cons_of_pos (by simp [h])")
A_("      rw [h1, h2, List.length_cons, List.length_cons, ih]")
A_("      omega")
A_("")
A_("theorem filter_le_len (l : List (List Bool)) (p q : List Bool → Bool)")
A_("    (h : ∀ x, p x = true → q x = true) :")
A_("    (l.filter p).length ≤ (l.filter q).length := by")
A_("  induction l with")
A_("  | nil => simp")
A_("  | cons a as ih =>")
A_("    cases hp : p a with")
A_("    | false =>")
A_("      rw [List.filter_cons_of_neg (by simp [hp])]")
A_("      cases hq : q a with")
A_("      | false => rw [List.filter_cons_of_neg (by simp [hq])]; exact ih")
A_("      | true =>")
A_("        rw [List.filter_cons_of_pos hq, List.length_cons]")
A_("        omega")
A_("    | true =>")
A_("      rw [List.filter_cons_of_pos hp]")
A_("      rw [List.filter_cons_of_pos (h a hp)]")
A_("      rw [List.length_cons, List.length_cons]")
A_("      omega")
A_("")
A_("theorem filter_nested_le (l : List (List Bool)) (p q : List Bool → Bool) :")
A_("    ((l.filter q).filter p).length ≤ (l.filter p).length := by")
A_("  rw [List.filter_filter]")
A_("  exact filter_le_len l (fun a => p a && q a) p")
A_("    (fun x h => by rw [Bool.and_eq_true] at h; exact h.1)")
A_("")
A_("/-- THE COUNTING PIGEONHOLE (the resistance carrier's arithmetic): terms")
A_("each firing on at most one ON point cover at most one ON point each (the")
A_("induction generalizes over the ON list — the IH is consumed on the split).")
A_("-/")
A_("theorem pigeon_count (terms : List (List Lit)) :")
A_("    ∀ ons : List (List Bool),")
A_("      (∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1) →")
A_("      (∀ a ∈ ons, terms.any (fun t => termSat t a) = true) →")
A_("      ons.length ≤ terms.length := by")
A_("  induction terms with")
A_("  | nil =>")
A_("    intro ons _ h2")
A_("    cases ons with")
A_("    | nil => simp")
A_("    | cons b bs =>")
A_("      have hh := h2 b (by simp)")
A_("      simp at hh")
A_("  | cons t ts ih =>")
A_("    intro ons h1 h2")
A_("    have hP1 : (ons.filter (fun a => termSat t a)).length ≤ 1 :=")
A_("      h1 t (by simp)")
A_("    have hsplit := filter_split_length ons t")
A_("    have h1' : ∀ u ∈ ts,")
A_("        ((ons.filter (fun a => !(termSat t a))).filter (fun a => termSat u a)).length ≤ 1 :=")
A_("      by")
A_("      intro u hu")
A_("      have h1u := h1 u (List.mem_cons_of_mem _ hu)")
A_("      exact le_trans (filter_nested_le ons (fun a => termSat u a)")
A_("        (fun a => !(termSat t a))) h1u")
A_("    have h2' : ∀ a ∈ (ons.filter (fun a => !(termSat t a))),")
A_("        ts.any (fun u => termSat u a) = true := by")
A_("      intro a ha")
A_("      obtain ⟨ha_mem, hna⟩ := List.mem_filter.mp ha")
A_("      have ht' : termSat t a = false := by")
A_("        cases hh : termSat t a")
A_("        · rfl")
A_("        · rw [hh] at hna; simp at hna")
A_("      rcases List.any_eq_true.mp (h2 a ha_mem) with ⟨u, hu, hf⟩")
A_("      rcases List.mem_cons.mp hu with rfl | hu'")
A_("      · exact absurd hf (by rw [ht']; simp)")
A_("      · exact List.any_eq_true.mpr ⟨u, hu', hf⟩")
A_("    have hih := ih (ons.filter (fun a => !(termSat t a))) h1' h2'")
A_("    rw [hsplit, List.length_cons]")
A_("    omega")
A_("")
A_("/-- The two-distinct members of a nodup list of length ≥ 2. -/")
A_("theorem two_distinct_of_ge2 {α : Type} [DecidableEq α] {l : List α}")
A_("    (hnd : l.Nodup) (h : 1 < l.length) :")
A_("    ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y := by")
A_("  cases l with")
A_("  | nil => simp at h")
A_("  | cons x xs =>")
A_("    cases xs with")
A_("    | nil => simp at h")
A_("    | cons y ys =>")
A_("      have h1 : x ∉ (y :: ys) := (List.nodup_cons.mp hnd).1")
A_("      refine ⟨x, y, by simp, List.mem_cons_of_mem _ (by simp), ?_⟩")
A_("      intro hxy")
A_("      rw [← hxy] at h1")
A_("      exact absurd (by simp : x ∈ x :: ys) h1")
A_("")
A_("theorem nodup_filter {α : Type} [DecidableEq α] (p : α → Bool) (l : List α)")
A_("    (h : l.Nodup) : (l.filter p).Nodup := by")
A_("  induction l with")
A_("  | nil => simp")
A_("  | cons a as ih =>")
A_("    cases hp : p a with")
A_("    | false =>")
A_("      rw [List.filter_cons_of_neg (by simp [hp])]")
A_("      exact ih ((List.nodup_cons.mp h).2)")
A_("    | true =>")
A_("      rw [List.filter_cons_of_pos hp]")
A_("      exact List.nodup_cons.mpr")
A_("        ⟨fun hmem => (List.nodup_cons.mp h).1 (List.mem_of_mem_filter hmem),")
A_("          ih ((List.nodup_cons.mp h).2)⟩")
A_("")
A_("theorem two_of_filter_ge2 {ons : List (List Bool)} {u : List Lit}")
A_("    (hnd : ons.Nodup)")
A_("    (h : 1 < (ons.filter (fun a => termSat u a)).length) :")
A_("    ∃ b1 b2, b1 ∈ ons ∧ b2 ∈ ons ∧ b1 ≠ b2 ∧")
A_("      termSat u b1 = true ∧ termSat u b2 = true := by")
A_("  have hndf : (ons.filter (fun a => termSat u a)).Nodup := nodup_filter _ _ hnd")
A_("  obtain ⟨x, y, hx, hy, hxy⟩ := two_distinct_of_ge2 hndf h")
A_("  refine ⟨x, y, ?_, ?_, hxy, ?_, ?_⟩")
A_("  · exact (List.mem_filter.mp hx).1")
A_("  · exact (List.mem_filter.mp hy).1")
A_("  · exact (List.mem_filter.mp hx).2")
A_("  · exact (List.mem_filter.mp hy).2")
A_("")
A_("/-- **THE RESISTANCE CARRIER (the pairwise spread datum ⟹ full-width")
A_("resistance):** if every pattern firing on two DISTINCT ON points of cert")
A_("fires on some emitted OFF point, then every m-term DNF with m < |ons| errs")
A_("on cert — each term of a correct DNF is silent on every OFF point (so fires")
A_("≤ 1 ON point), and the pigeonhole needs ≥ |ons| > m terms. The width")
A_("hypothesis is carried for the statement's shape and is NOT consumed (the")
A_("argument is width-free). -/")
A_("theorem resistsFullwidth_of_onSpread {cert : List (List Bool)}")
A_("    {ons offl : List (List Bool)} {m n : Nat}")
A_("    (hnd : ons.Nodup)")
A_("    (hons : ∀ a ∈ ons, a ∈ cert ∧ satOfBits a = true)")
A_("    (hoffl : ∀ o ∈ offl, o ∈ cert ∧ satOfBits o = false)")
A_("    (hcard : m < ons.length)")
A_("    (hspread : ∀ u : List Lit, ∀ b1 ∈ ons, ∀ b2 ∈ ons, b1 ≠ b2 →")
A_("      termSat u b1 = true → termSat u b2 = true → offFire offl u = true) :")
A_("    ResistsFullwidth cert m n := by")
A_("  intro terms hlen _")
A_("  by_contra hno")
A_("  have hcorr : ∀ a ∈ cert, dnfVal terms a = satOfBits a := by")
A_("    intro a ha")
A_("    by_contra hne")
A_("    exact hno ⟨a, ha, hne⟩")
A_("  have hsil : ∀ t ∈ terms, ∀ a ∈ cert, satOfBits a = false → termSat t a = false :=")
A_("    by")
A_("    intro t ht a ha hlab")
A_("    have hv : dnfVal terms a = false := by rw [hcorr a ha, hlab]")
A_("    have hany : terms.any (fun x => termSat x a) = false := hv")
A_("    exact bool_ne_true (List.any_eq_false.mp hany t ht)")
A_("  have h1 : ∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1 := by")
A_("    intro t ht")
A_("    by_contra h2len")
A_("    have hge : 1 < (ons.filter (fun a => termSat t a)).length := by omega")
A_("    obtain ⟨b1, b2, hm1, hm2, hne, hf1, hf2⟩ := two_of_filter_ge2 hnd hge")
A_("    obtain ⟨o, ho, hfireo⟩ := offFire_mem (hspread t b1 hm1 b2 hm2 hne hf1 hf2)")
A_("    obtain ⟨ha_mem, ha_lab⟩ := hoffl o ho")
A_("    have h0 := hsil t ht o ha_mem (by rw [ha_lab])")
A_("    rw [h0] at hfireo")
A_("    simp at hfireo")
A_("  have h2 : ∀ a ∈ ons, terms.any (fun t => termSat t a) = true := by")
A_("    intro a ha")
A_("    obtain ⟨ha_mem, ha_lab⟩ := hons a ha")
A_("    have hv : dnfVal terms a = true := by rw [hcorr a ha_mem, ha_lab]")
A_("    show terms.any (fun t => termSat t a) = true")
A_("    exact hv")
A_("  have hcnt := pigeon_count terms ons h1 h2")
A_("  omega")
A_("")
A_("/-- **THE DnfDatum DISCHARGE'S MECHANISM (general):** if every recorded head")
A_("fires at the OFF-labeled pick, EVERY pair errs at the pick — the value at")
A_("p is the head's fire OR the rest's, and the head's fire alone already")
A_("flips the OFF label. This is the class-exact reason the bank's")
A_("NEW/REPAIR intersection (the pair-err points) contains the pick. -/")
A_("theorem misclassAtPH_of_heads_fire {cert : List (List Bool)} {s : Nat}")
A_("    {heads : List (List Lit)} {p : List Bool}")
A_("    (hoffp : satOfBits p = false)")
A_("    (hfire : heads.all (fun t => termSat t p) = true) :")
A_("    MisclassAtPH cert s heads p := by")
A_("  intro t rest ht _ _")
A_("  rw [B5C.dnfVal_cons]")
A_("  have htf := all_extract (fun t => termSat t p) heads hfire t ht")
A_("  rw [htf, hoffp]")
A_("  simp")
A_("")
A_("/-- The separation bridge: the kernel-checked Bool mirror gives the Prop.")
A_("(`offSeparated`'s ∃ is unbounded — no decide instance — so the bounded")
A_("Bool census is the checkable form, exactly Filters.lean's discipline). -/")
A_("def offSepB (a b : List Bool) : Bool :=")
A_("  (List.range (a.length + b.length + 1)).any (fun i => !(a[i]? == b[i]?))")
A_("")
A_("def mutSepB (cert : List (List Bool)) : Bool :=")
A_("  cert.all fun a => cert.all fun b => a = b || offSepB a b")
A_("")
A_("theorem mutSep_of_mutSepB (cert : List (List Bool)) (h : mutSepB cert = true) :")
A_("    MutuallySep cert := by")
A_("  intro a ha b hb hne")
A_("  have h1 := all_extract (fun a => cert.all fun b => a = b || offSepB a b) cert h a ha")
A_("  have h2 := all_extract (fun b => a = b || offSepB a b) cert h1 b hb")
A_("  rw [Bool.or_eq_true] at h2")
A_("  rcases h2 with hab | hoff")
A_("  · rw [decide_eq_true_eq] at hab")
A_("    exact absurd hab hne")
A_("  · rw [offSepB, List.any_eq_true] at hoff")
A_("    obtain ⟨i, _, hni⟩ := hoff")
A_("    exact ⟨i, by simpa using hni⟩")
A_("")

# ---------------------------------------------------------------- windows
def emit_dispatch(k, ind, tag, base, u, hf1, hf2):
    """The rcases dispatch tree over the k concrete ON points: b1's level then
    b2's; diagonal leaves are absurd, off-diagonal leaves hit the pairchk.
    Explicit bullets keep the tactic layout unambiguous at every nesting."""
    lines = []
    rfls = ' | '.join(['rfl'] * k)
    lines.append('  ' * ind + f'rcases hb1 with {rfls} | hb1')
    for i in range(k):
        lines.append('  ' * ind + f'· rcases hb2 with {rfls} | hb2')
        for j in range(k):
            if i == j:
                lines.append('  ' * (ind + 1) + '· exact False.elim (hne rfl)')
            elif i < j:
                lines.append('  ' * (ind + 1) +
                             f'· exact pairchk{tag}_{base}_{i}_{j} {u} {hf1} {hf2}')
            else:
                lines.append('  ' * (ind + 1) +
                             f'· exact pairchk{tag}_{base}_{j}_{i} {u} {hf2} {hf1}')
        lines.append('  ' * (ind + 1) + '· exact absurd hb2 List.not_mem_nil')
    lines.append('  ' * ind + '· exact absurd hb1 List.not_mem_nil')
    return lines

for wi, (n, s) in enumerate(WINDOWS[:NWIN]):
    r = recs[(n, s)]
    tag = '%d_%d' % (n, s)
    A_(f"/-! #### The window n = {n}, s = {s} -/")
    A_("")
    A_(f"/-- **THE RUN'S FULL A-SET AT ({n},{s})** (the bank's reconstruction.A =")
    A_("Block5w's emitted entering cert ++ its tip; generator-checked) — and the")
    A_("NEXT rung's full A-set (the bank's (n, " + str(s + 1) + ") run, the upgrade's carrier). -/")
    A_(f"def tip{tag} : List Bool := " + bits_lean(r['tip']))
    A_(f"def A{tag} : List (List Bool) := cert{tag} ++ [tip{tag}]")
    A_(f"def A2{tag} : List (List Bool) :=")
    L.extend(emit_bits_list(r['A2']))
    A_("")
    A_("/-- The ON/OFF partitions (the labels by satOfBits). -/")
    A_(f"def ons{tag} : List (List Bool) :=")
    L.extend(emit_bits_list(r['ons']))
    A_(f"def offl{tag} : List (List Bool) :=")
    L.extend(emit_bits_list(r['offs']))
    A_(f"def ons2{tag} : List (List Bool) :=")
    L.extend(emit_bits_list(r['ons2']))
    A_(f"def offl2{tag} : List (List Bool) :=")
    L.extend(emit_bits_list(r['offs2']))
    A_("")
    for base, onsn, offln in [('A', f'ons{tag}', f'offl{tag}'),
                              ('A2', f'ons2{tag}', f'offl2{tag}')]:
        A_(f"theorem {base}{tag}_uniform : ({base}{tag}.all (fun a => a.length == {n})) = true := by decide")
        A_("")
        A_(f"theorem {base}{tag}_uniform_mem : ∀ a ∈ {base}{tag}, a.length = {n} :=")
        A_(f"  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == {n}) {base}{tag}")
        A_(f"    {base}{tag}_uniform a ha)")
        A_("")
        A_(f"theorem part{base}{tag} :")
        A_(f"    ({onsn}.all (fun a => ({base}{tag}.any (fun b => b == a)) && (satOfBits a == true))) = true ∧")
        A_(f"    ({offln}.all (fun o => ({base}{tag}.any (fun b => b == o)) && (satOfBits o == false))) = true ∧")
        A_(f"    ({base}{tag}.all (fun a => ({onsn}.any (fun b => b == a)) || ({offln}.any (fun b => b == a)))) = true :=")
        A_("  by decide")
        A_("")
        A_(f"theorem nd{base}{tag} : {onsn}.Nodup := by decide")
        A_("")
        A_(f"theorem sep{base}{tag} : mutSepB {base}{tag} = true := by decide")
        A_("")
    A_(f"theorem oncount{tag} : {s} < ons{tag}.length := by decide")
    A_("")
    A_(f"theorem oncount2{tag} : {s + 1} < ons2{tag}.length := by decide")
    A_("")
    A_(f"theorem hon{tag} : ∃ a ∈ A{tag}, satOfBits a = true := by decide")
    A_("")
    A_(f"theorem hon2{tag} : ∃ a ∈ A2{tag}, satOfBits a = true := by decide")
    A_("")
    # the labeled-partition bridges (the hons/hoffl the resistance carrier consumes)
    for base, onsn, offln in [('A', f'ons{tag}', f'offl{tag}'),
                              ('A2', f'ons2{tag}', f'offl2{tag}')]:
        A_(f"theorem hons{base}{tag} : ∀ a ∈ {onsn}, a ∈ {base}{tag} ∧ satOfBits a = true := by decide")
        A_("")
        A_(f"theorem hoffl{base}{tag} : ∀ o ∈ {offln}, o ∈ {base}{tag} ∧ satOfBits o = false := by decide")
        A_("")
    # the pairwise cube-checks + their bridges, for A and A2
    for base, onsn, offln in [('A', f'ons{tag}', f'offl{tag}'),
                              ('A2', f'ons2{tag}', f'offl2{tag}')]:
        pts = r['ons'] if base == 'A' else r['ons2']
        k = len(pts)
        for i in range(k):
            A_(f"def on{base}{tag}_{i} : List Bool := " + bits_lean(pts[i]))
        A_("")
        for i in range(k):
            for j in range(i + 1, k):
                A_(f"/-- **THE PAIRWISE SPREAD CHECK ({base}, points {i},{j},")
                A_("kernel-checked):** every member of the two ON points' common")
                A_("cube fires on some OFF point — so no pattern fires on BOTH ON")
                A_("points silently. -/")
                A_(f"theorem cubechk{tag}_{base}_{i}_{j} :")
                A_(f"    (cubeList on{base}{tag}_{i} on{base}{tag}_{j}).all")
                A_(f"      (fun u => offFire {offln} u) = true :=")
                A_("  by decide")
                A_("")
                A_(f"theorem pairchk{tag}_{base}_{i}_{j} :")
                A_(f"    ∀ u : List Lit, termSat u on{base}{tag}_{i} = true →")
                A_(f"      termSat u on{base}{tag}_{j} = true → offFire {offln} u = true :=")
                A_("  by")
                A_("  intro u hf1 hf2")
                A_(f"  have hmem : u ∈ cubeList on{base}{tag}_{i} on{base}{tag}_{j} :=")
                A_("    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2")
                A_(f"  exact all_extract (fun u => offFire {offln} u) _")
                A_(f"    cubechk{tag}_{base}_{i}_{j} u hmem")
                A_("")
        # the dispatch bridge
        A_(f"theorem hspread{base}{tag} : ∀ u : List Lit, ∀ b1 ∈ {onsn}, ∀ b2 ∈ {onsn},")
        A_(f"    b1 ≠ b2 → termSat u b1 = true → termSat u b2 = true → offFire {offln} u = true :=")
        A_("  by")
        A_("  intro u b1 hb1 b2 hb2 hne hf1 hf2")
        A_(f"  simp only [{onsn}, List.mem_cons] at hb1 hb2")
        L.extend(emit_dispatch(k, 1, tag, base, 'u', 'hf1', 'hf2'))
        A_("")
    # the resistance receipts
    A_("/-- **hcert's HONEST DISCHARGE:** the run's FULL A-set carries the")
    A_(f"rung-{s} invariant — uniformity + separation (kernel-checked) + the")
    A_("resistance via the pairwise spread checks and the pigeonhole")
    A_("(|ON| = s+1 > s). -/")
    A_(f"theorem hcertA{tag} : B5C.CertInvC {s} {n} A{tag} :=")
    A_("  by")
    A_(f"    refine ⟨A{tag}_uniform_mem, mutSep_of_mutSepB A{tag} sepA{tag}, ?_⟩")
    A_(f"    exact resistsC_of_resistsFullwidth A{tag}_uniform_mem hon{tag}")
    A_(f"      (resistsFullwidth_of_onSpread (hnd := ndA{tag}) (hons := honsA{tag})")
    A_(f"        (hoffl := hofflA{tag}) (hcard := oncount{tag})")
    A_(f"        (hspread := hspreadA{tag}))")
    A_("")
    A_("/-- **THE UPGRADE'S RESISTANCE RECEIPT:** the NEXT rung's full A-set")
    A_(f"carries the rung-{s + 1} invariant — the same route (|ON(A')| = s+2 >")
    A_(f"{s + 1}). -/")
    A_(f"theorem hcertA2{tag} : B5C.CertInvC {s + 1} {n} A2{tag} :=")
    A_("  by")
    A_(f"    refine ⟨A2{tag}_uniform_mem, mutSep_of_mutSepB A2{tag} sepA2{tag}, ?_⟩")
    A_(f"    exact resistsC_of_resistsFullwidth A2{tag}_uniform_mem hon2{tag}")
    A_(f"      (resistsFullwidth_of_onSpread (hnd := ndA2{tag}) (hons := honsA2{tag})")
    A_(f"        (hoffl := hofflA2{tag}) (hcard := oncount2{tag})")
    A_(f"        (hspread := hspreadA2{tag}))")
    A_("")
    A_("/-- **trackInvC" + tag + "_uncond — THE UNCONDITIONAL WINDOW STEP:** the")
    A_(f"S0 loop's corrected invariant at rung {s + 1}, closed with NO")
    A_("hypothesis-form loads: the bank's own rung-" + str(s + 1) + " certificate (the")
    A_("next rung's full A-set), uniform + separated + resistant, all")
    A_("kernel-checked. -/")
    A_(f"theorem trackInvC{tag}_uncond : Closure.TrackInvC {s + 1} :=")
    A_(f"  ⟨{n}, A2{tag}, hcertA2{tag}⟩")
    A_("")
    A_("/-- **THE HEADS-FIRE DATUM (the DnfDatum discharge carrier):** every")
    A_("recorded head FIRES at the OFF-labeled pick. -/")
    A_(f"theorem headsfire{tag} : (heads{tag}.all (fun t => termSat t p{tag})) = true :=")
    A_("  by decide")
    A_("")
    A_("/-- **THE DnfDatum LOAD, DISCHARGED:** Block5w's hypothesis-form datum")
    A_("holds — via the heads-fire mechanism. -/")
    A_(f"theorem dnfDatum{tag} : DnfDatum{tag} :=")
    A_(f"  misclassAtPH_of_heads_fire (hoffp := pick{tag}_off) (hfire := headsfire{tag})")
    A_("")
    A_("/-- **THE hcert LOAD AS NAMED, REFUTED:** `CertInvC " + f"{s} {n} cert{tag}`")
    A_(f"is FALSE — Block5w's own FINAL-STEP cover (an {s}-term DNF, correct on the")
    A_("entering cert by Block5w's kernel-checked `coverFS" + tag + "_correct`) is the")
    A_("counterexample. Banked as a theorem; the load is discharged in its honest")
    A_(f"form `hcertA{tag}` above (the FULL A-set's invariant). -/")
    A_(f"theorem hcert{tag}_false : ¬ B5C.CertInvC {s} {n} cert{tag} := by")
    A_("  intro h")
    A_(f"  obtain ⟨a, ha, hne⟩ := h.2.2 coverFS{tag} (by decide)")
    A_(f"  exact hne (beq_iff_eq.mp (all_extract")
    A_(f"    (fun a => dnfVal coverFS{tag} a == satOfBits a) cert{tag} coverFS{tag}_correct a ha))")
    A_("")
    A_("/-- **THE HeadsComplete LOAD AS NAMED, REFUTED:** the explicit (F)-pair")
    A_("below defeats the entering cert with an UNRECORDED head. Banked as a")
    A_("theorem. -/")
    A_(f"def hcT{tag} : List Lit :=")
    A_("    " + lit_leans(r['hc_t']))
    A_(f"def hcR{tag} : List (List Lit) :=")
    L.extend(emit_terms_list(r['hc_r']))
    A_(f"theorem headsComplete{tag}_false : ¬ HeadsComplete{tag} := by")
    A_("  intro h")
    A_(f"  have h2d : (cert{tag}.all (fun a => dnfVal (hcT{tag} :: hcR{tag}) a == satOfBits a)) = true :=")
    A_("    by decide")
    A_(f"  have h2 : B5C.defPairF cert{tag} {s} hcT{tag} hcR{tag} :=")
    A_("    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
    A_(f"      (fun a => dnfVal (hcT{tag} :: hcR{tag}) a == satOfBits a) cert{tag} h2d a ha)⟩")
    A_(f"  have h3 := h hcT{tag} hcR{tag} (by decide) h2")
    A_(f"  exact absurd h3 (by simp [hcT{tag}, heads{tag}])")
    A_("")
    A_("/-- **THE STEP-AT-THE-PICK'S HONEST NEGATIVE:** the pick's")
    A_("misclassification against the FULL A is FALSE — the explicit dodging DNF")
    A_(f"below (all {s + 1} terms silent on every OFF(A) point AND at the pick, yet")
    A_(f"covering every ON point of A{tag}) defeats A and errs nowhere at the pick.")
    A_("Banked as a theorem: Block5w's Route-B step CANNOT close at the pick (the")
    A_("pick rides the bank's NEW/REPAIR intersection vs the entering cert, not")
    A_("vs the full A). -/")
    A_(f"def dgT{tag} : List Lit :=")
    A_("    " + lit_leans(r['dg_t']))
    A_(f"def dgR{tag} : List (List Lit) :=")
    L.extend(emit_terms_list(r['dg_r']))
    A_(f"theorem misclassA{tag}_false : ¬ MisclassAtPD A{tag} {s} p{tag} := by")
    A_("  intro h")
    A_(f"  have h2d : (A{tag}.all (fun a => dnfVal (dgT{tag} :: dgR{tag}) a == satOfBits a)) = true :=")
    A_("    by decide")
    A_(f"  have hpf : B5C.defPairF A{tag} {s} dgT{tag} dgR{tag} :=")
    A_("    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
    A_(f"      (fun a => dnfVal (dgT{tag} :: dgR{tag}) a == satOfBits a) A{tag} h2d a ha)⟩")
    A_(f"  have hval := h dgT{tag} dgR{tag} (by decide) hpf")
    A_(f"  rw [pick{tag}_off] at hval")
    A_(f"  have hval2 : dnfVal (dgT{tag} :: dgR{tag}) p{tag} = false := by decide")
    A_("  exact absurd hval2 hval")
    A_("")
    A_("/-- **THE EXACT defPairF-PAIR COUNT (generator-re-derived by")
    A_("inclusion-exclusion over the silent restpool — NO truncation):**")
    A_(f"{r['pc']:,} pairs (the silent restpool has {r['pool']} patterns; the head-pool")
    A_(f"has {len(r['heads'])} recorded heads). The full listing exceeds any inline")
    A_("emission, so the datum is discharged in the COMPACT CHECKED FORM: this")
    A_("count + the spot exhibits below + the head-fires mechanism. -/")
    A_(f"def pairCount{tag} : Nat := {r['pc']}")
    A_("")
    A_(f"theorem pairCount{tag}_beyond : 5000 < pairCount{tag} := by decide")
    A_("")
    for k2, (et, er) in enumerate(r['exs'], 1):
        A_(f"/-- **SPOT EXHIBIT {k2} (kernel-checked):** the recorded head")
        A_(f"`{et}` over the {s}-term rest defeats the entering cert (an (F)-pair in")
        A_("Block5w's `defPairF` sense) AND errs at the pick. -/")
        A_(f"def ex{k2}t{tag} : List Lit :=")
        A_("    " + lit_leans(et))
        A_(f"def ex{k2}r{tag} : List (List Lit) :=")
        L.extend(emit_terms_list(er))
        A_(f"theorem exhibit{k2}{tag} :")
        A_(f"    B5C.defPairF cert{tag} {s} ex{k2}t{tag} ex{k2}r{tag} ∧")
        A_(f"      dnfVal (ex{k2}t{tag} :: ex{k2}r{tag}) p{tag} ≠ satOfBits p{tag} :=")
        A_("  by")
        A_(f"    have h2d : (cert{tag}.all (fun a => dnfVal (ex{k2}t{tag} :: ex{k2}r{tag}) a == satOfBits a)) = true :=")
        A_("      by decide")
        A_(f"    refine ⟨⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
        A_(f"      (fun a => dnfVal (ex{k2}t{tag} :: ex{k2}r{tag}) a == satOfBits a) cert{tag} h2d a ha)⟩, ?_⟩")
        A_("    decide")
        A_("")
    if s == 3:
        X, Y, Z = r['xyz']
        A_("/-- **THE DODGER QUADRUPLE (kernel-checked):** the 4-term DNF")
        A_(f"`{X} / {Y} / {Z} / {Y}` DEFEATS the entering cert `cert{tag}` AND is")
        A_("silent at the pick — so even the UNRESTRICTED datum `MisclassAtPD")
        A_(f"cert{tag} {s} p{tag}` is FALSE at this window: the heads-restriction was")
        A_("load-bearing there. -/")
        A_(f"def dgrX{tag} : List Lit :=")
        A_("    " + lit_leans(X))
        A_(f"def dgrY{tag} : List Lit :=")
        A_("    " + lit_leans(Y))
        A_(f"def dgrZ{tag} : List Lit :=")
        A_("    " + lit_leans(Z))
        A_(f"theorem misclassPD_cert{tag}_false : ¬ MisclassAtPD cert{tag} {s} p{tag} := by")
        A_("  intro h")
        A_(f"  have h2d : (cert{tag}.all (fun a => dnfVal (dgrX{tag} :: [dgrY{tag}, dgrZ{tag}, dgrY{tag}]) a == satOfBits a)) = true :=")
        A_("    by decide")
        A_(f"  have hpf : B5C.defPairF cert{tag} {s} dgrX{tag} [dgrY{tag}, dgrZ{tag}, dgrY{tag}] :=")
        A_("    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract")
        A_(f"      (fun a => dnfVal (dgrX{tag} :: [dgrY{tag}, dgrZ{tag}, dgrY{tag}]) a == satOfBits a)")
        A_(f"      cert{tag} h2d a ha)⟩")
        A_(f"  have hval := h dgrX{tag} [dgrY{tag}, dgrZ{tag}, dgrY{tag}] (by decide) hpf")
        A_(f"  rw [pick{tag}_off] at hval")
        A_(f"  have hval2 : dnfVal (dgrX{tag} :: [dgrY{tag}, dgrZ{tag}, dgrY{tag}]) p{tag} = false := by decide")
        A_("  exact absurd hval2 hval")
        A_("")

# ---------------------------------------------------------------- the package
if NWIN == len(WINDOWS):
    A_("/-! ### 2. THE PACKAGE: the six unconditional window steps + the conjunction -/")
    A_("")
    A_("/-- **THE SIX UNCONDITIONAL WINDOW STEPS, PACKAGED (PROVEN, zero sorries,")
    A_("zero hypothesis-form loads):** the S0 loop's corrected invariant at rung")
    A_("3 at (8,2), (10,2), (12,2) and at rung 4 at (8,3), (10,3), (12,3) — each")
    A_("witnessed by the bank's own next-rung full A-set (uniform + separated +")
    A_("resistant, all kernel-checked via the pairwise cube-checks + the")
    A_("pigeonhole). THE HONEST SCOPE: per-window receipts (the demonstrated")
    A_("form, never the uniform claim — Block5w's `schemaD_not_uniform`")
    A_("discipline); the windows are the six NEW/REPAIR-viable sampled rungs at")
    A_("s ≤ 3; the budget-fragile rungs s ≥ 4 stay named, not claimed")
    A_("(`B5W.FragileRungs`). NO P vs NP claim anywhere. -/")
    A_("theorem trackInvC_uncond_conj :")
    A_("    Closure.TrackInvC 3 ∧ Closure.TrackInvC 3 ∧ Closure.TrackInvC 3 ∧")
    A_("      Closure.TrackInvC 4 ∧ Closure.TrackInvC 4 ∧ Closure.TrackInvC 4 :=")
    A_("  ⟨trackInvC8_2_uncond, trackInvC10_2_uncond, trackInvC12_2_uncond,")
    A_("    trackInvC8_3_uncond, trackInvC10_3_uncond, trackInvC12_3_uncond⟩")
    A_("")

    A_("/-! ### 3. THE HONESTY LEDGER -/")
    A_("")
    A_("/-!")
    A_("**WHAT CLOSED (all PROVEN, zero sorries in this file):**")
    A_("")
    A_("- the DnfDatum loads: `dnfDatum8_2`, `dnfDatum8_3`, `dnfDatum10_2`,")
    A_("  `dnfDatum10_3`, `dnfDatum12_2`, `dnfDatum12_3` — DISCHARGED at all six")
    A_("  windows via the kernel-checked heads-fire datum (every recorded head")
    A_("  fires at the OFF-labeled pick; the pick is the bank's own first")
    A_("  intersection point, `pickN_S_first`);")
    A_("- the hcert loads: `hcert8_2_false`, …, `hcert12_3_false` — the loads AS")
    A_("  NAMED are REFUTED (kernel-checked theorems: Block5w's own FINAL-STEP")
    A_("  covers defeat the entering certs); the honest discharge is")
    A_("  `hcertA8_2`, …, `hcertA12_3` — the FULL A-sets' rung-s invariants")
    A_("  (uniform + separated + resistant via the pairwise cube-checks +")
    A_("  pigeonhole);")
    A_("- the HeadsComplete loads: `headsComplete8_2_false`, …,")
    A_("  `headsComplete12_3_false` — the loads AS NAMED are REFUTED (explicit")
    A_("  unrecorded-head (F)-pairs);")
    A_("- the step-at-the-pick: `misclassA8_2_false`, …, `misclassA12_3_false` —")
    A_("  the pick's misclassification against the FULL A is REFUTED at all six")
    A_("  windows (the explicit dodging DNFs), so Block5w's Route-B step cannot")
    A_("  close at the pick — banked, not glossed;")
    A_("- the upgrade: `hcertA28_2`, … (the next rungs' invariants) +")
    A_("  `trackInvC8_2_uncond`, …, `trackInvC12_3_uncond` + the package")
    A_("  `trackInvC_uncond_conj` — the six unconditional window steps, each")
    A_("  witnessed by the bank's own next-rung certificate.")
    A_("")
    A_("**THE (F)-PAIR SIZES:** the exact per-window pair counts (`pairCountN_S`,")
    A_("generator-re-derived by inclusion-exclusion over the silent restpools) —")
    A_("far beyond the ~5000 inline budget, so the DnfDatum discharge is the")
    A_("COMPACT CHECKED FORM: the counts + two kernel-checked spot exhibits per")
    A_("window + the head-fires mechanism — stated, never truncated silently.")
    A_("")
    A_("**THE HONEST SCOPE:** per-window (the demonstrated form, never the uniform")
    A_("claim); the discharged hcert is the FULL A-set's invariant (the entering")
    A_("cert A-minus-tip is refuted by the loop's own cover — banked, not")
    A_("glossed); the step-at-the-pick is refuted (the pick's datum vs the full")
    A_("A is false — banked); the upgrade rides the bank's next-rung")
    A_("certificates, not the pick; out of window: junk-width terms (inert at")
    A_("width n), larger n, asymptotics. NO uniform ∀-s claim is made anywhere.")
    A_("")
    A_("**The circle is unchanged. Toy-and-filter work only; every schema,")
    A_("measure, predicate and datum above is a FILTER on the receipts and the")
    A_("banks, never a claim about SAT or circuits. A rung that fails is a banked")
    A_("negative. There is NO P = NP claim and NO P ≠ NP claim of any kind here")
    A_("or downstream. NO P vs NP claim anywhere.**")
    A_("-/")
    A_("")
    A_("/-! THE AXIOM AUDIT (the receipt's kernel-checkability record; the prints")
    A_("run at compile time; no sorry, no new oracles introduced by this file). -/")
    for (n, s) in WINDOWS:
        tag = '%d_%d' % (n, s)
        A_(f"#print axioms B5Z.dnfDatum{tag}")
        A_(f"#print axioms B5Z.hcert{tag}_false")
        A_(f"#print axioms B5Z.headsComplete{tag}_false")
        A_(f"#print axioms B5Z.misclassA{tag}_false")
        A_(f"#print axioms B5Z.hcertA{tag}")
        A_(f"#print axioms B5Z.hcertA2{tag}")
        A_(f"#print axioms B5Z.trackInvC{tag}_uncond")
    A_("#print axioms B5Z.trackInvC_uncond_conj")
    A_("")

A_("end B5Z")
A_("")

# ------------------------------------------------------------------ write
out = '\n'.join(L) + '\n'
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(out)
print(f'wrote {OUT} ({len(out)} bytes, {out.count(chr(10))} lines)')
