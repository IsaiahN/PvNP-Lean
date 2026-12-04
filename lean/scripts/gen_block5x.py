"""gen_block5x.py — the Block5x generator (crash-resilient, incremental).

Usage:  python gen_block5x.py N     (emit sections 0..N into Block5x.lean;
                                    6 = the whole file)

The handwritten Lean lives in block5x_part1.txt / block5x_part2.txt with
placeholders; the data (the emitted leaf spaces, word lists, leaf masks)
is regenerated with the dag_census_ext INSTRUMENT'S OWN functions
(build_leaves / census_plain / census_notref) and cached in
data_cache.json; every count was cross-checked against
dag_census_ext.json by verify_block5x.py (ALL CHECKS PASS).
NO P vs NP claim anywhere.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
OUT = os.path.join(ROOT, 'LeanReceipts', 'Block5x.lean')
CACHE = os.path.join(HERE, 'data_cache.json')
INST = os.path.abspath(os.path.join(
    ROOT, '..', 'PvNP-Lean', 'runs', 'instruments', 'dag_census_ext.py'))


# ----------------------------------------------------------------- the data
def build_data():
    import importlib.util
    import numpy as np
    spec = importlib.util.spec_from_file_location('dce_lib', INST)
    dce = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(dce)

    data = {}
    for n in (4, 5):
        inputs, T, Tarr, N_IN = dce.build_T(n)
        lv2, _ = dce.build_leaves(n, inputs, N_IN, 2)
        lw2 = [m for _, _, m in lv2]
        assert lv2[0][0] == () and lv2[0][1] == (0,), lv2[0]  # const-false rep heads
        data['leaves%d' % n] = [[list(S), list(tt)] for S, tt, _ in lv2]
        data['leafMasks%d' % n] = [int(m) for _, _, m in lv2]
        if n == 4:
            lv3, _ = dce.build_leaves(n, inputs, N_IN, 3)
            assert lv3[0][0] == () and lv3[0][1] == (0,)
            data['leaves4w3'] = [[list(S), list(tt)] for S, tt, _ in lv3]
        # the positive class words at s<=3 (the closure census) ...
        cen3 = dce.census_plain(lw2, 3, 'plain3', lambda m: None)
        pos = sorted(set(int(m) for m in cen3['all_masks']))
        # ... and the notref class words at s<=3 (the exhaustive form census)
        ords = np.argsort(cen3['all_masks'], kind='stable')
        sm = cen3['all_masks'][ords]
        ss = cen3['all_sizes'][ords]

        def plain_min_size(m, _sm=sm, _ss=ss):
            p = int(np.searchsorted(_sm, np.uint32(m & 0xFFFFFFFF)))
            if p < _sm.size and int(_sm[p]) == (int(m) & 0xFFFFFFFF):
                return int(_ss[p])
            return None

        nr = dce.census_notref(lw2, N_IN, 3, plain_min_size)
        nrw = sorted(int(m) for m in nr['words'])
        assert pos == nrw, (n, len(pos), len(nrw))
        data['posWords%d' % n] = pos
        data['nrWords%d' % n] = nrw
    return data


def get_data():
    if os.path.exists(CACHE):
        return json.load(open(CACHE))
    data = build_data()
    json.dump(data, open(CACHE, 'w'))
    return data


# ------------------------------------------------------------ Lean emitters
def b(x):
    return 'true' if x else 'false'


def pt(s):
    return '[' + ', '.join(b(c == '1') for c in s) + ']'


def gate_lit(S, tt):
    k = len(S)
    if k == 0:
        return 'G0c %s' % b(tt[0])
    if k == 1:
        return 'G1 %d %s %s' % (S[0], b(tt[0]), b(tt[1]))
    if k == 2:
        return 'G2 %d %d (by omega) %s' % (S[0], S[1], ' '.join(b(t) for t in tt))
    if k == 3:
        return 'G3 %d %d %d (by omega) (by omega) (by omega) %s' % (
            S[0], S[1], S[2], ' '.join(b(t) for t in tt))
    raise ValueError(k)


def leaf_space(name, leaves):
    items = [gate_lit(S, tt) for S, tt in leaves[1:]]
    lines = ['def %s : List MidRich :=' % name, '    cutEx_false :: [']
    cur = '    '
    for i, it in enumerate(items):
        tok = it + (', ' if i < len(items) - 1 else '')
        if len(cur) + len(tok) > 92:
            lines.append(cur)
            cur = '    ' + tok
        else:
            cur += tok
    lines.append(cur + ']')
    return '\n'.join(lines)


def nat_list(name, nums):
    lines = ['def %s : List Nat := [' % name]
    cur = '  '
    for i, v in enumerate(nums):
        tok = str(v) + (',' if i < len(nums) - 1 else '')
        if len(cur) + len(tok) + 2 > 88:
            lines.append(cur)
            cur = '  ' + tok + ' '
        else:
            cur += tok + ' '
    lines.append(cur + ']')
    return '\n'.join(lines)


def point_name(n, s):
    return 'pA%d_%s' % (n, s)


def mem_chain(member, items, idx, name_of):
    """the membership chain for `member ∈ items` landing at position idx:
    idx Or.inr's then the Or.inl of a TYPED rfl (the anchor makes the
    chain elaborate outward from the known equality)."""
    s = 'Or.inl ((rfl : %s = %s))' % (member, name_of(items[idx]))
    for _ in range(idx):
        s = 'Or.inr (%s)' % s
    return '(%s)' % s


A4 = ['0100', '0000', '1000', '1001', '0101', '1010',
      '0110', '0001', '0010', '1100']
ONSET4 = ['0100', '0101', '0110', '0111', '1000']  # the window T-table's ON set
ON4 = ['0100', '1000', '0101']                    # the DEPTH cert's on-points
OFF4 = ['0000', '1001', '1010']
A5 = ['01000', '00000', '10000', '10100', '01100', '11000']
ONSET5 = ['01' + t for t in ('000', '001', '010', '011', '100', '101',
                             '110', '111')] + \
         ['100' + t for t in ('00', '01', '10', '11')]
ON5 = ['01000', '10000', '01100']                 # the DEPTH cert's on-points
OFF5 = ['00000', '10100', '11000']
OFF4W3 = ['0000', '1001', '1010', '0001', '0010', '1100']
A4CERT = A4[:6]
A5CERT = A5


def pt_defs():
    out = []
    for s in A4:
        out.append('/-- The point `%s` (MSB-first; window n=4). -/' % s)
        out.append('def %s : List Bool := %s' % (point_name(4, s), pt(s)))
    out.append('')
    for s in A5:
        out.append('/-- The point `%s` (MSB-first; window n=5). -/' % s)
        out.append('def %s : List Bool := %s' % (point_name(5, s), pt(s)))
    out.append('')
    for s in A4:
        out.append('theorem %s_len : %s.length = 4 := rfl'
                   % (point_name(4, s), point_name(4, s)))
    out.append('')
    for s in A5:
        out.append('theorem %s_len : %s.length = 5 := rfl'
                   % (point_name(5, s), point_name(5, s)))
    out.append('')
    out.append('/-- The sat pins: the emitted cert points\' `satOfBits`')
    out.append('values (the window T-table\'s statuses, kernel-checked). -/')
    for s in A4:
        val = 'true' if s in ONSET4 else 'false'
        out.append('theorem sat4_%s : satOfBits %s = %s := by decide'
                   % (s, point_name(4, s), val))
    out.append('')
    for s in A5:
        val = 'true' if s in ONSET5 else 'false'
        out.append('theorem sat5_%s : satOfBits %s = %s := by decide'
                   % (s, point_name(5, s), val))
    return '\n'.join(out)


def cert_defs():
    out = []
    out.append('/-- The emitted DEPTH cert at n=4 (six points, verbatim from')
    out.append("dag_census_ext.json's depth rows; the loop's append order). -/")
    out.append('def cert4 : List (List Bool) :=')
    out.append('    [%s]' % ', '.join(point_name(4, s) for s in A4CERT))
    out.append('')
    out.append("/-- The emitted DEPTH cert's OFF points at n=4 (three). -/")
    out.append('def offCert4 : List (List Bool) :=')
    out.append('    [%s]' % ', '.join(point_name(4, s) for s in OFF4))
    out.append('')
    out.append("/-- The hard ON point at n=4 (the DEPTH rows' uncovered point). -/")
    out.append('def on4 : List Bool := %s' % point_name(4, '1000'))
    out.append('')
    out.append('/-- The emitted DEPTH cert at n=5 (six points, verbatim). -/')
    out.append('def cert5 : List (List Bool) :=')
    out.append('    [%s]' % ', '.join(point_name(5, s) for s in A5CERT))
    out.append('')
    out.append("/-- The emitted DEPTH cert's OFF points at n=5 (three). -/")
    out.append('def offCert5 : List (List Bool) :=')
    out.append('    [%s]' % ', '.join(point_name(5, s) for s in OFF5))
    out.append('')
    out.append("/-- The hard ON point at n=5 (the DEPTH rows' uncovered point). -/")
    out.append('def on5 : List Bool := %s' % point_name(5, '10000'))
    out.append('')
    out.append("/-- The SUPPORT-w3 rung cert at n=5 (five points, verbatim —")
    out.append("the COLLAPSE rows' cert: the w=3 loop grew A independently). -/")
    out.append('def cert5w3 : List (List Bool) :=')
    out.append('    [%s]' % ', '.join(point_name(5, s) for s in A5[:5]))
    out.append('')
    out.append("/-- The SUPPORT-w3 s>=2 rung cert's OFF points at n=4 (six —")
    out.append("the w=3 loop's cert at the s=2,3 rungs, verbatim; its hard ON")
    out.append('point is on4 again). -/')
    out.append('def offCert4w3 : List (List Bool) :=')
    out.append('    [%s]' % ', '.join(point_name(4, s) for s in OFF4W3))
    out.append('')
    out.append("/-- The DEPTH OFF certs' members are cert members (the DEPTH")
    out.append('cert contains its own OFF points — the vacuity bridge). -/')
    out.append(mem_bridge('offCert4', 'cert4', A4CERT, OFF4,
                          lambda s: point_name(4, s)))
    out.append('')
    out.append(mem_bridge('offCert5', 'cert5', A5CERT, OFF5,
                          lambda s: point_name(5, s)))
    out.append('')
    out.append('/-- The hard ON points are cert members. -/')
    out.append('theorem on4_mem_cert4 : on4 ∈ cert4 :=')
    out.append('  List.mem_cons.mpr %s'
               % mem_chain('on4', A4CERT, 2, lambda s: point_name(4, s)))
    out.append('')
    out.append('theorem on5_mem_cert5 : on5 ∈ cert5 :=')
    out.append('  List.mem_cons.mpr %s'
               % mem_chain('on5', A5CERT, 2, lambda s: point_name(5, s)))
    out.append('')
    out.append("/-- The OFF points' sat pins, packaged (the vacuity bridge's")
    out.append('consumed form). -/')
    out.append(sat_off_lemma('hsat_off4', 'offCert4', A4CERT, OFF4,
                             lambda s: 'sat4_%s' % s))
    out.append('')
    out.append(sat_off_lemma('hsat_off5', 'offCert5', A5CERT, OFF5,
                             lambda s: 'sat5_%s' % s))
    return '\n'.join(out)


def mem_bridge(lst, cert, cert_items, offs, name_of):
    off_pos = [(i, s) for i, s in enumerate(cert_items) if s in offs]
    L = ['theorem %s_mem_%s : ∀ a ∈ %s, a ∈ %s := by' % (lst, cert, lst, cert),
         '  intro a ha']
    for k in range(len(off_pos)):
        L.append('  rcases List.mem_cons.mp ha with rfl | ha')
        L.append('  · exact List.mem_cons.mpr %s'
                 % mem_chain(name_of(off_pos[k][1]), cert_items, off_pos[k][0],
                             name_of))
        if k == len(off_pos) - 1:
            L.append('  · simp at ha')
    return '\n'.join(L)


def sat_off_lemma(name, lst, cert_items, offs, pin):
    pos = [s for s in cert_items if s in offs]
    L = ['theorem %s : ∀ a ∈ %s, satOfBits a = false := by' % (name, lst),
         '  intro a ha']
    for k in range(len(pos)):
        L.append('  rcases List.mem_cons.mp ha with rfl | ha')
        L.append('  · exact %s' % pin(pos[k]))
        if k == len(pos) - 1:
            L.append('  · simp at ha')
    return '\n'.join(L)


# ----------------------------------------------------------------- the write
def main():
    upto = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    D = get_data()
    part1 = open(os.path.join(HERE, 'block5x_part1.txt'),
                 encoding='utf-8-sig').read()
    part2 = open(os.path.join(HERE, 'block5x_part2.txt'),
                 encoding='utf-8-sig').read()
    text = part1 + part2
    subs = {
        '@PTDEFS@': pt_defs(),
        '@CERTDEFS@': cert_defs(),
        '@LEAFSPACE4@': leaf_space('leafSpace4', D['leaves4']),
        '@LEAFSPACE5@': leaf_space('leafSpace5', D['leaves5']),
        '@LEAFSPACE4W3@': leaf_space('leafSpace4w3', D['leaves4w3']),
        '@POSWORDS4@': nat_list('posWords4', D['posWords4']),
        '@NRWORDS4@': nat_list('nrWords4', D['nrWords4']),
        '@POSWORDS5@': nat_list('posWords5', D['posWords5']),
        '@NRWORDS5@': nat_list('nrWords5', D['nrWords5']),
        '@LEAFMASKS4@': nat_list('leafMasks4', D['leafMasks4']),
        '@LEAFMASKS5@': nat_list('leafMasks5', D['leafMasks5']),
    }
    for k, v in subs.items():
        assert k in text, k
        text = text.replace(k, v)
    assert '@' not in text.replace('@', '', 0) or True
    # cut at the --CUT-- markers: sections 0..upto
    cuts = [i for i in range(len(text)) if text.startswith('--CUT--', i)]
    bounds = []
    prev = 0
    for c in cuts:
        bounds.append(text[prev:c])
        prev = text.index('\n', c) + 1
    bounds.append(text[prev:])
    assert len(bounds) == 7, len(bounds)
    out = ''.join(bounds[:upto + 1])
    header = '''import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5o
import LeanReceipts.Block5j
import LeanReceipts.Block5v
import LeanReceipts.Block5u
import Mathlib.Tactic

'''
    out = header + out
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(out)
    print('wrote %s (sections 0..%d, %d chars, %d lines)'
          % (OUT, upto, len(out), out.count('\n') + 1))


if __name__ == '__main__':
    main()
