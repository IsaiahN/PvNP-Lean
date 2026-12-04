#!/usr/bin/env python3
"""emit_block5q.py - substitutes the verified census data into
scripts/Block5q.template.lean and writes LeanReceipts/LeanReceipts/Block5q.lean."""
import os, itertools
import gen_block5q as G

def b(x):
    return 'true' if x else 'false'

def bl(ts):
    return '[' + ', '.join(b(t) for t in ts) + ']'

def gate_lit(rep):
    ws, tt = rep
    if len(ws) == 0:
        return 'G0c %s' % b(tt[0])
    if len(ws) == 1:
        return 'G1 %d %s %s' % (ws[0], b(tt[0]), b(tt[1]))
    return 'G2 %d %d (by omega) %s' % (ws[0], ws[1], ' '.join(b(t) for t in tt))

def pt_lit(bits):
    return '[' + ', '.join(b(x) for x in bits) + ']'

def fire_pattern(mask, pts, n):
    out = []
    for a in pts:
        v = sum(bb << (n - 1 - i) for i, bb in enumerate(a))
        out.append((mask >> v) & 1)
    return out

def cover_gates(circuits):
    gates = []
    for c in circuits:
        for g in c['gates']:
            tt = tuple(g['tt'])
            ws = g['wires']
            if len(ws) == 1:
                gates.append('G1 %d %s %s' % (ws[0], b(tt[0]), b(tt[1])))
            else:
                gates.append('G2 %d %d (by omega) %s' % (ws[0], ws[1], ' '.join(b(t) for t in tt)))
    return 'Ac0Rich.mk [' + ', '.join(gates) + ']'

def emit(windows, sruns, iruns, outdir):
    C6, C8 = windows[6], windows[8]
    R6 = {s: C6['rungs'][s] for s in (1, 2, 3)}
    R8 = {s: C8['rungs'][s] for s in (1, 2, 3)}
    subs = {}

    subs['CENSUS6'] = ',\n    '.join(gate_lit(r) for r in C6['base_reps'])
    subs['CENSUS8'] = ',\n    '.join(gate_lit(r) for r in C8['base_reps'])

    dom, match = [], []
    for n, C in ((6, C6), (8, C8)):
        dom_n, match_n = [], []
        for k in range(3):
            for S in itertools.combinations(range(n), k):
                for t in range(1 << (1 << k)):
                    tt = tuple((t >> r) & 1 for r in range(1 << k))
                    mm = G.gate_mask(n, S, tt)
                    dom_n.append((S, tt))
                    match_n.append(C['base_index'][mm])
        if n == 6:
            dom6, match6 = dom_n, match_n
        else:
            dom8, match8 = dom_n, match_n
    subs['DOM6'] = ',\n    '.join('(%s, %s)' % (
        '[' + ', '.join(str(w) for w in ws) + ']', bl(tt)) for ws, tt in dom6)
    subs['MATCH6'] = ', '.join(str(i) for i in match6)
    subs['DOM8'] = ',\n    '.join('(%s, %s)' % (
        '[' + ', '.join(str(w) for w in ws) + ']', bl(tt)) for ws, tt in dom8)
    subs['MATCH8'] = ', '.join(str(i) for i in match8)

    for i in range(5):
        subs['PT6_%d' % i] = pt_lit(R6[2]['cert'][i])
    subs['LAB6'] = bl(R6[2]['labels'])
    subs['P6'] = pt_lit(R6[2]['p'])
    for i in range(3):
        subs['PT6S1_%d' % i] = pt_lit(R6[1]['cert'][i])
    subs['LAB6S1'] = bl(R6[1]['labels'])
    subs['P6S1'] = pt_lit(R6[1]['p'])
    for i in range(15):
        subs['PT8_%d' % i] = pt_lit(R8[2]['A'][i])
    for i in (11, 12, 13, 14):
        subs['PT8S3_%d' % i] = pt_lit(R8[3]['A'][i])
    subs['LAB8S2'] = bl(R8[2]['labels'])
    subs['LAB8S3'] = bl(R8[3]['labels'])
    subs['P8'] = pt_lit(R8[2]['p'])
    for i in range(3):
        subs['PT8S1_%d' % i] = pt_lit(R8[1]['cert'][i])
    subs['LAB8S1'] = bl(R8[1]['labels'])
    subs['P8S1'] = pt_lit(R8[1]['p'])

    subs['COVER6S1'] = cover_gates(R6[1]['cover'])
    subs['COVER6S2'] = cover_gates(R6[2]['cover'])
    subs['COVER8S1'] = cover_gates(R8[1]['cover'])
    subs['COVER8S2'] = cover_gates(R8[2]['cover'])
    subs['COVER8S3'] = cover_gates(R8[3]['cover'])

    # the n = 6 s = 2 machinery
    subs['RESTIDX'] = ', '.join('(%d, %d)' % rep for _, rep in R6[2]['rest_list'])
    sigpts6 = R6[2]['cert'] + [R6[2]['p']]
    subs['HEADSIG'] = ',\n    '.join(
        bl(fire_pattern(m, sigpts6, 6)) for m in C6['base_masks'])
    subs['RESTSIG'] = ',\n    '.join(
        bl(fire_pattern(m, sigpts6, 6)) for m, _ in R6[2]['rest_list'])
    # the DISTINCT fire-signature groups (the instrument's fire-set decomposition)
    head_sigs = [tuple(fire_pattern(m, sigpts6, 6)) for m in C6['base_masks']]
    rest_sigs = [tuple(fire_pattern(m, sigpts6, 6)) for m, _ in R6[2]['rest_list']]
    subs['HSIGGRP6'] = ',\n    '.join(bl(g) for g in dict.fromkeys(head_sigs))
    subs['RSIGGRP6'] = ',\n    '.join(bl(g) for g in dict.fromkeys(rest_sigs))
    f6s2 = [(hi, j) for hi, j, _ in R6[2]['F']]
    assert len(f6s2) == 2716, len(f6s2)
    subs['F6S2'] = ', '.join('(%d, %d)' % e for e in f6s2)

    f6s3 = [(hi, rep[0], rep[1], rep[2]) for hi, _, rep in R6[3]['F']]
    assert len(f6s3) == 46792, len(f6s3)
    subs['F6S3'] = ', '.join('(%d, %d, %d, %d)' % e for e in f6s3)

    f8s3 = [(hi, rep[0], rep[1], rep[2]) for hi, _, rep in R8[3]['F']]
    assert len(f8s3) == 40, len(f8s3)
    subs['F8S3'] = ', '.join('(%d, %d, %d, %d)' % e for e in f8s3)

    d6 = R6[1]['dodger_rep']
    d8 = R8[1]['dodger_rep']
    subs['DODGE6H'] = gate_lit((d6[0]['wires'], tuple(int(c) for c in d6[0]['tt'])))
    subs['DODGE6R'] = gate_lit((d6[1]['wires'], tuple(int(c) for c in d6[1]['tt'])))
    subs['DODGE8H'] = gate_lit((d8[0]['wires'], tuple(int(c) for c in d8[0]['tt'])))
    subs['DODGE8R'] = gate_lit((d8[1]['wires'], tuple(int(c) for c in d8[1]['tt'])))

    subs['C0I6'] = str(C6['base_index'][0])
    subs['C0I8'] = str(C8['base_index'][0])

    tpl_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            'Block5q.template.lean')
    with open(tpl_path, encoding='utf-8') as f:
        text = f.read()
    for k, v in subs.items():
        text = text.replace('@%s@' % k, v)
    leftover = [w for w in text.split('@') if False]
    if '@' in text:
        i = text.index('@')
        raise SystemExit('UNSUBSTITUTED MARKER near: %r' % text[i:i + 40])
    out = os.path.join(outdir, 'Block5q.lean')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(text)
    print('emitted %s (%d bytes)' % (out, len(text)))


if __name__ == '__main__':
    windows, sruns, iruns = G.build_all()
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    emit(windows, sruns, iruns, os.path.join(here, 'LeanReceipts'))
