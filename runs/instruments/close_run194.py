from pathlib import Path

Q = chr(34)
NL = chr(10)

# the HTML ledger row (the census was already appended by the inline attempt)
p2 = Path('literature_graph.html')
s2 = p2.read_text(encoding='utf-8')
sep = 'an n=10-ladder result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s2.rfind(sep)
assert idx > 0, 'anchor missing'
ins = idx + len(sep) + 2
assert s2[ins-2:ins] == Q + ']', repr(s2[ins-2:ins])

row = ('THE n=10 LADDER COMPLETE via the LP/MILP pipeline (run 194): WITNESS s=1..12 (the sets 11 to 90 points, '
       'the dual weights INTEGRAL through s=11 with the separated sets exactly (s+1)), then THE FRACTIONAL '
       'TRANSITION at s=12 (nu* = 12.5 - the separated set only 7 - the boundary of the simple certificate), and '
       'COLLAPSE at s=13 (the MILP re-derived the recorded 13-term DNF). THE MINIMUM DNF SIZE FOR SAT_10 IS '
       'EXACTLY 13 (both sides). The per-k trichotomy instantiated at a second problem size; the integral-to-'
       'fractional dual transition is the structural finding of the Move-2 weight-sequence program',
       'the measurement windows at n=8 and n=10 both terminate as the certified per-k trichotomy predicts; the '
       'general-s program continues at growing n with the fractional regime as the new structural object; '
       'reversers: toy-n is not asymptotic evidence, DNF is not general circuits, the LP certificates are finite '
       'scans not inductive proofs over all s',
       'Python-ground TOY receipts (DNF proxy s in 1..13, n=10 complete column); no explicit NP-verifiable A '
       'over SAT for general circuits; no ell-gap; no Boolean crossing',
       'a fractional-dual or growing-n result yielding an explicit NP-verifiable A over SAT or a receipted '
       'Boolean separation')
for f in row:
    assert Q not in f and chr(39) not in f
line = '    [' + ','.join(Q + f + Q for f in row) + ']'
s2 = s2[:ins] + ',' + NL + line + s2[ins:]
p2.write_text(s2, encoding='utf-8')
print('html row inserted')

# the SVG footer
p3 = Path('problem_space_graph.svg')
s3 = p3.read_text(encoding='utf-8')
i = s3.find('IMPORTS: all closes')
start = s3.rfind('<text', 0, i)
end = s3.find('</text>', i) + len('</text>')
elem = s3[start:end]
ot = elem.index('>') + 1
new_text = ('IMPORTS: all closes = NO unconditional NP-verifiable A; only conditional A under NP subset of NC1; '
            'no SAT-A, no receipt, no crossing. LADDERS: n=8 COMPLETE (min DNF exactly 6); n=10 COMPLETE (WITNESS '
            's=1..12, the fractional dual at 12.5; COLLAPSE at 13, min DNF exactly 13). HAND-OFF: effect + name + '
            'source + prediction BEFORE searching.')
print('new footer chars:', len(new_text), '~px:', round(len(new_text) * 4.67))
s3 = s3[:start] + elem[:ot] + new_text + '</text>' + s3[end:]
p3.write_text(s3, encoding='utf-8')
print('svg footer updated')
