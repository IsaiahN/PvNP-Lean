from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a theology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a theology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Theater / dance / performance studies originals (Stanislavski system Magic If; Brecht epic theatre Not/But estrangement; Grotowski poor theatre; Laban movement analysis 2^3 effort actions; Merce Cunningham chance choreography I-Ching 2^6 hexagrams; Schechner performance studies)\",\"the only Boolean-looking surfaces are Laban's paired effort polarities (2^3 = 8 effort actions) and Cunningham's I-Ching 64 hexagrams (2^6) with coin/card chance operations — movement notation and choreographic decision devices, not SAT encodings or verifiers; Brecht's Not/But is dramaturgical, not Boolean negation\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; chance operations are choreographic, not verifier sampling\",\"a performance-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + theology/metaphysics/architecture/performance = NO premise discharged; proof/worlds false friends; no SAT-A; no receipt;'
new = 'all closures + theology/metaphysics/architecture/performance (Boolean-looking combinatorics not SAT) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 41, part 4: theater / dance / performance studies (2026-11-29)

Opened Stanislavski's system, Brecht's epic theatre, Grotowski's poor theatre,
Laban movement analysis, Merce Cunningham's chance choreography and Schechner's
performance studies. The only Boolean-looking surfaces are Laban's paired effort
polarities (2^3 = 8 effort actions) and Cunningham's I-Ching 64 hexagrams (2^6) with
coin/card chance operations — movement notation and choreographic decision devices,
not SAT encodings or verifiers; Brecht's Not/But is dramaturgical, not Boolean
negation. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a performance-studies
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
