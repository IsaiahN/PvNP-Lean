from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a property-testing result yielding the residual ell-gap or an explicit NP-verifiable A"]\n  ]));'
newrow = '''a property-testing result yielding the residual ell-gap or an explicit NP-verifiable A"],
    ["Distribution testing / sample complexity originals (Batu-Fortnow-Rubinfeld-Smith-White closeness Theta(n^{2/3}); collision-based uniformity Theta(n^{1/2}/eps^2); Perez-Guijarro BPP/samp proper subset P/poly; Hirahara-Nanashima TR26-052; Bogdanov-Trevisan average-case barriers)\",\"SHAPE CHECK: distribution-testing gaps are information-theoretic SAMPLE-COUNT gaps with matching upper/lower bounds (collision/moment/Chebyshev), not the residual's approximation-RATIO gap over parameter ell; the ell-gap exists only in Hirahara-Nanashima TR26-052 (Pessiland/agnostic learning, approximation factors, left open); BPP/samp training sets are a different notion of sampling advice\",\"no explicit NP-verifiable A over SAT truth tables; DIFFERENT gap shape; no Boolean crossing; average-case-from-worst-case transfer has barrier results\",\"a distribution-testing result yielding the residual ell-gap or an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. property-testing, gaps DOMAIN-INTERNAL not advice-gap) = NO unconditional receipt;'
new = 'all imported closures (incl. property/distribution-testing, gaps STATISTICAL not advice-gap) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 27, part 2: distribution testing / sample complexity (2026-11-29)

Opened Batu-Fortnow-Rubinfeld-Smith-White closeness testing (Theta(n^{2/3})),
collision-based uniformity testers (Theta(n^{1/2}/eps^2)), Perez-Guijarro's
BPP/samp proper subset P/poly, Hirahara-Nanashima TR26-052 and Bogdanov-Trevisan
average-case barriers. SHAPE CHECK: distribution-testing gaps are information-
theoretic sample-count gaps with matching upper/lower bounds (collision/moment/
Chebyshev arguments), NOT the residual's approximation-RATIO gap over parameter
ell. The ell-gap exists only in Hirahara-Nanashima (Pessiland/agnostic learning,
approximation factors, left open); BPP/samp training sets are a different notion.
No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a distribution-
testing result yielding the residual ell-gap or an explicit NP-verifiable A. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
