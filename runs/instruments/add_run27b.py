from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a musicology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a musicology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Property testing / sublinear algorithms (Goldreich-Goldwasser-Ron distance to property; regular-language trichotomy Theta(1/eps) vs Theta(log(1/eps)/eps) ICALP 2025; sample-based testers Goldreich-Ron; sample-based proofs of proximity Goldberg-Rothblum; dense-vs-bounded-degree constant vs sqrt(N))\",\"SHAPE CHECK: property-testing gaps are DOMAIN-INTERNAL (query/sample complexity as a function of eps and the tested object's OWN length n; labeled samples are draws from the object, not advice about a distribution family); they are NOT the residual's ell^{1-o(1)} advice-of-sampling gap; only Hirahara-Nanashima TR26-052 realizes that gap, in agnostic learning/Pessiland\",\"no explicit NP-verifiable A over SAT truth tables; gaps are a DIFFERENT shape; no Boolean crossing\",\"a property-testing result yielding the residual ell-gap or an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. musicology, mod-12 sets not SAT sets) = NO unconditional receipt;'
new = 'all imported closures (incl. property-testing, gaps DOMAIN-INTERNAL not advice-gap) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 27, part 1: property testing / sublinear algorithms (2026-11-29)

Opened Goldreich-Goldwasser-Ron property testing, the regular-language tester
trichotomy (ICALP 2025, Theta(1/eps) vs Theta(log(1/eps)/eps)), sample-based
testers (Goldreich-Ron), sample-based proofs of proximity (Goldberg-Rothblum) and
the classic dense-vs-bounded-degree constant-vs-sqrt(N) gap. SHAPE CHECK: these
gaps are DOMAIN-INTERNAL - query/sample complexity as a function of eps and the
tested object's own length n, with labeled samples drawn from the object, not
advice about a distribution family. They are NOT the residual's ell^{1-o(1)} vs
O(ell) advice-of-sampling gap; only Hirahara-Nanashima TR26-052 realizes that
gap, in agnostic learning/Pessiland. No explicit NP-verifiable A, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a property-testing
result yielding the residual ell-gap or an explicit NP-verifiable A. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
