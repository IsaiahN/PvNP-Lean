from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a graph-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a graph-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Algebraic geometry originals (Hilbert Nullstellensatz effective degree bounds Mayr-Meyer; Bezout theorem; Grothendieck schemes EGA; affine/projective varieties; elimination theory SAT presumed-hard; computational algebraic geometry; main theorem of elimination)\",\"Nullstellensatz/Bezout degree bounds are exponential or doubly-exponential complexity facts about algebraic models; elimination theory is the only source naming SAT, as presumed-hard (an ASSUMPTION, not a constructed NO-instance set); schemes/varieties are structural; GCT is a separate closure already opened\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; algebraic complexity is model-internal\",\"an algebraic-geometry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + graph-theory (Ramsey/minors non-constructive) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + algebraic-geometry (elimination SAT presumed-hard assumption) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 38, part 1: algebraic geometry (2026-11-29)

Opened Hilbert's Nullstellensatz effective degree bounds (Mayr-Meyer), Bezout's
theorem, Grothendieck schemes (EGA), affine/projective varieties, elimination theory,
computational algebraic geometry and the main theorem of elimination. Nullstellensatz
and Bezout bounds are exponential or doubly-exponential complexity facts about
algebraic models; elimination theory is the only source naming SAT, as "presumably
hard" (an assumption, not a constructed NO-instance set); schemes and varieties are
structural; GCT is a separate closure already opened. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an algebraic-geometry
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
