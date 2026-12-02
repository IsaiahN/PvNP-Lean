from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an HCI result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an HCI result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Geography / GIS / cartography originals (Tobler first law; Moran I spatial autocorrelation; map projection equal-area vs conformal impossibility; cartographic generalization; kriging Gaussian-process interpolation; GIS data models)\",\"continuous/areal methods: real-valued weights matrix with permutation null, interpolation Z:R^n->R with covariances; map-projection impossibility is a geometric obstruction, not an ell-gap; generalization cannot define a bit of map information in general; the only NP-facing note is TSP decision NP-complete over city distances, a boundary marker\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; TSP note assigned to geometry bucket\",\"a GIS/cartography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. property/distribution-testing/HCI, gaps STATISTICAL not advice-gap) = NO unconditional receipt;'
new = 'all imported closures (incl. GIS/cartography, TSP note a boundary marker) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 28, part 3: geography / GIS / cartography (2026-11-29)

Opened Tobler's first law, Moran's I, map projections, cartographic generalization,
kriging, GIS data models and spatial interpolation. These are continuous/areal
methods: real-valued weights matrices with permutation nulls, interpolation over
Z:R^n->R with covariances; the equal-area-vs-conformal impossibility is a geometric
obstruction, not an ell-gap; generalization cannot define a 'bit' of map
information in general. The only NP-facing statement is TSP decision NP-complete
over city distances, retained as a boundary marker and assigned to computational
geometry. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a GIS result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
