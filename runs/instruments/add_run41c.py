from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a performance-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a performance-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Architecture / building science originals (Vitruvius firmitas/utilitas/venustas; Frei Otto physical form-finding models; Sutherland Sketchpad CAD 1963; Fanger thermal comfort PMV/PPD 1970; Frazer evolutionary architecture; generative design; imported space-layout NP-hardness/Steiner tree)\",\"design criteria and form-finding are qualitative/physical; computation analyses physical model input; the only hardness remark is IMPORTED conditional NP-hardness (space-layout planning, Steiner tree, Euclidean case not even known in NP), used metaphorically, not a Boolean separation; generative compression is temporal, not class collapse\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness imported/conditional\",\"an architecture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + theology/metaphysics/architecture/performance (Boolean-looking combinatorics not SAT) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + theology/metaphysics/architecture/performance = NO premise discharged; imported hardness conditional; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 41, part 3: architecture / building science (2026-11-29)

Opened Vitruvius's triad, Frei Otto's physical form-finding, Sutherland's Sketchpad
(1963), Fanger's thermal comfort (1970), Frazer's evolutionary architecture,
generative design and the imported design-hardness remark. Design criteria and form-
finding are qualitative/physical; computation only analyses physical model input; the
only hardness is imported conditional NP-hardness (space-layout planning, Steiner tree;
the Euclidean case is not even known in NP), used metaphorically, not a Boolean
separation; generative compression is temporal, not a class collapse. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an architecture result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
