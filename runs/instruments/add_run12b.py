from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an exact checked Boolean receipt, or construction of the input-dependent NP-verifiable A with EF bridge"]\n  ]));'
rows = 'an exact checked Boolean receipt, or construction of the input-dependent NP-verifiable A with EF bridge"],\n' + \
 '    ["Information visualization / cartography / GIS zoom (quadtree grey nodes; Hilbert/Z order; tiled web maps; overview-zoom-filter-details-on-demand; focus+context)","map-design rules, not a crossing: show whole space first including unresolved cells; encode unknown as grey/hatched, distinct from empty; derive boundaries from an index not a freehand mark; preserve context, never delete unexplored cells","rule import; a circled residual is honest only with its cell set, decidable test and update rule; no A, no crossing","an outside frame reporting that a circled region silently converted unknown into done, or a checked Boolean receipt"],\n' + \
 '    ["Knowledge representation / ontology / FCA / description logics (Gruber; Ganter-Wille; OWL 2 W3C; DL complexity; Pich-Santhanam)","OWL 2 EL/QL/RL reasoning is classified in P/AC0/LogSpace; DL trades expressiveness for decidability; FCA handles (0,1)-matrices with exponential output; the only SAT antichecker source is conditional","no explicit NP-verifiable A; no crossing; P vs NP remains open","a ground-certified KR/DL result yielding an explicit NP-verifiable A or Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 12, parts 2-3: visualization and knowledge representation (2026-11-28)

Visualization / cartography: quadtree tri-state (homogeneous known, grey mixed
must refine, blank not rendered), tiled zoom levels, Hilbert/Z locality order,
overview-zoom-filter-details-on-demand and focus+context. A circled residual is
honest only if labeled with its exact cell set, the decidable test that declared
it residual, and an update rule. Rule import only; no crossing.

Knowledge representation / ontology / FCA / DL: OWL 2 EL/QL/RL reasoning is
classified in P/AC0/LogSpace; DL trades expressiveness for decidability; FCA
handles exponential output. No explicit NP-verifiable A, no crossing; the sole
SAT antichecker source remains conditional (Pich-Santhanam).

Both report crosses_to_P_vs_NP = false, constructs_set_A = false. Reversers
named; none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
