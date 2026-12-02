from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground-certified KR/DL result yielding an explicit NP-verifiable A or Boolean separation"]\n  ]));'
row = 'a ground-certified KR/DL result yielding an explicit NP-verifiable A or Boolean separation"],\n' + \
 '    ["History / philosophy of proof (Hilbert program; Godel incompleteness; Lakatos; Thurston; Mac Lane; Curry-Howard; SEP mathematical explanation)","proof is a social/critical achievement, a leading idea organizing steps, and a fallible thought-experiment; a map/plan/transcript is not the proof; checkers verify against an independently fixed relation/type","rule import; a map claiming to be the proof is a category mistake; no A, no crossing","a verifier/checker receipt against an independently fixed relation, or a Lakatosian counterexample"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 12, part 4: history / philosophy of proof (2026-11-28)

Opened Hilbert's program, Godel incompleteness (SEP), Lakatos, Thurston's
"On proof and progress", Mac Lane, Curry-Howard and SEP mathematical
explanation. Proof is a social/critical achievement, a leading idea organizing
steps, and a fallible thought-experiment; a map, plan or transcript is not the
proof. Checkers verify against an independently fixed relation or type; no
document certifies itself. A map claiming to be the theorem is a category
mistake. No explicit NP-verifiable A and no crossing.

Reverser: a checker receipt against an independently fixed relation, or a
Lakatosian counterexample. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
