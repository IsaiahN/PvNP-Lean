from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a distributed/locality result yielding an explicit NP-verifiable antichecker set A or Boolean separation"]\n  ]));'
row = 'a distributed/locality result yielding an explicit NP-verifiable antichecker set A or Boolean separation"],\n' + \
 '    ["Molecular / DNA computing originals (Adleman 1994; P systems; CRN reachability SWAT 2026; tile self-assembly; Pich-Santhanam)","DNA NP-solving needs exponentially many molecules and was abandoned for scaling; P systems give conditional frontiers; CRN/self-assembly give completeness and an OPEN gap; no NP-verifiable A","no explicit NP-verifiable antichecker set A; no ell-gap; no crossing; Adleman says definitive answers premature","a molecular construction yielding an explicit NP-verifiable A or realized sampling gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed/molecular) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 13, part 4: molecular / DNA computing (2026-11-28)

Opened Adleman 1994 DNA computing, P systems, CRN reachability (SWAT 2026),
tile self-assembly and Pich-Santhanam. DNA NP-solving requires exponentially
many molecules and was abandoned for scaling; P systems give conditional
frontiers; CRN and self-assembly give completeness classifications with an
explicitly OPEN gap. No NP-verifiable antichecker set A over SAT truth tables,
no ell-gap, no Boolean P vs NP crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a molecular
construction yielding an explicit NP-verifiable A. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
