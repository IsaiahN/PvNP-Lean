from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an LP/fixed-point construction yielding an explicit input-dependent NP-verifiable A with EF bridge"]\n  ]));'
row = 'an LP/fixed-point construction yielding an explicit input-dependent NP-verifiable A with EF bridge"],\n' + \
 '    ["Distributed computing originals (Lamport clocks; Byzantine Generals; Paxos; Linial LOCAL model; FLP impossibility; PODC/Dijkstra canon)","happened-before order, consensus thresholds, quorum protocols, round/locality lower bounds and asynchronous impossibility (FLP bivalence); none is a SAT-truth-table construction","no explicit NP-verifiable A; no ell-gap; no crossing; complexity here is round complexity on graphs","a distributed/locality result yielding an explicit NP-verifiable antichecker set A or Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 13, part 3: distributed computing (2026-11-28)

Opened Lamport clocks, Byzantine Generals, Paxos, Linial's LOCAL model, FLP
impossibility and the PODC/Dijkstra canon. These give happened-before order,
agreement thresholds, quorum protocols, round/locality lower bounds and
asynchronous-scheduling impossibility. None constructs an NP-verifiable
antichecker set over SAT truth tables, no ell-gap, no Boolean P vs NP crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a distributed or
locality result yielding an explicit NP-verifiable A. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
