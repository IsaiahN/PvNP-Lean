from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground-certified bridge from a topological invariant to Boolean certificate complexity"]\n  ]));'
row = 'a ground-certified bridge from a topological invariant to Boolean certificate complexity"],\n' + \
 '    ["Statistical physics / thermodynamics originals (Barahona 1982 Ising spin glasses; percolation NP-hardness ECCC TR15-132; Bogdanov-Trevisan; Pich-Santhanam; Neukart entropy annealing; Cole-Brown critique of observer claimant; Stanford Encyclopedia)","rigorous receipts import NP-hardness INTO physical models (3D Ising ground states, percolated graphs); thermodynamic claimants are speculative, conjecture-based or refuted; observer claimant explicitly refuted (non-Turing-equivalent model, no nonpolynomiality proof)","no explicit NP-verifiable A; no crossing; hardness flows Boolean -> physics, not physics -> Boolean","a ground-certified physical argument exporting a Boolean separation or explicit NP-verifiable A"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 11, part 3: statistical physics (2026-11-28)

Opened Barahona 1982 NP-hardness of 3D Ising spin-glass ground states,
percolation NP-hardness (ECCC TR15-132), Bogdanov-Trevisan average-case survey,
Pich-Santhanam, Neukart thermodynamic claimant, Cole-Brown critique of the
observer claimant, and Stanford Encyclopedia. Rigorous receipts import
NP-hardness INTO physical models; they never export a separation out. Entropy
annealing is a heuristic; the observer claimant is refuted as a non-Turing-
equivalent model with no nonpolynomiality proof. No explicit NP-verifiable A
and no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground-certified
physical argument exporting a Boolean separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
