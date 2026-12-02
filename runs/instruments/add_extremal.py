from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a worst-case polynomial SAT algorithm, or an explicit NP-verifiable NO-instance set A"]\n  ]));'
row = 'a worst-case polynomial SAT algorithm, or an explicit NP-verifiable NO-instance set A"],\n' + \
 '    ["Extremal combinatorics / graph theory originals (Erdos probabilistic method; Ramsey R(3,8)/R(3,9) certificates; Szemeredi regularity; graphons; container method; graph removal; explicit expanders)","probabilistic method is explicitly nonconstructive; Ramsey certificates are huge per-instance proofs, not poly-size NP-verifiable A; regularity has tower-type bounds; containers/fingerprints and expanders are counting/seed-output tools","no explicit NP-verifiable A over SAT truth tables; no ell-gap; no crossing","an explicit input-dependent NP-verifiable antichecker set A with EF-proved transformation, or an adaptive gap-closing reduction"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB originals) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 10, part 2: extremal combinatorics (2026-11-28)

Opened Erdos probabilistic method, Ramsey theorem and SAT+CAS/DRAT-trim
certificates for R(3,8)/R(3,9), Szemeredi regularity, graphons, container
method, graph removal lemma, explicit expanders. The probabilistic method is
explicitly nonconstructive; Ramsey certificates are huge per-instance proofs;
regularity has tower-type bounds; containers and expanders are counting/seed-
output tools. No explicit NP-verifiable antichecker set A over SAT truth
tables, no ell^{1-o(1)} vs O(ell) sampling gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit
input-dependent NP-verifiable A with EF-proved transformation, or an adaptive
gap-closing reduction. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
