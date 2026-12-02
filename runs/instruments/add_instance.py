from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'a fuzzing/testing result yielding an explicit NP-verifiable A with EF bridge"]\n  ]));'
row = 'a fuzzing/testing result yielding an explicit NP-verifiable A with EF bridge"],\n' + \
 '    ["Instance hardness / algorithm selection (SATzilla; runtime prediction; Hard Instances on Demand; Atserias-Muller; Efficient Adversaries CCC 2026; Pich-Santhanam)","empirical hardness models are solver-relative; CONDITIONAL A exists: Efficient Adversaries Condition 2 gives poly-size A with EF proof and yields only NP not in Circuit[n^ell]; Pich-Santhanam converts feasible anticheckers + EF not p-bounded into P!=NP","conditional A and conditional crossing ONLY; no unconditional receipt; hardness is solver-relative","an unconditional discharge of feasible anticheckers and EF not p-bounded, or a checked exact Boolean receipt"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'AI catalogs, ECCC sweep, benchmarks, late Zenodo, hardware/compiler and fuzzing = no receipt;'
if old not in v:
    old = 'ECCC 2026 sweep, proof benchmarks and late Zenodo claims have no receipt;'
new = 'AI catalogs, ECCC sweep, benchmarks, Zenodo, hardware/compiler, fuzzing and instance-hardness = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 16, part 3: instance hardness / algorithm selection (2026-11-28)

Opened SATzilla, runtime prediction, Hard Instances on Demand, Atserias-Muller,
Efficient Adversaries CCC 2026 and Pich-Santhanam. Empirical hardness models are
solver-relative. The strongest result is CONDITIONAL: Efficient Adversaries
Condition 2 gives a poly-size A with an EF proof and implies NP not in
Circuit[n^ell] (non-uniform), while Pich-Santhanam converts feasible anticheckers
plus EF not p-bounded into P!=NP. No unconditional receipt.

constructs_set_A = true only conditionally, crosses_to_P_vs_NP = true only
conditionally. Reverser: an unconditional discharge of the premises, or a
checked exact Boolean receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
