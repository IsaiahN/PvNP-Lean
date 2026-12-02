from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'an unconditional discharge of feasible anticheckers and EF not p-bounded, or a checked exact Boolean receipt"]\n  ]));'
row = 'an unconditional discharge of feasible anticheckers and EF not p-bounded, or a checked exact Boolean receipt"],\n' + \
 '    ["Practical optimization solvers (HiGHS; Gurobi; OR-Tools CP-SAT; SCIP; SAT solver; OPS magnification; cslib issue 4383; locality barrier)","per-model optimality certificates, heuristics, timeouts and empirical speed; OPS Lemma 4.1 antichecker is conditional on NP subset of P/poly; the ell in tensor-power proofs is not the sampling ell-gap; AH refuted","no explicit unconditional NP-verifiable A; no ell-gap; no crossing; P vs NP remains open","an unconditional solver-independent receipt or explicit NP-verifiable A with EF bridge"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'AI catalogs, ECCC sweep, benchmarks, Zenodo, hardware/compiler, fuzzing and instance-hardness = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
if old not in v:
    old = 'AI catalogs, ECCC sweep, benchmarks, late Zenodo, hardware/compiler and fuzzing = no receipt;'
new = 'AI catalogs, ECCC sweep, benchmarks, Zenodo, hardware/compiler, fuzzing, instance-hardness and practical solvers = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 16, part 4: practical optimization solvers (2026-11-28)

Opened HiGHS, Gurobi, OR-Tools CP-SAT, SCIP, SAT solver, OPS magnification,
cslib issue 4383 and the locality barrier. Evidence is per-model optimality
certificates, heuristics, timeouts and empirical speed. OPS Lemma 4.1's
antichecker is conditional on NP subset of P/poly; the ell in tensor-power proofs
is not the sampling ell-gap; AH was refuted. No explicit unconditional
NP-verifiable A, no ell-gap, no crossing; P vs NP remains open.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
receipt or explicit NP-verifiable A with EF bridge. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
