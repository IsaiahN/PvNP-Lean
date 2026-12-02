from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'an unconditional solver-independent receipt or explicit NP-verifiable A with EF bridge"]\n  ]));'
rows = anchor.rstrip()[:-5] + '],\n' + \
 '    ["Obfuscation implementations (Ananth-Jain-Sahai iO from LWE; Wee-Wichs; Devadas et al; Gay-Pass circular security; branching-program iO; ObliVM; Pich-Santhanam; Efficient Adversaries)","iO candidates rest on LWE/bilinear maps/circular security/falsifiable assumptions; ObliVM is secure computation; the only SAT-A sources are proof-complexity and conditional/nonuniform","no explicit NP-verifiable A; no crossing; P/poly here is nonuniform circuits, not a P vs NP result","an obfuscation construction yielding an explicit NP-verifiable A with EF bridge"],\n' + \
 '    ["Quantum error correction / fault tolerance (Fowler surface codes; Kitaev anyons; Aharonov-Ben-Or threshold; Preskill; Dennis et al; Google Nature 2023; Aaronson NP and physical reality)","threshold theorem and decoder experiments establish reliable BQP simulation below an accuracy threshold; Aaronson explicitly does not believe physical proposals solve NP-complete problems efficiently","no explicit NP-verifiable A; no crossing; reliability of quantum computation is not efficient NP solving","a QEC/physical result with a ground-certified classical Boolean separation or explicit A"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'AI catalogs, ECCC sweep, benchmarks, Zenodo, hardware/compiler, fuzzing, instance-hardness and practical solvers = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
if old not in v:
    old = 'AI catalogs, ECCC sweep, benchmarks, Zenodo, hardware/compiler, fuzzing, instance-hardness and practical solvers = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation and QEC) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 17, parts 1 and 4: obfuscation and QEC (2026-11-28)

Obfuscation implementations: iO candidates rest on LWE, bilinear maps, circular
security or falsifiable assumptions; ObliVM is secure computation; the only
SAT-antichecker sources are proof-complexity and conditional/nonuniform. No
explicit NP-verifiable A, no crossing.

Quantum error correction: threshold theorem, surface codes, Kitaev anyons and
decoder experiments establish reliable BQP simulation below an accuracy
threshold; Aaronson explicitly does not believe physical proposals solve
NP-complete problems efficiently. No A, no crossing.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
