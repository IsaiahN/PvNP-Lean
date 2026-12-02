from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a human-geography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a human-geography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Physical metallurgy / materials closure (agent returned mixed frontier sources: generalized Gibbs phase rule polytope geometry; CALPHAD Gibbs-energy minimization; quantum MCSP anticheckers conditional on QCMA subset BQC[poly]; Pich-Santhanam TR23-199; Lucy Ham CSP gap conditional on P!=NP; Aaronson TR17-004 barriers; homological P!=NP preprint UNVERIFIED)\",\"metallurgy sources (phase-rule polytope geometry, CALPHAD numerical minimization) treat 'complexity' geometrically/numerically; the frontier anticheckers are over arbitrary f truth tables and conditional (QCMA collapse or EF not p-bounded + S^1_2); the homological P!=NP claim (arXiv 2510.17829) is UNREVIEWED and already recorded as unverified; no crossing\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no receipted Boolean crossing; frontier sources recorded honestly\",\"a metallurgy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + relativity/criminology/human-geography = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + metallurgy(homological P!=NP preprint UNVERIFIED) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 47, part 2: physical metallurgy / materials (2026-11-29)

The research agent returned mixed frontier sources alongside metallurgy originals;
recorded honestly. Phase-rule polytope geometry and CALPHAD Gibbs-energy minimization
treat "complexity" geometrically/numerically; the frontier anticheckers are over
arbitrary f truth tables and conditional (QCMA subset BQC[poly], or EF not p-bounded
plus S^1_2-provability); Lucy Ham's CSP gap is conditional on P!=NP; Aaronson's survey
documents the barriers. The homological P!=NP claim (arXiv 2510.17829) is an unreviewed
preprint already recorded as unverified — not a receipt. No explicit NP-verifiable A,
no ell-gap, no receipted Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; CC<-PC conditional
and the separation preprint unverified. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
