from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a medical-informatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a medical-informatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Structural / civil engineering originals (limit state design ULS/SLS LRFD; Euler buckling critical load eigenvalue criterion; finite element method solution verification/a posteriori error estimation; stress-strain Young modulus/yield; structural reliability G(X) limit state function probabilistic integration; building code compliance inspection; probabilistic design)\",\"'verification'/'limit state'/'failure mode' are DOMAIN-INTERNAL: FEM solution verification/error estimation, fitness-for-use checks against physical failure criteria (buckling/yielding/fracture), and regulatory code-compliance inspection; LRFD factors from failure probability; no SAT truth tables or verifier\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; structural verification is not NP verification\",\"a structural result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Automotive / vehicle dynamics originals (3-DoF bicycle model multibody ODE; Pacejka Magic Formula tire curve fits 10-20 coefficients; automotive aerodynamics drag ~ v^2; Otto cycle eta=1-1/r^(gamma-1); iterated suspension hardpoint design; autonomous driving survey localization/mapping/perception/planning)\",\"all continuous physical/ODE models or algorithmic architecture surveys; the only intractability remark is conditional and numerical (no closed-form ODE solutions); Pacejka coefficient fitting is not an NP-verifiable certificate; no SAT encoding, antichecker or advice gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; vehicle models are continuous\",\"an automotive result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + model-checking/NN-verification = NO premise discharged; per-model/per-network verification != Boolean; no SAT-A; no receipt;'
new = 'all closures + structural/automotive = NO premise discharged; physical verification != NP; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 58, part 1: structural / civil engineering (2026-11-29)

Opened limit state design, Euler buckling, FEM solution verification, stress-strain curves,
structural reliability, building code inspection and probabilistic design. Verification is
domain-internal: FEM solution verification, fitness-for-use against physical failure criteria
and regulatory code-compliance inspection; no SAT truth tables or verifier. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: structural verification is
not NP verification. Circle unchanged.

## Automation run 58, part 3: automotive / vehicle dynamics (2026-11-29)

Opened the bicycle model, Pacejka Magic Formula, automotive aerodynamics, the Otto cycle,
suspension design and an autonomous-driving survey. All are continuous physical/ODE models or
algorithmic architecture surveys; the only intractability remark is conditional and numerical;
coefficient fitting is not an NP-verifiable certificate. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: vehicle models are continuous.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
