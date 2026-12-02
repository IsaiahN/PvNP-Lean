from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a clinical-trials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a clinical-trials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Fisheries / aquaculture originals (Beverton-Holt stock-recruitment 1957 closed-form in 1/n; Ricker model 1954 bifurcation dynamics; maximum sustainable yield logistic derivation; aquaculture/IMTA systems; fisheries management quotas/EBFM/Ecopath; virtual population analysis cohort reconstruction)\",\"stock-recruitment models are analytic/recursive with complex dynamics descriptive (bifurcation diagrams); MSY optimizes over continuous population variables, not Boolean formulas; 'virtual' in VPA means stock reconstruction, not a verifier/antichecker; stock-assessment 'computationally intensive' is descriptive, not a hardness theorem\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; continuous population models\",\"a fisheries result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + paleontology/clinical-trials = NO premise discharged; statistical significance != NP verification; no SAT-A; no receipt;'
new = 'all closures + fisheries = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 52, part 4: fisheries / aquaculture (2026-11-29)

Opened the Beverton-Holt stock-recruitment model (1957), the Ricker model (1954),
maximum sustainable yield, aquaculture/IMTA systems, fisheries management and virtual
population analysis. Stock-recruitment models are analytic/recursive with complex dynamics
descriptive (bifurcation diagrams); MSY optimizes over continuous population variables,
not Boolean formulas; "virtual" in VPA means stock reconstruction, not a verifier; stock-
assessment "computationally intensive" is descriptive, not a hardness theorem. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: continuous population
optimization is not Boolean SAT. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
