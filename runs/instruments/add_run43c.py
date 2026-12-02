from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a non-classical logic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a non-classical logic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Botany / plant biology closure (agent returned FRONTIER sources, not botany originals: Efficient Adversaries CCC 2026 Item 2; Pich-Santhanam arXiv 2312.08163/TR23-199; TR17-144; iEF derandomization ICALP 2024; quantum MCSP; SecSIG 2026-11-26 status; Joshua.plus Lean workbench)\",\"the A over SAT truth tables has unconditional existence only by nonconstructive Lipton-Young case analysis plus conditional feasibility/S^1_2-provability; the ell-gap is realized only as a conditional implication from provably constructive anticheckers (Item 2); SecSIG (26 Nov 2026) records P vs NP open with all hardness conditional; botany-side receipts absent\",\"no explicit NP-verifiable A; ell-gap conditional; no Boolean crossing; frontier sources recorded honestly\",\"a botany result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + anthropology/non-classical-logics = NO premise discharged; validity coNP/Sigma_2 domain-internal; no SAT-A; no receipt;'
new = 'all closures + botany(frontier sources) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 43, part 2: botany / plant biology (2026-11-29)

The research agent returned frontier complexity sources rather than botany originals;
recorded honestly. The A over SAT truth tables has unconditional existence only via
nonconstructive Lipton-Young case analysis plus conditional feasibility/S^1_2-
provability; the ell-gap is realized only as a conditional implication from provably
constructive anticheckers (Efficient Adversaries Item 2); SecSIG (26 Nov 2026) records
P vs NP open with all hardness conditional; a Lean workbench records missing p-time
and S^1_2-provability steps. No explicit NP-verifiable A, no unconditional ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; all crossings
carry extra antecedents. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
