from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a psychometrics result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
rows = '''a psychometrics result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["PREMISE ZOOM 1 - EF not p-bounded (Pich-Santhanam; ECCC TR26-316 AC0[2]-Frege; FOCS-25 EF-PAP NP-complete; arXiv 2406.10476 v30 unrefereed claim; Zenodo 24633099)\",\"fresh 2025-2026 sources: first unconditional hard instances for depth-d AC0[2]-Frege, quasipoly AC0-Frege proofs, EF-PAP NP-complete (automation hardness, not size lower bound); one unrefereed v30 preprint claims no Frege system is p-bounded but has a withdrawn version and no verification; a 2026-11-28 Zenodo deposit lists EF lower bounds and P vs NP as OPEN\",\"premise NOT discharged; unrefereed claim recorded as unverified; no ground-certified EF lower bound\",\"a peer-reviewed independently reproduced superpolynomial EF lower bound, or a verified discharge of the S^1_2 antichecker conditions\"],
    ["PREMISE ZOOM 3 - E hard for subexp circuits (arXiv 2510.15268; 2611.07972 low-degree PIT; ITCS 2026 2511.14061/14038; ECCC TR26-118; TR26-091; Zenodo 24163297)\",\"fresh 2025-2026 sources: as of Oct 2025 best explicit bound for E^NP is linear; 2026 low-degree-PIT route is a WIN-WIN disjunction (NE lower bound OR VP^0_Z != VNP^0_Z), not E not in SIZE[2^{o(n)}]; the premise is used as a STANDARD HYPOTHESIS; algebrization barriers block the technique; near-maximum bounds need prMA oracles/advice; Zenodo deposit says P vs NP remains open\",\"premise NOT discharged; only larger classes (S_2E, E^{prMA}/_1, E^NP restricted gates) have unconditional bounds; E-hardness still assumed\",\"an unconditional proof that E requires subexponential-size circuits\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. psychometrics, SDT criterion statistical not verifier) = NO unconditional receipt;'
new = 'all imported closures + PREMISE ZOOM (EF-not-p-bounded and E-hard-subexp still OPEN on fresh 2026 sources) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 30, METHOD/13 ZOOM - premise 1 (EF not p-bounded) and premise 3 (E hard for subexp circuits) (2026-11-29)

ZOOM, not a new domain: fresh 2025-2026 arXiv/ECCC/Zenodo sources re-examine two
open premises. EF: first unconditional hard instances for depth-d AC0[2]-Frege
(TR26-316), quasipolynomial AC0-Frege proofs, EF-PAP NP-complete (automation
hardness, not a size lower bound); one unrefereed v30 arXiv preprint claims no
Frege system is p-bounded but carries a withdrawn version and no verification, and
a 2026-11-28 Zenodo deposit lists EF lower bounds and P vs NP as OPEN. E-hard:
best explicit bound for E^NP is still linear (Oct 2025); a 2026 low-degree-PIT
route is a win-win disjunction (NE lower bound OR VP^0_Z != VNP^0_Z), not E not in
SIZE[2^{o(n)}]; the premise is used as a standard hypothesis, algebrization barriers
block the technique, and near-maximum bounds need prMA oracles or advice.

premise_discharged = false for both. Reversers: a peer-reviewed reproduced EF lower
bound; an unconditional E-subexp lower bound. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
