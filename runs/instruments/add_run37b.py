from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an algebraic-topology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an algebraic-topology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Numerical linear algebra originals (Gaussian elimination Banachiewicz 1938; Householder reflector 1958; QR decomposition; QR algorithm Francis/Kublanovskaya; SVD Eckart-Young/Golub-Kahan; LAPACK error bounds; communication-optimal QR/LU)\",\"matrix factorizations measured in flops (2/3 n^3), condition numbers and communication/stability; the only P-vs-NP language is a CONDITIONAL aside (tensor rank NP-hard, Hillar-Lim 2009, 'if P != NP no poly-time higher-order analog') outside matrix scope; the SVD 'gap' is a numerical-rank heuristic\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; cost is arithmetic/stability only\",\"a numerical-linear-algebra result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + algebraic-topology (topology-specific conditional hardness) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + numerical-LA (tensor-rank NP-hard conditional aside) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 37, part 4: numerical linear algebra (2026-11-29)

Opened Gaussian elimination (Banachiewicz 1938), Householder reflector (1958), QR
decomposition, the QR algorithm (Francis/Kublanovskaya), SVD (Eckart-Young, Golub-
Kahan), LAPACK error bounds and communication-optimal QR/LU. Matrix factorizations
are measured in flops, condition numbers and communication/stability; the only
P-vs-NP language is a conditional aside about higher-order tensor rank (Hillar-Lim
2009: NP-hard, so conditionally no poly-time analog if P!=NP) outside matrix scope;
the SVD 'gap' is a numerical-rank heuristic. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a numerical-LA result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
