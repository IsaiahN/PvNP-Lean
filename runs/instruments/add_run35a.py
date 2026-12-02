from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Aesthetics / computational art theory originals (Birkhoff aesthetic measure M=O/C; fractal art Mandelbrot; AIT computational creativity typicality/novelty/logical depth; computational aesthetics survey; Enigma of Complexity; quantum MCSP anticheckers Chia-Chou-Zhang conditional on QCMA subset BQC[poly])\",\"aesthetic measures are Kolmogorov/information-theoretic over artifacts with K(x) incomputable; the only antichecker/ell-gap construction is quantum MCSP hardness magnification CONDITIONAL on QCMA subset BQC[poly], over tt(f), not SAT truth tables; arXiv 2111.06967 P!=NP assertion is a WITHDRAWN unrefereed preprint, recorded as unverified\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P!=NP preprint claim not a receipt\",\"an aesthetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Accounting / auditing theory originals (Pacioli double-entry 1494; PCAOB AS 1105 audit evidence; FASB Concepts 8 verifiability as observer consensus; ISA 320 materiality/aggregation risk; COSO internal control reasonable assurance; continuous auditing threshold tests)\",\"SHAPE CHECK: FASB verifiability is consensus of knowledgeable observers about faithful representation, PCAOB audit evidence is information supporting an opinion, materiality/assurance/threshold tests are domain-internal to financial reporting — none is a polynomial-time witness verifier or antichecker over SAT truth tables\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; verification/certification vocabulary is domain-internal\",\"an accounting/auditing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + control/systems = NO premise discharged; OPS antichecker conditional on NP subset P/poly; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + aesthetics/accounting (verification vocabulary domain-internal) = NO premise discharged; quantum-MCSP/withdrawn-P!=NP claims not receipts; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 35, part 2: aesthetics / computational art theory (2026-11-29)

Opened Birkhoff's aesthetic measure (M=O/C), fractal art, AIT-based computational
creativity (typicality, novelty, logical depth), computational aesthetics, and the
quantum MCSP antichecker construction (Chia-Chou-Zhang). Aesthetic measures are
Kolmogorov/information-theoretic over artifacts with K(x) incomputable; the only
antichecker/ell-gap construction is quantum MCSP hardness magnification conditional
on QCMA subset BQC[poly], over tt(f), not SAT truth tables. arXiv:2111.06967's P!=NP
assertion is a withdrawn unrefereed preprint, recorded as unverified. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an aesthetics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.

## Automation run 35, part 4: accounting / auditing theory (2026-11-29)

Opened Pacioli's double-entry bookkeeping (1494), PCAOB AS 1105 audit evidence,
FASB Concepts 8 verifiability, ISA 320 materiality/aggregation risk, COSO internal
control and continuous auditing. SHAPE CHECK: FASB verifiability is consensus of
knowledgeable observers about faithful representation; PCAOB audit evidence is
information supporting an opinion; materiality, assurance and threshold tests are
domain-internal to financial reporting — none is a polynomial-time witness verifier
or antichecker over SAT truth tables. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an accounting result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
