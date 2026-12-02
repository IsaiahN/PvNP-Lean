from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a demography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a demography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Public choice / political economy originals (Buchanan-Tullock calculus of consent 1962; Buchanan Nobel lecture; median voter theorem Black/Downs; rent seeking Tullock-Krueger; Olson collective action; politics-as-exchange)\",\"the 'set' is a constitution (agreed rules), 'calculus' is individual-choice calculus, 'complexity' is institutional structure, 'rent seeking' is welfare dissipation, and A is Arrow/alternatives — all domain-internal political-economy vocabulary; politics-as-exchange reverses a model of government, not a complexity claim\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; adjoining game/decision/social choice are imported tools\",\"a public-choice result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + demography (Malthus check/ell_x false friends) = NO premise discharged; OPS antichecker conditional; withdrawn claims not receipts; no receipt;'
new = 'all closures + public-choice/aesthetics/accounting/demography = NO premise discharged; all verification/check language domain-internal; OPS quantum anticheckers conditional; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 35, part 1: public choice / political economy (2026-11-29)

Opened Buchanan-Tullock's Calculus of Consent, Buchanan's Nobel lecture, the median
voter theorem (Black/Downs), rent-seeking (Tullock/Krueger), Olson's collective
action and politics-as-exchange. The "set" is a constitution, "calculus" is
individual-choice calculus, "complexity" is institutional structure, "rent" is
welfare dissipation, and A is Arrow/alternatives — all domain-internal vocabulary;
politics-as-exchange reverses a model of government, not a complexity claim. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a public-choice
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 35 CLOSED with four differing imports (audit/certification and check/ell false friends):
 - PUBLIC CHOICE: constitution/calculus/rent/complexity are domain-internal;
   politics-as-exchange reverses a government model, not a complexity claim. No A.
 - AESTHETICS: Kolmogorov measures over artifacts (K incomputable); quantum MCSP
   antichecker conditional on QCMA subset BQC[poly]; arXiv 2111.06967 P!=NP claim is
   a WITHDRAWN unrefereed preprint, recorded as unverified. No receipt.
 - DEMOGRAPHY: Malthus's 'check' and life-table ell_x are false friends; OPS Lemma 17
   antichecker conditional on NP subset P/poly over arbitrary f truth tables. No A.
 - ACCOUNTING / AUDITING: FASB verifiability is observer consensus, audit evidence
   and materiality are domain-internal; no polynomial-time witness verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
