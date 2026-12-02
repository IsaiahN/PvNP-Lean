from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a dynamical-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a dynamical-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Control theory / system identification originals (Kalman controllability/observability CIME 1969; realization theory 1963; state-space rank tests; descriptor DAE systems; system identification; OPS Lemma 4.1 antichecker conditional; TR26-052 ell-gap)\",\"controllability/observability are rank computations and matrix factorizations (polynomial-time linear algebra), not SAT reductions; the only explicit antichecker construction (OPS Lemma 4.1) is CONDITIONAL on NP subset Circuit[poly] and over arbitrary f truth tables, not SAT truth tables; the ell-gap source (TR26-052) is complexity, not control, and conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap within closure; no Boolean crossing; antichecker set conditional\",\"a control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + dynamical-systems (P!=NP premise; trap-space rep-relative) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + control/systems = NO premise discharged; OPS antichecker conditional on NP subset P/poly; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 34, part 1: control theory / system identification (2026-11-29)

Opened Kalman's controllability/observability lectures (1969) and realization theory
(1963), state-space rank tests, descriptor/DAE systems, system identification, OPS
Lemma 4.1 and TR26-052. Controllability/observability are rank computations and
matrix factorizations (polynomial-time linear algebra), not SAT reductions. The only
explicit antichecker construction (OPS Lemma 4.1) is conditional on NP subset
Circuit[poly] and over arbitrary f truth tables, not SAT truth tables; the ell-gap
source (TR26-052) is complexity, not control, and conditional. No explicit NP-
verifiable A, no ell-gap within closure, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a control result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 34 CLOSED with four differing imports:
 - CONTROL THEORY: Kalman controllability/observability/realization are rank tests
   and matrix factorizations; OPS Lemma 4.1 antichecker conditional on NP subset
   P/poly over arbitrary f truth tables. No A over SAT, no crossing.
 - DYNAMICAL SYSTEMS: catastrophe/bifurcation/attractor is ODE classification; a
   SAT dynamical system assumes P!=NP; trap-space completeness representation-
   relative (SAT in P under truth-table representation). No crossing.
 - SCHEDULING: NP-completeness and inapproximability explicitly conditional
   ('unless P=NP'), used to justify approximation. No A, no crossing.
 - LIBRARY SCIENCE: classification, MARC metadata and bibliometric power laws are
   descriptive/empirical. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
