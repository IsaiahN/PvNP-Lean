from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a veterinary/animal-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a veterinary/animal-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Meteorology / climate dynamics originals (Lorenz 1963 deterministic nonperiodic flow; primitive equations/GCM history; climate sensitivity ECS/TCR; ensemble forecasting ECMWF; predictability review 2019; Sahai dynamical-systems NP-hard algorithms; Fortnow P=NP weather sci-fi; Godel/Rosen climate complexity)\",\"chaos, sensitive dependence, ensemble forecasting and practical GCM cost; the only P/NP mentions are conditional or speculative (Sahai's NP-hard dynamical solvers on discrete optimization; Fortnow's science-fiction example), and Kolmogorov/Lyapunov complexity is not SAT/P-vs-NP; A appears only as a linear error-propagation matrix\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness practical/conditional/speculative\",\"a meteorology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + vet(frontier sources)/meteorology = NO premise discharged; ell-gap conditional CC<-PC; no SAT-A; no receipt;'
new = 'all closures + geology/sports/vet/meteorology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 40, part 2: meteorology / climate dynamics (2026-11-29)

Opened Lorenz's 1963 deterministic nonperiodic flow, primitive equations/GCM history,
climate sensitivity (ECS/TCR), ECMWF ensemble forecasting, a 2019 predictability
review, Sahai's dynamical-systems NP-hard algorithms, Fortnow's P=NP weather post and
Godel/Rosen climate complexity. These are chaos, sensitive dependence, ensemble
forecasting and practical GCM cost; the only P/NP mentions are conditional or
speculative (Sahai's NP-hard solvers on discrete optimization; Fortnow's science
fiction), and Kolmogorov/Lyapunov complexity is not SAT/P-vs-NP; A appears only as a
linear error-propagation matrix. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a meteorology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 40 CLOSED with four differing imports:
 - GEOLOGY / SEISMOLOGY: empirical magnitude laws and physical inverse problems;
   tomography 'verification' is model fit to data. No A, no crossing.
 - SPORTS / BIOMECHANICS: muscle energetics and gait kinematics empirical; the only
   'Boolean' is database search syntax (AND/OR). No A, no crossing.
 - VETERINARY / ANIMAL SCIENCE: agent returned FRONTIER sources, not veterinary
   originals (recorded honestly): A nonconstructive, ell-gap conditional CC<-PC
   (Arteche reversal from assumed Condition 2), strongest unconditional NEXP not
   subset P/poly. No veterinary receipt, no Boolean crossing.
 - METEOROLOGY / CLIMATE: chaos, ensemble forecasting, practical GCM cost; P/NP
   mentions conditional/speculative; A is a linear error matrix. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
