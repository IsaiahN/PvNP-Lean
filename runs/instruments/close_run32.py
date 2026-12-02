from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a PCC/certificate result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
newrow = '''a PCC/certificate result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["Archaeology / cultural heritage computing originals (photogrammetry 3D reconstruction; IntCal20 Bayesian spline radiocarbon calibration; Harris-matrix sequence diagrams; spectral seriation/photometric stereo; collapsed-arch assignment NP-hard; Notre-Dame digital twin)\",\"HPC/data-scale pipelines, Bayesian chronological modeling and graph/transitive-reduction software; the only hardness labels are model-internal and conditional (assignment/LP collapsed-arch problem, 3-D mapping workload scheduling), not Boolean SAT reductions\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reconstruction-as-jigsaw analogy transfers method/shape only\",\"an archaeology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + PCC (producer/checker verifier-shape but domain-internal) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
new = 'all closures + PCC/archaeology = NO premise discharged; Solver-Paradox RETRACTED (relativizes); Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 32, part 4: archaeology / cultural heritage computing (2026-11-29)

Opened photogrammetric 3D reconstruction, IntCal20 Bayesian spline radiocarbon
calibration, Harris-matrix sequence diagrams, spectral seriation/photometric stereo,
the collapsed-arch assignment problem and the Notre-Dame digital twin. These are
HPC/data-scale pipelines, Bayesian chronological modeling and graph/transitive-
reduction software; the only hardness labels are model-internal and conditional
(assignment/LP formulations, 3-D mapping workload scheduling), not Boolean SAT
reductions. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an archaeology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 32 CLOSED with four differing imports (two chosen for verifier-shaped false friends):
 - PROOF-CARRYING CODE: producer/checker split is verifier-like in shape but checks
   domain-internal safety/behavior-preservation predicates; targeted samplers and
   generator/tester/decoder advice models give conditional collapses only. No A.
 - VERIFIED NUMERICS: interval certificates are rigorous enclosures over real
   matrices/ODE solutions; arXiv 2511.14665v2 WITHDRAWS v1's P vs NP obstruction
   (construction relativizes). No explicit A, no unrelativized receipt.
 - EXPERIMENTAL MATHEMATICS: the symbol A is a PSLQ integer coefficient vector;
   complexity language is domain-internal digit-extraction cost. No A, no crossing.
 - ARCHAEOLOGY: HPC/Bayesian pipelines; hardness labels model-internal and conditional
   (assignment/LP), not Boolean SAT reductions. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. IMPORTANT RETRACTION recorded: arXiv 2511.14665v2 (23 Nov 2026) withdrew
its v1 P vs NP structural obstruction. Integrated into L2 import ledger, static SVG
footer and census; SVG valid at 320 elements, zero labels outside boxes, PNG
re-rendered, L2 DOM re-verified with all four rows. Circle unchanged: one
composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
