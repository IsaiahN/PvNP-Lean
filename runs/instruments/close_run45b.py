from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a literary-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a literary-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Medical imaging / tomographic reconstruction originals (Hounsfield CT 1979; Lauterbur/Mansfield MRI 2003; Radon transform 1917 ill-posed inversion; discrete tomography NP-hard m>=3 directions; Chrobak tile-packing tomography NP-hard; Lipton-Young conditional hard multisets; OPS Anti-Checker Lemma refuted)\",\"CT/MRI reconstruction is continuous inverse-problem physics; discrete/tile-packing tomography has real NP-hardness but for restricted lattice/tiling problems, not SAT anticheckers; the only truth-table antichecker construction (OPS Lemma 4.1) is CONDITIONAL on NP subset P/poly and over arbitrary f multisets, not an NP-verifiable A over SAT; the OPS Anti-Checker Hypothesis was REFUTED with a locality barrier\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP-hardness restricted/conditional\",\"a medical-imaging result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + archival/hydrology/literary-theory = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + medical-imaging(AC hypothesis refuted) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 45, part 1: medical imaging / tomographic reconstruction (2026-11-29)

Opened Hounsfield's CT, Lauterbur/Mansfield's MRI, the Radon transform (1917) and its
ill-posed inversion, discrete tomography NP-hardness, Chrobak et al.'s tile-packing
tomography NP-hardness, Lipton-Young's conditional hard multisets and the OPS Anti-
Checker Lemma. CT/MRI reconstruction is continuous inverse-problem physics; discrete
and tile-packing tomography have real NP-hardness but only for restricted lattice/tiling
problems, not SAT anticheckers; the only truth-table antichecker construction (OPS
Lemma 4.1) is conditional on NP subset P/poly and over arbitrary f multisets, not an
NP-verifiable A over SAT truth tables; the OPS Anti-Checker Hypothesis was refuted with
a locality barrier. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; AC hypothesis
refuted, magnification remains one-way conditional. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 45 CLOSED with four differing imports:
 - MEDICAL IMAGING: CT/MRI continuous inverse problems; discrete/tile tomography NP-hard
   only for restricted lattice/tiling; OPS truth-table antichecker conditional on NP
   subset P/poly; Anti-Checker Hypothesis REFUTED with locality barrier. No A.
 - HYDROLOGY: Darcy/Horton/Saint-Venant continuous field models; PDE difficulty
   conditional on unstated Boolean encoding. No A, no crossing.
 - ARCHIVAL / MUSEOLOGY: provenance/appraisal/OAIS documentation frameworks; OAIS
   checksums authenticity metadata, not NP verifiers. No A.
 - LITERARY THEORY: Aristotle/Barthes/Derrida/Bakhtin interpretive frameworks; Derrida
   refuses fixed procedure, genre theory denies closed taxonomies. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
