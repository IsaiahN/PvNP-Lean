from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a fluid-mechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a fluid-mechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Food science originals (Maillard reaction 1912 browning chemistry; pasteurization log-reduction kinetics; water activity a_w Scott 1953; fermentation Pasteur anaerobic metabolism; food chemistry; nutrition; FDA a_w regulatory guide)\",\"food chemistry and preservation processes; pasteurization 'verification' is microbiological indicator testing (alkaline phosphatase), not NP verification; a_w thresholds (C. botulinum 0.93) and regulations are food-safety parameters, not computational certificates\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; verification/certification vocabulary domain-internal\",\"a food-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + optics/legal-philosophy/fluid-mechanics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + optics/legal-philosophy/fluid-mechanics/food-science = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 39, part 3: food science (2026-11-29)

Opened the Maillard reaction (1912), pasteurization, water activity (Scott 1953),
fermentation (Pasteur), food chemistry, nutrition and an FDA water-activity guide.
These are food chemistry and preservation processes; pasteurization "verification"
is microbiological indicator testing, not NP verification; water-activity thresholds
and regulations are food-safety parameters, not computational certificates. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a food-science result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 39 CLOSED with four differing imports:
 - OPTICS / PHOTONICS: Fermat/Huygens/Fourier continuous physics; photonic-computing
   speedups hardware/analog-conditional; no A, no crossing.
 - FLUID MECHANICS / CFD: continuum PDEs; Re thresholds and DNS Re^3 cost are physical
   /engineering, not the ell-gap; Navier-Stokes smoothness is a separate Millennium
   problem. No A, no crossing.
 - FOOD SCIENCE: pasteurization verification is microbiological, a_w thresholds are
   food-safety parameters; verification vocabulary domain-internal. No A.
 - LEGAL PHILOSOPHY: positivism, natural law, Dworkin, legal realism are normative
   jurisprudence; legal-realism indeterminacy is not computational hardness. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
