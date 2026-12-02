from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a metallurgy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a metallurgy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Polymer science originals (Staudinger macromolecule hypothesis 1920s; Flory polymerization/molar-mass distribution/excluded volume; Flory-Huggins lattice solution theory; self-avoiding-walk chain statistics Guttmann; Zbarsky subexponential SAW counting; glass transition kinetic; rubber elasticity entropic)\",\"covalent-chain hypothesis, mean-field lattice thermodynamics and random-coil statistics; SAW counting is #P-complete in 2D grids/hypercubes and #EXP-complete when the subgraph is circuit-given, but these are COUNTING hardness internal to lattice models; the symbol A in Zbarsky is a deterministic transfer-matrix boundary vertex set, not an NP-verifiable antichecker over SAT truth tables; no ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; lattice counting hardness conditional/internal\",\"a polymer-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + metallurgy(homological P!=NP preprint UNVERIFIED) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + metallurgy/polymer(SAW #P-complete internal) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 47, part 3: polymer science (2026-11-29)

Opened Staudinger's macromolecule hypothesis, Flory's polymerization mechanisms and
molar-mass distributions, Flory-Huggins lattice solution theory, self-avoiding-walk
chain statistics, Zbarsky's subexponential SAW counting, the glass transition and
entropic rubber elasticity. The covalent-chain hypothesis, mean-field lattice
thermodynamics and random-coil statistics are physical; SAW counting is #P-complete in
2D grids/hypercubes and #EXP-complete when the subgraph is circuit-given, but these are
counting hardness results internal to lattice models; the symbol A in Zbarsky is a
deterministic transfer-matrix boundary vertex set, not an NP-verifiable antichecker over
SAT truth tables. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: lattice counting hardness
is not a SAT antichecker. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
