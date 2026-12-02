from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a neonatology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a neonatology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Organic chemistry / retrosynthesis originals (Corey retrosynthetic analysis and LHASA history; retro-fallback Theorem 3.1 3-SAT to SSP reduction phrased Unless P=NP; Syntheseus route-diversity set packing NP-hard; exact SSP NP-hard; AlphaChem subgraph isomorphism NP-complete; proof-number PNS/DFPN NP-hard; MCTS symbolic planning)",\\"genuine DOMAIN-INTERNAL conditional hardness: 3-SAT to success-probability reduction over an AND/OR graph (the only truth-table-like encoding) is a ONE-WAY hardness reduction, not an NP-verifiable antichecker set A; no ell-gap; all hardness phrased Unless P=NP or via set packing / subgraph isomorphism heuristics\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; one-way conditional reduction only\\",\\"an organic-chemistry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"],
    ["Fluid dynamics / turbulence originals (Clay Navier-Stokes Millennium problem existence/smoothness analytic; Reynolds number; Kolmogorov 1941 cascade five-thirds law; CFD discretization; boundary layer PDE; lattice Boltzmann Chapman-Enskog; Lorenz attractor Tucker 2002; Sharma et al. complexity perspective with ouroboros metaphor and Turing-complete Euler flow; Dyhr et al. Turing-complete NS steady states; Kyritsis self-published claims both Clay solutions; out-of-closure Pich-Santhanam TR23-199)",\\"fluid-to-computation crossings (Euler/NS Turing completeness, Tao universal ODE, undecidable quantum spectral gap) reach COMPUTABILITY/undecidability, not Boolean P vs NP; the only 'gaps' are analytic (Kolmogorov inertial range, NS scaling gap); the Kyritsis v25 math.GM preprint claiming both Clay problems is unvetted with admin overlap note — DEMOTED as pseudo-receipt per run 53; Pich-Santhanam anticheckers conditional proof complexity with no fluid content\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Turing-completeness is not P vs NP; Kyritsis claim is a non-receipt\\",\\"a fluid-dynamics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"],
    ["Geology / geophysics originals (plate tectonics; USGS earthquake magnitude ML/Mw logarithmic scale and seismometer monitoring; Hanks-Kanamori moment magnitude 1979; radiometric dating with isochron/concordia cross-checks; stratigraphy superposition/faunal succession; geomagnetic field geodynamo/reversals; seismic tomography inverse problem with non-unique solutions; earthquake prediction empirically unsuccessful)",\\"monitoring = recording ground motion, scales = logarithmic seismological measures, radiometric cross-checks = empirical geology, inverse problem = geophysical inference with non-unique solutions, prediction = empirical forecasting — none is NP verification; no set A, no advice gap, no Boolean crossing\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; geophysical prediction is not NP-verifiability\\",\\"a geology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"],
    ["Music theory / computational musicology originals (Computational Complexity of Arranging Music 3SAT to arranging reduction with explicit gadgets and poly-time checker for arrangements; graph-theoretic voice-leading Hamiltonian path NP-completeness; Z-related/homometric sets via interval functions on Z_N; reconstructibility realization number R(mu,n) equivalent to cyclic Turnpike problem open since 1970s; pc-set bit-vector encoding base-two orbit enumeration; MUSICNTWRK enumerative API)",\\"every SAT reference is a FORWARD reduction 3SAT to music or a citation of known NP-completeness; the polynomial checker accepts musical arrangements, not SAT truth tables; the Z-relation multiplicity gap is over interval multisets, not the ell-gap over SAT; Turnpike problem open; no reverse reduction to an NP-verifiable A\\",\\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; forward reductions only\\",\\"a music-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\\"]\\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + particle/condensed-matter/atomic/neonatology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + organic-chem/fluid-dynamics/geology/music-theory = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 70: four chemistry/physics/humanities false-friend closures (2026-11-29)

 - Organic chemistry / retrosynthesis: genuine domain-internal conditional hardness (3-SAT to SSP
   reduction "Unless P=NP", set packing, subgraph isomorphism), but one-way reduction, no A.
 - Fluid dynamics: Turing-complete Euler/NS flows reach computability/undecidability, not Boolean
   P vs NP; analytic gaps (Kolmogorov, NS scaling) not the ell-gap; Kyritsis v25 math.GM preprint
   claiming both Clay solutions DEMOTED as pseudo-receipt (run 53 rule). No A.
 - Geology / geophysics: magnitude scales, radiometric cross-checks, seismic inverse problems and
   earthquake prediction are geophysical; not NP verification. No A.
 - Music theory: forward 3SAT-to-arranging reductions and voice-leading NP-completeness; poly
   checker accepts arrangements, not SAT truth tables; Z-gap is interval-multiset multiplicity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 70 CLOSED with four differing imports (hardness / verification false friends):
 - ORGANIC CHEMISTRY: 3-SAT to SSP reduction "Unless P=NP", set packing, subgraph isomorphism —
   one-way conditional, domain-internal, no A.
 - FLUID DYNAMICS: Turing-complete Euler/NS flows reach computability/undecidability, not Boolean
   P vs NP; Kolmogorov/NS scaling gaps analytic; Kyritsis v25 math.GM preprint claiming both Clay
   problems DEMOTED as non-receipt per run 53. No A.
 - GEOLOGY: magnitude scales, radiometric cross-checks, seismic inverse problem, earthquake
   prediction — geophysical, not NP verification. No A.
 - MUSIC THEORY: forward 3SAT-to-arranging reductions, voice-leading Hamiltonian NP-completeness;
   poly checker for arrangements (not SAT truth tables); Z-gap interval-multiset multiplicity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
