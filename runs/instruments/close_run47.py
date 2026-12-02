from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a polymer-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a polymer-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Nuclear engineering / reactor physics originals (Hahn-Strassmann fission 1938/39; Fermi CP-1 divergent chain reaction 1942 k~1.0006; four-factor formula k_eff=1 criticality; Boltzmann neutron transport; nuclear fuel cycle; plus frontier TR26-052/TR23-199 returned by agent)\",\"fission, criticality and neutron transport are physical; in-core fuel management is noted as combinatorial optimization but no NP-completeness receipt; the frontier ell-gap (TR26-052) is Pessiland-scoped/conditional and the SAT antichecker A (TR23-199) is a hypothesized S^1_2-provable output, not explicit\",\"no explicit NP-verifiable A over SAT truth tables; ell-gap Pessiland-scoped; no Boolean crossing; frontier sources recorded honestly\",\"a nuclear-engineering result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Game studies / game design originals (MDA mechanics-dynamics-aesthetics; Huizinga Homo Ludens play-as-order; Caillois Man Play and Games rules; ludology/narratology; procedural content generation search-based/ASP/grammars; Ludii universal game description language; TTRPGs as content generators)\",\"games-as-formal-systems and PCG generators/solvers are design/AI framing; Ludii universality is for finite extensive-form games, conditional on finiteness, not a Boolean SAT result; the TTRPG rule-system analogy is not a verifier\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; formal game systems are not SAT\",\"a game-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + metallurgy/polymer(SAW #P-complete internal) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + metallurgy/polymer/nuclear/game-studies = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 47, part 1: nuclear engineering / reactor physics (2026-11-29)

Opened Hahn-Strassmann fission (1938/39), Fermi's CP-1 divergent chain reaction (1942,
k~1.0006), the four-factor formula and k_eff=1 criticality, Boltzmann neutron transport,
the nuclear fuel cycle, plus frontier sources (TR26-052, TR23-199) returned by the agent.
Fission, criticality and transport are physical; in-core fuel management is noted as
combinatorial optimization but no NP-completeness receipt; the ell-gap (TR26-052) is
Pessiland-scoped/conditional and the SAT antichecker A (TR23-199) is a hypothesized
S^1_2-provable output, not explicit. No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none in closure. Circle
unchanged.

## Automation run 47, part 4: game studies / game design (2026-11-29)

Opened the MDA framework, Huizinga's Homo Ludens, Caillois's play theory,
ludology/narratology, procedural content generation, the Ludii universal game description
language and tabletop roleplaying games as content generators. Games-as-formal-systems
and PCG generators/solvers are design/AI framing; Ludii universality is for finite
extensive-form games, conditional on finiteness, not a Boolean SAT result; the TTRPG
rule-system analogy is not a verifier. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: formal game systems are
not SAT. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 47 CLOSED with four differing imports:
 - PHYSICAL METALLURGY: agent returned mixed frontier sources; phase-rule polytope
   geometry/CALPHAD numerical, anticheckers conditional, homological P!=NP preprint
   UNVERIFIED (already recorded). No A.
 - POLYMER SCIENCE: Staudinger/Flory/SAW statistics; SAW counting #P/#EXP-complete
   internal to lattice models; A in Zbarsky is a transfer-matrix boundary set. No A.
 - NUCLEAR ENGINEERING: fission/criticality/transport physical; frontier TR26-052
   Pessiland-scoped and TR23-199 antichecker hypothesized. No A, no crossing.
 - GAME STUDIES: MDA/play theory/PCG/Ludii formal game systems; Ludii universality
   conditional on finiteness, not Boolean SAT. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
