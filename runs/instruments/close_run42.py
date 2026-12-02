from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a power-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a power-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Writing systems / typography / semiotics closure (agent returned FRONTIER sources: ECCC TR17-144, TR23-199, infeasible antichecker formalization arXiv 2405.02232, magnification ToC 17(11)/CCC 2019; plus Nuhn-Ney decipherment NP-hardness and P-vs-NP status)\",\"the A over SAT truth tables is formalized as an S^1_2 assumption (forall Pi^b_1), not exhibited unconditionally; the ell-gap is described, not realized; arXiv 2405.02232 records the BARRIER that the conditional antichecker route cannot be made unconditional without already proving breakthrough circuit lower bounds; Nuhn-Ney decipherment NP-hardness runs INTO a chosen language model (bigram LM equivalent to QAP), conditional/domain-internal\",\"no explicit NP-verifiable A; ell-gap not realized; no Boolean crossing; barrier documented\",\"a writing-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + aerospace/HVAC/power-systems = NO premise discharged; AC-OPF NP-hard problem-level; no SAT-A; no receipt;'
new = 'all closures + writing-systems(frontier sources) = NO premise discharged; antichecker route BARRIER documented; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 42, part 4: writing systems / typography / semiotics (2026-11-29)

The research agent returned frontier complexity sources rather than decipherment
originals; recorded honestly. The SAT antichecker A is formalized as an S^1_2
assumption (forall Pi^b_1), not exhibited unconditionally; the ell-gap is described,
not realized; arXiv 2405.02232 records the significant BARRIER that the conditional
antichecker/self-provability route cannot be made unconditional without already
proving breakthrough circuit lower bounds (best conditional conclusion #P not subset
FP/poly). Nuhn-Ney decipherment NP-hardness runs into a chosen language model (bigram
LM equivalent to QAP), conditional/domain-internal. No explicit NP-verifiable A, no
ell-gap realization, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; the barrier
states the conditional route needs the very lower bound it seeks. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 42 CLOSED with four differing imports:
 - POWER SYSTEMS: AC-OPF has a clean NP-hardness receipt but problem-level (reduction
   classification), not an antichecker; phasor/machines domain-internal. No A.
 - AEROSPACE: deterministic continuum mechanics; only hardness is domain-internal
   MINLP NP-hardness from thruster discretization. No A.
 - REFRIGERATION / HVAC: Carnot limits, COP, psychrometrics, feedback control; Carnot's
   theorem an in-domain physical impossibility proof. No A.
 - WRITING SYSTEMS: agent returned FRONTIER sources, recorded honestly; A formalized as
   S^1_2 assumption not exhibited; IMPORTANT BARRIER (arXiv 2405.02232): the conditional
   antichecker route cannot be made unconditional without already proving breakthrough
   circuit lower bounds; decipherment NP-hardness conditional on language model. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
