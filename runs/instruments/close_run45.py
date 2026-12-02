from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an archival/museology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an archival/museology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Hydrology / water resources originals (Darcy law 1856 sand-filter flow; Horton infiltration capacity decay; unit hydrograph Sherman 1932; watershed hydrologic models; Saint-Venant shallow-water equations 1871; Gumbel flood-frequency distribution 1941)\",\"continuous real-valued field models (hydraulic head/flux, infiltration capacity, runoff hydrographs, channel depth/velocity) via ODEs/PDEs, empirical fits and extreme-value statistics; 'computational' means numerical discretization, not complexity; PDE solution difficulty conditional on an unstated Boolean encoding\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; continuous field variables\",\"a hydrology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Literary theory / rhetoric originals (Aristotle Poetics mimesis and Rhetoric persuasion/enthymeme; Barthes death of author; Derrida deconstruction no fixed method; Bakhtin dialogism unfinalizable; Frye archetypes; Miller genre as social action)\",\"genre/tropology/reading frameworks; Barthes refuses single decipherment, Derrida explicitly cannot be a fixed decision procedure, Bakhtin rejects closed rules, genre theory denies fixed taxonomies — structurally incompatible with a finite exhaustively enumerated truth-table set\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; meaning interpretive/unfinalizable\",\"a literary-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + archival/museology = NO premise discharged; OAIS checksums authenticity metadata; no SAT-A; no receipt;'
new = 'all closures + archival/hydrology/literary-theory = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 45, part 2: hydrology / water resources (2026-11-29)

Opened Darcy's law (1856), Horton infiltration, the unit hydrograph (Sherman 1932),
watershed hydrologic models, the Saint-Venant shallow-water equations (1871) and the
Gumbel flood-frequency distribution (1941). These are continuous real-valued field
models via ODEs/PDEs, empirical fits and extreme-value statistics; "computational"
means numerical discretization, not complexity; PDE solution difficulty is conditional
on an unstated Boolean encoding. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a hydrology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.

## Automation run 45, part 4: literary theory / rhetoric (2026-11-29)

Opened Aristotle's Poetics/Rhetoric, Barthes's death of the author, Derrida's
deconstruction, Bakhtin's dialogism, Frye's archetypes and Miller's genre as social
action. These are genre/tropology/reading frameworks; Barthes refuses single
decipherment, Derrida explicitly cannot be a fixed decision procedure, Bakhtin rejects
closed rules, and genre theory denies fixed taxonomies — structurally incompatible with
a finite exhaustively enumerated truth-table set. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a literary-theory result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
