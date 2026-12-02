from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an aerospace result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an aerospace result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Refrigeration / HVAC originals (Carnot cycle 1824/reversed Carnot; vapor-compression refrigeration VCRS; heat pump COP; psychrometrics Carrier 1904/Mollier 1923; thermal comfort PMV/PPD ASHRAE 55; HVAC DDC/BAS feedback control; Carnot theorem impossibility proof)\",\"reversible thermodynamic-cycle efficiency ceilings, COP/phase-change engineering, psychrometric charts and feedback control; Carnot's theorem is an in-domain physical impossibility proof by contradiction, not a computational separation; no SAT truth-table construction\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physical/engineering only\",\"a refrigeration/HVAC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + aerospace = NO premise discharged; MINLP hardness domain-internal; no SAT-A; no receipt;'
new = 'all closures + aerospace/HVAC = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 42, part 3: refrigeration / HVAC (2026-11-29)

Opened the Carnot cycle (1824) and reversed Carnot limit, vapor-compression
refrigeration, heat pumps (COP), psychrometrics (Carrier 1904, Mollier 1923), thermal
comfort (PMV/PPD, ASHRAE 55), HVAC DDC/BAS control and Carnot's theorem. These are
reversible thermodynamic efficiency ceilings, COP/phase-change engineering,
psychrometric charts and feedback control; Carnot's theorem is an in-domain physical
impossibility proof by contradiction, not a computational separation. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a refrigeration/HVAC
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
