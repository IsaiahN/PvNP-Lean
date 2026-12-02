from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a medical-imaging result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a medical-imaging result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Semiconductor physics originals (Bloch theorem 1929 band theory; Shockley/Bardeen/Brattain transistor 1947/1956 Nobel; p-n junction Shockley 1950 diode equation; Atalla-Kahng MOSFET 1959; Moore's law 1965; device fabrication)\",\"band theory, depletion-region diode physics and device switching are physical; Moore's law is an empirical scaling observation; transistor/MOSFET density could conditionally affect physical SAT-solver speed, but hardware acceleration is NOT a complexity separation or collapse\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardware scaling conditional\",\"a semiconductor result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + medical-imaging(AC hypothesis refuted) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + semiconductor = NO premise discharged; hardware scaling not class separation; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 46, part 2: semiconductor physics (2026-11-29)

Opened Bloch's theorem (1929), the Shockley/Bardeen/Brattain transistor (1947, 1956
Nobel), Shockley's p-n junction theory (1950), the Atalla-Kahng MOSFET (1959), Moore's
law (1965) and device fabrication. Band theory, depletion-region diode physics and
device switching are physical; Moore's law is an empirical scaling observation;
transistor density could conditionally affect physical SAT-solver speed, but hardware
acceleration is not a complexity separation or collapse. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: hardware scaling is not
a class separation. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
