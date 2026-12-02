from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a fisheries result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a fisheries result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Acoustics / audio engineering originals (Euler wave equation for sound 1759; Sabine reverberation T=0.161 V/A 1900 and Eyring 1930; Bell System decibel 1929; Rice-Kellogg loudspeaker; Sokolov ultrasonic testing 1928; out-of-closure controls Pich-Santhanam/TR26-052)\",\"physical acoustics: wave equations, empirical reverberation formulas, electroacoustic units and NDT ultrasonics; the only antichecker/ell-gap material is OUT-OF-CLOSURE complexity control and CONDITIONAL (Lipton-Young nonuniform A, Pessiland gap); source-rot noted: the Rice-Kellogg history URL now serves an online-casino affiliate page\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; out-of-closure controls conditional\",\"an acoustics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + fisheries = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + acoustics(source-rot URL) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 52, part 1: acoustics / audio engineering (2026-11-29)

Opened Euler's wave equation for sound (1759), Sabine reverberation (1900) and Eyring
(1930), the Bell System decibel (1929), the Rice-Kellogg loudspeaker and Sokolov's
ultrasonic testing (1928), plus out-of-closure complexity controls. Physical acoustics
involves wave equations, empirical reverberation formulas, electroacoustic units and NDT
ultrasonics; the only antichecker/ell-gap material is out-of-closure and conditional
(Lipton-Young nonuniform A, Pessiland gap). Source-rot is noted: the cited Rice-Kellogg
acoustics-history URL now serves an online-casino affiliate page. No explicit NP-verifiable
A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: out-of-closure controls
conditional; source URL itself repurposed. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
