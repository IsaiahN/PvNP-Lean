from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a geology/seismology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a geology/seismology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Sports science / biomechanics originals (A.V. Hill muscle energetics force-velocity; VO2max plateau Hill 1923; Hill equation muscle performance; gait kinematics statistical study 1974; AI in sports biomechanics scoping review; gait biomechanics data science)\",\"muscle energetics and locomotion kinematics are empirical/phenomenological; the only 'Boolean' language is database search syntax (AND/OR) in a scoping review, not Boolean circuit complexity; the VO2 'plateau' is physiology, not an ell-gap; ML/CNN are empirical accuracy reports\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; search syntax is not SAT\",\"a sports/biomechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + geology/seismology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + geology/sports-biomechanics (Boolean=search syntax) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 40, part 4: sports science / biomechanics (2026-11-29)

Opened A.V. Hill's muscle energetics, the VO2max plateau history (Hill 1923), Hill's
equation of muscle performance, a 1974 gait kinematics study, an AI-in-sports-
biomechanics scoping review and gait-biomechanics data science. Muscle energetics and
locomotion kinematics are empirical/phenomenological; the only "Boolean" language is
database search syntax (AND/OR) in a scoping review, not Boolean circuit complexity;
the VO2 "plateau" is physiology, not an ell-gap; ML/CNNs are empirical accuracy
reports. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a sports/biomechanics
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
