from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an IR/diplomacy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an IR/diplomacy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Endocrinology originals (HPA axis negative feedback cortisol/glucocorticoid receptor; HPT axis hysteresis Preisach operator/lagged TSH; pancreatic islet insulin/glucose/somatostatin homeostasis; thyroid/steroid genomic vs nongenomic receptor signaling; estrogen response elements; nine ODE islet connectivity topologies T0-T8)\",\"all 'feedback'/'regulation'/'loop'/'set point'/'hysteresis' are ENDOCRINE PHYSIOLOGY: HPA/HPT negative feedback, glucose homeostasis, receptor signaling; the modeling (negative-exponential set points, Preisach operator, nine ODE topologies) is continuous systems biology, not Boolean truth tables; 'response elements' are DNA sequences, not satisfying assignments\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physiological feedback is not verifier loop\",\"an endocrinology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + biochemistry/IR = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + endocrinology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 59, part 2: endocrinology (2026-11-29)

Opened the HPA axis, HPT axis hysteresis, pancreatic islet hormone release, thyroid/steroid
receptor signaling, estrogen response elements and ODE islet connectivity topologies. All
"feedback"/"regulation"/"loop"/"set point"/"hysteresis" are endocrine physiology; the
modeling (negative-exponential set points, Preisach operator, nine ODE topologies) is
continuous systems biology, not Boolean truth tables; "response elements" are DNA sequences,
not satisfying assignments. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: physiological feedback is not
a verifier loop. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
