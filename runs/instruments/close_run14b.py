from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a molecular construction yielding an explicit NP-verifiable A or realized sampling gap"]\n  ]));'
row = 'a molecular construction yielding an explicit NP-verifiable A or realized sampling gap"],\n' + \
 '    ["Analog / continuous computation (Vergis-Steiglitz-Dickinson 1986; BSS machines; GPAC; computable analysis; real RAM; hardness magnification Lemma 27)","IMPORTANT: Lemma 27 of arXiv:1911.08297 constructs an explicit NP-verifiable antichecker set A = {(y_i, f(y_i))} CONDITIONAL on NP subset of NC1; existence by counting. Vergis-Steiglitz-Dickinson assume P != NP; BSS NP-completeness is an analogue with no transfer theorem","conditional A only; NP subset of NC1 unproved; no crossing; earlier label Vergis-Chen unattested","an unconditional discharge of NP subset of NC1, or an EF-proved set A with the four premises discharged"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
i = v.find('IMPORTS:')
print('svg line:', v[i:i+400])
