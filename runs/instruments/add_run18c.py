from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a learning-augmented result yielding an explicit NP-verifiable A with EF bridge or an ell^{1-o(1)} advice gap"]\n  ]));'
row = 'a learning-augmented result yielding an explicit NP-verifiable A with EF bridge or an ell^{1-o(1)} advice gap"],\n' + \
 '    ["Differential privacy originals (Dwork-McSherry-Nissim-Smith; fingerprinting codes; DP thresholds; DP sampling; DP-SGD; private learning sample complexity; non-interactive DP from OWFs)\",\"gaps are statistical: Theta(log d) vs Omega-tilde(sqrt d), Omega(ell log*|X|) private vs O(ell) non-private for thresholds, Theta(k/(alpha eps)) DP sampling vs Theta(k/alpha^2+k/(alpha eps)) learning; NP/RP conditionals run the other way\",\"closest shape to ell vs O(ell) but sample complexity over ordered domains, not advice-of-sampling; no explicit NP-verifiable A; no crossing\",\"a DP result yielding an explicit NP-verifiable A or an ell^{1-o(1)} advice-of-sampling gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 18, part 3: differential privacy (2026-11-28)

Opened the DP definition and sensitivity calibration (Dwork-McSherry-Nissim-
Smith), fingerprinting-code lower bounds, private threshold learning, DP
sampling, DP-SGD, private-learning sample complexity and non-interactive DP
from one-way functions. The real gaps are statistical: Theta(log d) vs
Omega-tilde(sqrt d), Omega(ell log*|X|) private vs O(ell) non-private for
thresholds (closest to the ell-vs-O(ell) shape, but sample complexity over
ordered domains, not the advice-of-sampling gap), and Theta(k/(alpha eps)) DP
sampling vs Theta(k/alpha^2+k/(alpha eps)) DP learning. The only NP/RP
conditionals run the other way (private-learning hardness unless RP=NP; DP
hardness under OWFs). No explicit NP-verifiable A, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A or an ell^{1-o(1)} advice-of-sampling gap. None found. Circle
unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
