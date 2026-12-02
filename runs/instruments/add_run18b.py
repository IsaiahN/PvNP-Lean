from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a streaming/sampling result yielding an explicit NP-verifiable A with EF bridge or realizing the ell gap"]\n  ]));'
row = 'a streaming/sampling result yielding an explicit NP-verifiable A with EF bridge or realizing the ell gap"],\n' + \
 '    ["Learning-augmented algorithms / advice complexity (learned indexes; algorithms with predictions; caching with advice; learning-augmented SAT PPSZ/MAX-SAT; AOC string guessing; dual bin packing; predictor sample complexity; Pich-Santhanam)\",\"SAT advice is random variable subsets or noisy labels that speed up PPSZ and raise MAX-SAT ratios; the gap is a competitive-ratio bound in eta/OPT or an advice-class separation explicitly analogous to pseudo-poly vs poly; feasible SAT anticheckers are a conditional proof-complexity assumption\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice sampling gap; no Boolean crossing\",\"a learning-augmented result yielding an explicit NP-verifiable A with EF bridge or an ell^{1-o(1)} advice gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 18, part 2: learning-augmented algorithms / advice complexity (2026-11-28)

Opened learned index structures, algorithms-with-predictions consistency/
robustness, caching with learned advice, learning-augmented SAT (PPSZ speedup,
MAX-SAT ratios), AOC string-guessing advice complexity, dual bin packing advice
classes, predictor sample complexity and Pich-Santhanam. SAT advice is random
variable subsets or noisy labels; the gap is a competitive-ratio bound in
eta/OPT or an advice-class separation explicitly analogous to pseudo-poly vs
polynomial time; feasible SAT anticheckers remain a conditional proof-complexity
assumption. arXiv 'sampling gap' AND 'advice' returns zero papers.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit
NP-verifiable A or an ell^{1-o(1)} advice gap. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
