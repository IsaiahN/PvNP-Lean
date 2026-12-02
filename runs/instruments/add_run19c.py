from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an approximation result yielding an explicit NP-verifiable A or an unconditional Boolean separation"]\n  ]));'
row = 'an approximation result yielding an explicit NP-verifiable A or an unconditional Boolean separation"],\n' + \
 '    ["Fine-grained complexity / conditional lower bounds (SETH edit distance Backurs-Indyk; Williams-style shave-a-polylog; Nederlof survey; Pich-Santhanam; Perez-Guijarro BPP/samp)\",\"all fine-grained bounds are conditional (a faster edit distance would refute SETH); P != NP is a standing assumption; the only real sampling-advice separation is BPP/samp strictly inside P/poly over labeled training sets, not SAT truth tables\",\"no explicit NP-verifiable A over SAT truth tables; no ell^{1-o(1)} advice gap; no Boolean crossing; feasible anticheckers remain an assumption\",\"a fine-grained or sampling-advice result yielding an explicit NP-verifiable A over SAT or an ell gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing/symbolic-CA/approximation) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing/symbolic-CA/approximation/fine-grained) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is conditional-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 19, part 1: fine-grained complexity / conditional lower bounds (2026-11-28)

Opened the fine-grained complexity survey, Backurs-Indyk edit distance (SETH),
Abboud-Hansen-Vassilevska Williams-Williams shave-a-polylog, Nederlof's survey,
Pich-Santhanam and Perez-Guijarro's BPP/samp separation. All fine-grained bounds
are conditional (a faster edit distance would refute SETH; P != NP is a standing
assumption). The only genuine sampling-advice separation found is BPP/samp
strictly inside P/poly over labeled training sets — randomized learning, not
NP-verifiable anticheckers over SAT truth tables, and no ell^{1-o(1)} vs O(ell)
gap. Feasible anticheckers remain an assumption, with feasible witnessing
functions explicitly open.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an ell gap. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
