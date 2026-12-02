from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a vision result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a vision result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computer architecture / parallel computing originals (Wyllie PRAM 1979; NC/NC1 and PRAM; Flynn taxonomy SIMD/SIMT; Amdahl law; cache coherence snooping/directory; hypercube topology; Cook-Reckhow proof complexity)\",\"PRAM is the model underlying NC, with NC subset of P and NC = P explicitly open; Amdahl speedup and cache coherence are hardware limits; Cook-Reckhow p-bounded TAUT iff NP = co-NP is the open conditional program; Frege corresponds to VNC1 formalizing NC1 reasoning, not an assumed NP subset of NC1\",\"no explicit NP-verifiable A over SAT truth tables; no ell^{1-o(1)} advice gap; no Boolean crossing; NP subset of NC1 remains unproven\",\"an architecture result discharging NP subset of NC1 or yielding an explicit NP-verifiable A with EF bridge\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry/reversible-computing/graphics/vision) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. architecture/parallel) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 21, part 1: computer architecture / parallel computing (2026-11-29)

Opened Wyllie's PRAM model (1979), NC/NC1 via uniform circuits and PRAM, Flynn's
taxonomy (SISD/SIMD/MISD/MIMD, SIMT/GPU), Amdahl's law, cache coherence,
hypercube interconnection topology and Cook-Reckhow proof complexity. PRAM is
the model underlying NC with NC subset of P and NC = P explicitly open; Amdahl
speedup and cache coherence are hardware limits. Cook-Reckhow p-bounded TAUT iff
NP = co-NP is the open conditional program; Frege corresponds to VNC1 formalizing
NC1 reasoning, not an assumed NP subset of NC1. No explicit NP-verifiable A, no
advice gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: discharge NP
subset of NC1 or construct an explicit NP-verifiable A with EF bridge. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
