from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a database result yielding an explicit NP-verifiable A or a receipted Boolean separation"]\n  ]));'
row = 'a database result yielding an explicit NP-verifiable A or a receipted Boolean separation"],\n' + \
 '    ["Streaming / sketching / sampling (AMS sketches; CountSketch/CountMin; reservoir sampling Vitter 1985; turnstile model; StreamingCycles communication lower bounds; hardness magnification anticheckers; unreviewed quantale-weakness preprint)","turnstile linear sketches and l_p sampling are algorithmic; the real gap is l^{Omega(l)} vs l^{O(l)}/O(l!) communication for StreamingCycles, not the ell^{1-o(1)} vs O(ell) advice gap; magnification anticheckers are over MCSP truth tables with NP oracle, not an NP-verifiable SAT set A","no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; bridge runs backward","a streaming/sampling result yielding an explicit NP-verifiable A with EF bridge or realizing the ell gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 18, part 1: streaming / sketching / sampling (2026-11-28)

Opened AMS/CountSketch/CountMin linear sketches, reservoir sampling (Vitter
1985), turnstile model, StreamingCycles communication lower bounds, hardness
magnification anticheckers and an unreviewed quantale-weakness preprint.
Turnstile linear sketches and l_p sampling are algorithmic; the real gap here
is l^{Omega(l)} vs l^{O(l)}/O(l!) communication for StreamingCycles, not an
ell^{1-o(1)} vs O(ell) advice-of-sampling gap. Magnification anticheckers are
over MCSP truth tables built with an NP oracle, not an explicit NP-verifiable
SAT set A; the only o(t)/Omega(t) claim is an unreviewed preprint, not a
receipt. The bridge runs backward: sampling gaps and anticheckers formulate
conditional magnification, not a P vs NP result.

constructs_set_A = false, realizes_ell_gap = false, crosses_to_P_vs_NP = false.
Reverser: a streaming/sampling result yielding an explicit NP-verifiable A or
the ell gap. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
