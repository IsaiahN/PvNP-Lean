from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a functional-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a functional-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Analytic number theory / Riemann hypothesis closure (PNT explicit bounds; zeta zero-free regions; Lindelof zero density; Dirichlet L-functions; Mulmuley GCT link via RH over finite fields; Perez-Guijarro BPP/samp; quantum sampled advice)\",\"RH claims strictly scoped: unconditional zero-free regions, Lindelof-conditional density, an announced Re(s)>7/8 half-plane (not RH); the only P-vs-NP link is Mulmuley's GCT RESEARCH PROGRAM using RH over finite fields, not classical RH and not a proof; sampling-advice gaps (BPP/samp subset P/poly, O(sqrt(log m/m)) quantum) are not the ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; RH and P vs NP are separate open Millennium problems\",\"an analytic-number-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + rep/Lie/functional-analysis/analysis/number-theory = NO premise discharged; pure-math closures no Boolean object; no receipt;'
new = 'all closures + rep/Lie/functional-analysis/analysis/number-theory = NO premise discharged; GCT-RH a program not proof; pure-math no Boolean object; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 36, part 1: analytic number theory / Riemann hypothesis (2026-11-29)

Opened explicit bounds for the prime number theorem, zeta zero-free regions,
Lindelof-conditional zero density, Dirichlet L-functions, Mulmuley's GCT link,
Perez-Guijarro's BPP/samp and quantum sampled advice. RH claims are strictly scoped:
unconditional zero-free regions, Lindelof-conditional density, an announced Re(s)>7/8
half-plane (not RH). The only P-vs-NP link is Mulmuley's GCT research program using
RH over finite fields, not classical RH and not a proof; sampling-advice gaps
(BPP/samp subset P/poly, O(sqrt(log m/m)) quantum) are not the ell-gap. No explicit
NP-verifiable A, no Boolean crossing; RH and P vs NP are separate open problems.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an analytic-number-
theory result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
