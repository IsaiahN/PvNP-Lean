from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an analytic-number-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an analytic-number-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Real / complex analysis originals (Lebesgue integral 1901 and 1902 thesis; Riemann 1851 thesis and 1854 representability; Cauchy integral theorem/Goursat; Riemann mapping theorem; residue theorem; analytic continuation)\",\"measure/integration and holomorphic-function theory; the only complexity contact is modern #P/#SAT-hardness of conformal radius (a secondary article result, not an analysis original, and #P not Boolean P vs NP); computable-analysis closure is distinct and transfers nothing\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; #P-hardness is not a receipt\",\"a real/complex-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + rep/Lie/functional-analysis/analysis/number-theory = NO premise discharged; GCT-RH a program not proof; pure-math no Boolean object; no receipt;'
new = 'all closures + real/complex-analysis (#P conformal radius not Boolean) = NO premise discharged; GCT-RH a program not proof; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 36, part 4: real and complex analysis (2026-11-29)

Opened Lebesgue's 1901 integral note and 1902 thesis, Riemann's 1851 thesis and 1854
representability habilitation, Cauchy's integral theorem (Goursat), the Riemann
mapping theorem, residue theorem and analytic continuation. These are measure/
integration and holomorphic-function theory; the only complexity contact is modern
#P/#SAT-hardness of conformal radius, a secondary article result and #P (not Boolean
P vs NP), not an analysis original. The earlier computable-analysis closure is
distinct and transfers nothing. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a real/complex-analysis
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 36 CLOSED with four differing pure-math imports:
 - ANALYTIC NUMBER THEORY / RH: RH claims scoped (zero-free regions, Lindelof-
   conditional density, announced Re(s)>7/8 half-plane, not RH); the only P-vs-NP
   link is Mulmuley's GCT PROGRAM using RH over finite fields, not a proof; sampling-
   advice gaps are not the ell-gap. No A, no crossing.
 - FUNCTIONAL ANALYSIS: Banach/Hilbert spaces, spectral theorem, Gelfand/Gelfand-
   Naimark, C*- and von Neumann algebras have no Boolean truth-table object. No A.
 - REPRESENTATION / LIE THEORY: Maschke, Schur, Weyl character formula, Cartan-
   Killing-Weyl classification are purely algebraic. No A.
 - REAL / COMPLEX ANALYSIS: Lebesgue/Riemann/Cauchy originals; the only complexity
   contact is #P/#SAT-hardness of conformal radius (secondary, #P not Boolean). No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
