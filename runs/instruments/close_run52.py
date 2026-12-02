from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an acoustics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an acoustics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Forestry / wood science closure (agent returned mixed frontier sources: sustained-yield forest management; forest succession Markov/shade-tolerance; plus frontier TR23-199, TR25-041 meta-mathematics, gap theorems, AASC SAT-endpoint Lean/Zenodo self-audit UNVERIFIED)\",\"forestry sources (sustained yield, succession statistics, silviculture) are ecological/management; the frontier sources are CONDITIONAL (feasible anticheckers premise; P!=NP-conditioned CSP gaps; iEF feasible-proof of P=NP an open problem); the AASC SAT-separator-endpoint claim is SELF-AUDITED with no independent receipt and scopes Cook-Levin/Karp out\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frontier/self-audit recorded honestly\",\"a forestry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Horticulture / agronomy closure (agent returned frontier sources: crop rotation LIEBIG law of minimum, irrigation, precision agriculture named; actual sources OPS magnification, Das magnification survey, Efficient Adversaries Cond 2, Pich-Santhanam, Pich localizability, Atserias-Muller, Fortnow-Pavan-Sengupta)\",\"agronomy terms are domain-internal; the cited complexity receipts are all CONDITIONAL: anticheckers over arbitrary f truth tables (not SAT), NP-oracle greedy construction, S^1_2 feasible-anticheckers hypothesis, locality barrier to NC^1, crossing only to NP^⊕P or NP not in P/poly; Fortnow-Pavan-Sengupta's SAT-instance counterexample set is coNP-verifiable/conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; barrier map not separation\",\"a horticulture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + acoustics(source-rot URL) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + forestry/horticulture(frontier sources) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 52, part 3: forestry / wood science (2026-11-29)

The research agent returned mixed frontier sources alongside forestry material; recorded
honestly. Sustained-yield management and forest succession statistics are ecological;
frontier sources are conditional (feasible-anticheckers premise, P!=NP-conditioned CSP
gaps, feasible-proof-of-P=NP an open problem); the AASC SAT-separator-endpoint claim is
self-audited with no independent receipt and scopes Cook-Levin/Karp out. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: self-audit is not a receipt.
Circle unchanged.

## Automation run 52, part 2: horticulture / agronomy (2026-11-29)

The research agent returned frontier sources; recorded honestly. Agronomy terms
(crop rotation, Liebig's law of the minimum, irrigation, precision agriculture) are
domain-internal; the cited complexity receipts are all conditional: anticheckers over
arbitrary f truth tables (not SAT), NP-oracle greedy construction, the S^1_2
feasible-anticheckers hypothesis, a locality barrier to NC^1, crossings only to NP^⊕P or
NP not in P/poly; Fortnow-Pavan-Sengupta's SAT-instance counterexample set is
coNP-verifiable and conditional. This is a barrier map, not a separation or collapse.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; all conditional.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 52 CLOSED with four differing imports:
 - FISHERIES: Beverton-Holt/Ricker/MSY continuous population models; 'virtual' VPA is
   stock reconstruction, not verifier. No A.
 - ACOUSTICS: wave equations/reverberation/decibel physical; source-rot (Rice-Kellogg URL
   now a casino affiliate page) noted; antichecker/ell-gap out-of-closure and conditional.
 - FORESTRY: agent returned mixed frontier sources, recorded honestly; sustained yield/
   succession ecological; AASC SAT-endpoint self-audit UNVERIFIED. No A.
 - HORTICULTURE: agent returned frontier sources, recorded honestly; all complexity
   receipts conditional (arbitrary f truth tables, S^1_2 hypothesis, locality barrier,
   crossings to NP^⊕P/NP not in P/poly); barrier map not separation. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
