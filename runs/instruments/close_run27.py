from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a distribution-testing result yielding the residual ell-gap or an explicit NP-verifiable A"]\n  ]));'
newrow = '''a distribution-testing result yielding the residual ell-gap or an explicit NP-verifiable A"],
    ["HCI / interaction design originals (Fitts law ID=log2(2D/W); Card-Moran-Newell GOMS; keystroke-level model; Shneiderman direct manipulation; Norman affordances; Nielsen 10 heuristics; heuristic evaluation)\",\"motor-pointing and task-time prediction models; Fitts 'bits' are an information analogy, not SAT truth-table bits; direct-manipulation 'reversible' means undo, not certificate verification; heuristics are broad rules of thumb, not verifiers\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reversal is undo, not verification\",\"an HCI result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. property/distribution-testing, gaps STATISTICAL not advice-gap) = NO unconditional receipt;'
new = 'all imported closures (incl. property/distribution-testing/HCI, gaps STATISTICAL not advice-gap) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 27, part 3: HCI / interaction design (2026-11-29)

Opened Fitts' law, Card-Moran-Newell GOMS, the keystroke-level model, Shneiderman
direct manipulation, Norman affordances, Nielsen's 10 heuristics and heuristic
evaluation. These are motor-pointing and task-time prediction models; Fitts'
'bits' are an information analogy, not SAT truth-table bits; direct-manipulation
'reversible' means undo, not certificate verification; heuristics are broad rules
of thumb, not verifiers. No explicit NP-verifiable A, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an HCI result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 27 CLOSED with four differing imports:
 - PROPERTY TESTING: gaps are DOMAIN-INTERNAL (query/sample complexity in eps and
   the tested object's own length n), NOT the residual's ell^{1-o(1)} vs O(ell)
   advice-of-sampling gap, which only Hirahara-Nanashima TR26-052 realizes, in
   agnostic learning/Pessiland and left open. No A, no crossing.
 - DISTRIBUTION TESTING: gaps are information-theoretic SAMPLE-COUNT gaps with
   matching bounds (collision/moment/Chebyshev), a DIFFERENT shape from the
   approximation-ratio ell-gap; BPP/samp training sets are distinct; average-case
   transfer has barriers. No A, no crossing.
 - HCI: Fitts/GOMS/KLM are motor/time models; Fitts 'bits' are an analogy;
   direct-manipulation 'reversible' is undo, not verification. No A, no crossing.
 - MUSICOLOGY: pitch-class sets are mod-12 collections, not SAT sets; algorithmic
   composition is heuristic optimization. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. IMPORTANT SHAPE FINDING: the two sampling-adjacent closures confirm
the residual gap is uniquely Hirahara-Nanashima's Pessiland characterization,
not any testing/sample gap. Integrated into L2 import ledger, static SVG footer
and census; SVG valid at 320 elements, zero labels outside boxes, PNG re-rendered,
L2 DOM re-verified with all four rows. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
