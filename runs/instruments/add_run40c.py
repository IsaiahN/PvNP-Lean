from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a sports/biomechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a sports/biomechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Veterinary / animal science closure (agent returned FRONTIER sources, not veterinary originals: Efficient Adversaries CCC 2026 Condition 2; Pich-Santhanam arXiv 2312.08163/JACM 2026; Atserias-Muller magnification; hardness magnification survey; provable learning/automatability)\",\"the A over SAT truth tables is nonconstructive Lipton-Young/MinMax or NP-oracle greedy, not an explicit NP-verifiable set; the ell-gap NP not in Circuit[n^ell] is Arteche's CONDITIONAL reversal from provably constructive anticheckers (Condition 2, an assumption); strongest unconditional conclusion is NEXP not subset P/poly; vet-side receipts absent\",\"no explicit NP-verifiable A; ell-gap conditional on assumed premise; no Boolean crossing; veterinary closure itself yielded no relevant receipt\",\"a veterinary/animal-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + geology/sports-biomechanics (Boolean=search syntax) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + vet(frontier sources)/meteorology = NO premise discharged; ell-gap conditional CC<-PC; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 40, part 3: veterinary / animal science (2026-11-29)

The research agent returned frontier complexity sources rather than veterinary
originals; recorded honestly. Efficient Adversaries (CCC 2026) Condition 2 and
Pich-Santhanam (arXiv 2312.08163 / JACM 2026) define A over SAT truth tables only
nonconstructively (Lipton-Young/MinMax case analysis or NP-oracle greedy), not as an
explicit NP-verifiable set; the ell-gap NP not in Circuit[n^ell] is Arteche's
CONDITIONAL reversal from provably constructive anticheckers (Condition 2, an
assumption). The strongest unconditional conclusion is NEXP not subset P/poly; no
veterinary-side receipt exists. No explicit NP-verifiable A, no unconditional ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: CC<-PC (proof-
complexity-to-circuit) is conditional on assumed anticheckers; no unconditional
Boolean crossing. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
