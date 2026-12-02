from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground receipt inverting A -> separation, or an unrefereed refutation independently verified"]\n  ]));'
row = 'a ground receipt inverting A -> separation, or an unrefereed refutation independently verified"],\n' + \
 '    ["Algorithmic information theory originals (Solomonoff 1964; Kolmogorov 1965; Chaitin 1969; Levin Kt/universal search; Kabanets-Kolokolova chain rule ECCC TR25-089; OPS anti-checker lemma; Pich-Santhanam metamathematics)","AIT invariance theorem and Levin search define K/Kt, universal priors and Omega; chain rule equivalence to E not in io-SIZE plus GapMcKtP; anti-checkers constructive only under NP contained in Circuit[poly]; penalty ell*O(log t), not the ell/polylog(ell) vs O(ell) sampling gap","no explicit NP-verifiable A; no ell-gap realization; no Boolean separation; Pan/Romano-style claims unrefereed or withdrawn","an unconditional chain-rule separation, an explicit NP-verifiable A, or a realized sampling gap"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'optimization/counting/descriptive/parameterized = no NP-verifiable A;'
if old not in v:
    old = 'optimization/counting/descriptive = no NP-verifiable A;'
new = 'optimization/counting/descriptive/parameterized/AIT = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 9, part 2: algorithmic information theory (2026-11-28)

Opened Scholarpedia AIT/universal search, Kabanets-Kolokolova chain rule
(ECCC TR25-089), OPS anti-checker lemma, Pich-Santhanam metamathematics, and
two unrefereed/withdrawn P vs NP preprints. AIT defines K, Kt, Omega and
universal Levin search; the chain-rule equivalence depends on
GapMcKtP NP-hardness plus E not in io-SIZE[2^o(n)]; anti-checkers are
constructive only under NP contained in Circuit[poly]. The penalty is
ell*O(log t), not the ell/polylog(ell) vs O(ell) sampling gap. No explicit
NP-verifiable A and no Boolean separation.

constructs_set_A = false, realizes_ell_gap = false. Reverser: an unconditional
chain-rule separation or explicit A. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
