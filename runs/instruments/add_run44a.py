from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a pharmacology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a pharmacology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Microbiology / germ theory originals (Pasteur germ theory and spontaneous-generation refutation 1862/1878; Koch postulates and tuberculosis aetiology 1882; Henle-Koch-Falkow criteria; Fleming penicillin 1929; Avery-MacLeod-McCarty DNA transforming principle 1944)\",\"culture-based causal tests, staining/visualization and purified fractions establish bacterial causation; Koch's 'proof' is inductive medical causation and Avery's specificity is experimental, not computational verification; no truth tables, verifier set or sampling gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; causal bacteriology only\",\"a microbiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + pharmacology(AASC P=NP archive UNVETTED) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + microbiology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 44, part 1: microbiology / germ theory (2026-11-29)

Opened Pasteur's germ theory and spontaneous-generation refutation (1862/1878), Koch's
postulates and tuberculosis aetiology (1882), the Henle-Koch-Falkow criteria, Fleming's
penicillin (1929) and Avery-MacLeod-McCarty's DNA transforming principle (1944).
Culture-based causal tests, staining and purified fractions establish bacterial
causation; Koch's "proof" is inductive medical causation and Avery's specificity is
experimental, not computational verification. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a microbiology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
