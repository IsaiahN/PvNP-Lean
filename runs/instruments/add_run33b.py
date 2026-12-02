from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a philosophy-of-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a philosophy-of-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Immunology / virology originals (Eigen-Schuster quasispecies error threshold; Jerne idiotypic network theory 1974; Burnet clonal selection randomization; germinal-center SHM affinity maturation Kepler-Perelson cyclic re-entry; antibody diversity generation)\",\"formal-looking objects over binary genotype strings (master sequence, mutant spectrum, error threshold) and SHM variant selection are DOMAIN-INTERNAL Darwinian mutation/selection over sequence/affinity space, not SAT truth tables; immune network framed as complex adaptive system decision analogy\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; genotype space is not Boolean formula space\",\"an immunology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + philosophy-of-science (falsification methodological, not antichecker) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + philosophy/immunology (search domain-internal) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 33, part 4: immunology / virology (2026-11-29)

Opened Eigen-Schuster quasispecies theory (error threshold), Jerne's idiotypic
network theory (1974), Burnet's clonal selection, germinal-center SHM affinity
maturation (Kepler-Perelson cyclic re-entry) and antibody diversity generation.
The formal-looking objects over binary genotype strings (master sequence, mutant
spectrum, error threshold) and SHM variant selection are domain-internal Darwinian
mutation/selection over sequence or affinity space, not SAT truth tables or NP
verifiers; immune network theory is a complex-adaptive-system analogy. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an immunology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
