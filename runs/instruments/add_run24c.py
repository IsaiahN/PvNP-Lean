from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a model-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a model-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Topological data analysis originals (Edelsbrunner-Letscher-Zomorodian persistence; Zomorodian-Carlsson persistent homology; Singh-Memoli-Carlsson Mapper; Vietoris-Rips NP-hardness; Otter roadmap; Alasli/Tang unvetted preprints)\",\"persistence/Mapper are filtration and nerve constructions; Vietoris-Rips homology NP-hardness is geometric/high-dimensional with low-dimensional caveat; three UNVETTED preprints assert P!=NP or P=NP implies #P=FP via solution-space homology, with no independently validated receipt and no explicit NP-verifiable A\",\"no grounded A; no ell-gap; no Boolean receipt; preprint claims recorded as unverified, P=NP implies #P=FP already refuted in this lineage\",\"a TDA result with an independently checked exact Boolean receipt or an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. number-theory/model-theory) = NO unconditional receipt;'
new = 'all imported closures (incl. TDA unvetted claims) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 24, part 4: topological data analysis (2026-11-29)

Opened Edelsbrunner-Letscher-Zomorodian persistence, Zomorodian-Carlsson
persistent homology, Singh-Memoli-Carlsson Mapper, Vietoris-Rips NP-hardness,
Otter roadmap and three unvetted preprints (Alasli 2508.13200/2603.22211, Tang
2510.17829). Persistence and Mapper are filtration/nerve constructions;
Vietoris-Rips homology NP-hardness is geometric/high-dimensional with a low-
dimensional caveat. The three preprints assert P!=NP or the conditional P=NP =>
#P=FP via solution-space homology, but have no independently validated receipt
and construct no NP-verifiable A; the P=NP => #P=FP route is already refuted in
this lineage. No grounded A, no ell-gap, no Boolean receipt.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an independently
checked exact Boolean receipt or an explicit NP-verifiable A. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
