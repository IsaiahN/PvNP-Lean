p = r'C:\Users\Admin\Desktop\decode\literature_graph.html'
s = open(p, encoding='utf-8').read()
anchor = 'receipt = explicit Taut protocol with NP-only prover + iEF-proved soundness + iEF-proved average-case hardness + lower bound; unconditional claim must also deliver NEXP not in P/poly"]\n  ]));'
row = 'receipt = explicit Taut protocol with NP-only prover + iEF-proved soundness + iEF-proved average-case hardness + lower bound; unconditional claim must also deliver NEXP not in P/poly"],\n    ["Learning-theoretic boosting closure (TR26-052 Section 1.3; Schapire 1990; Feldman 2010; Kalai-Kanade 2009; Hirahara-Nanashima FOCS 2021 = HN21; Goldberg-Kabanets CCC 2023 = GK23)","adaptive reductions are SUGGESTED, not constructed; every TR26-052 NP-hardness reduction is nonadaptive; HN21 boosting causes cubic hypothesis-size blowup","no concrete adaptive reduction closing ell/polylog ell vs O(ell); citation correction: HN21 is Hirahara-Nanashima, GK23 is Goldberg-Kabanets","an actual adaptive Turing reduction to GapLearn[ell] at sigma=ell/polylog(ell) evading coAM barrier and cubic blowup"]\n  ]));'
print('found', anchor in s)
s = s.replace(anchor, row, 1)
open(p, 'w', encoding='utf-8', newline='').write(s)
