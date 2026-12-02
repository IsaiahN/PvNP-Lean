from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = '"an oracle-free diagonalization or a resource-bounded hierarchy result crossing P vs NP"]\n  ]));'
row = '"an oracle-free diagonalization or a resource-bounded hierarchy result crossing P vs NP"],\n' + \
 '    ["Learning theory originals (Valiant 1984 PAC; Pitt-Valiant 1988; Kearns-Vazirani 1994; Angluin 1988; Littlestone 1988 WINNOW; Schapire 1990; Feldman 2009/10; Kalai-Kanade 2009)","nonadaptive NP-hardness of consistent-representation finding is conditional (R != NP); boosting adaptivity is internal to learning; no occurrence of coAM or antichecker in the originals; TR26-052 Theorem 1.12 sends reductions into coAM containment, not out","no NP/gap-to-learning reduction crossing coAM; no explicit set A; the suggested adaptive escape remains external to these papers","an actual adaptive NP/gap-to-GapLearn reduction evading coAM, or an NP-verifiable A derived from hard-core sets"]\n  ]));'
print('html ledger', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability = no NP-verifiable A; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
new = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability/learning originals = no NP-verifiable A; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
print('svg footer', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 6, part 4: learning-theory originals (2026-11-28)

Opened Valiant 1984 (PAC), Pitt-Valiant 1988, Kearns-Vazirani 1994, Angluin
1988, Littlestone 1988 (WINNOW), Schapire 1990, Feldman 2009/10 and
Kalai-Kanade 2009 full texts. None contains the terms coAM or antichecker.
Classic NP-hardness of consistent-representation finding is nonadaptive and
conditional (R != NP); boosting adaptivity is internal to the learner. TR26-052
Theorem 1.12 runs the reduction INTO coAM containment, so an NP-complete language
cannot cross unless NP is contained in coAM. The suggested adaptive escape comes
from TR26-052's citation of boosting, not from any original.

constructs_set_A = false, crosses_coam = false. Reverser: an actual adaptive
NP/gap-to-GapLearn reduction evading coAM, or an NP-verifiable A derived from
hard-core sets. None found. Circle unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
