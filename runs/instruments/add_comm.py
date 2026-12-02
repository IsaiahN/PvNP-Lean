from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
old = '"an unrelativized classical consequence or conversion of a quantum separation into an NP-verifiable NO-instance"]\n  ]));'
new = '"an unrelativized classical consequence or conversion of a quantum separation into an NP-verifiable NO-instance"],\n    ["Communication complexity originals (Yao 1979; Babai-Frankl-Simon 1986; Kushilevitz-Nisan; Sherstov disjointness survey; Jukna; Rothvoss log-rank; Lipton-Young; Efficient Adversaries)","CC separations are model-internal: P^cc not equal NP^cc explicitly has nothing to do with Turing-machine P vs NP; Lipton-Young gives hardness -> antichecker only; no ell-gap","no explicit NP-verifiable A; no crossing; inversion requires S1_2 proves a p-time antichecker generator AND EF not p-bounded","a ground receipt inverting hardness -> antichecker into antichecker -> circuit lower bound without extra premises"]\n  ]));'
print('html', old in s)
s = s.replace(old, new, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old2 = 'IMPORTS: SAT certs = per-instance; formalization = statements only; monographs = no proof-to-Boolean bridge; refereeing = no claim survives; pseudorandomness/coding/quantum = no explicit NP-verifiable A and no classical crossing. Fig 2 :31 — receipts cover arrangement only.'
new2 = 'IMPORTS: SAT certs per-instance; formalization statements only; monographs no Boolean bridge; refereeing no survivor; pseudorandomness/coding/quantum/communication = no explicit NP-verifiable A and no classical crossing. Fig 2 :31 — receipts cover arrangement only.'
print('svg', old2 in v)
v = v.replace(old2, new2, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 6, part 1: communication complexity (2026-11-28)

Opened Yao 1979, Babai-Frankl-Simon 1986, Kushilevitz-Nisan, Sherstov's
disjointness survey, Jukna, Rothvoss's log-rank bound, plus Lipton-Young and
Efficient Adversaries for the inversion direction. CC separations are explicitly
model-internal: Babai-Frankl-Simon say the superscript notation applies "unless
TM's are specifically mentioned", and Jukna says fixed-partition CC separations
have "nothing to do with the relations between Turing machine classes". The
canonical DISJ gap is Omega(sqrt n) to Omega(n); the log-rank gap is
polylog(r) to O(sqrt r log r) — neither is the ell/polylog(ell) vs O(ell)
sampling gap. Lipton-Young gives hardness -> antichecker; inverting it requires
S^1_2 proving a p-time antichecker generator AND EF not p-bounded, both unproved.
constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground receipt
inverting the direction without extra premises. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
