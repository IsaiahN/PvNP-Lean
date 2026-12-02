from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
repls = [
 ("bonds:'is_instance_of Feige–Kilian antichecker; conditional on small NP oracle'",
  "bonds:'is_instance_of Lipton–Young antichecker; conditional on small NP oracle'"),
 ("s:'The constructive Gap-MCSP antichecker is an instance of the Feige–Kilian antichecker.'",
  "s:'The constructive Gap-MCSP antichecker is an instance of the Lipton–Young antichecker.'"),
 ("ex:\"'find A is unknown' — closed by Lipton–Young unconditional set existence\"",
  "ex:\"'find A is unknown' — closed by Lipton–Young set existence conditional on hardness\""),
]
for old, new in repls:
    print('html', old[:40], old in s)
    s = s.replace(old, new, 1)
# add foundational-originals row to L2 import ledger
old_tail = '"checker receipt for exact Boolean statement independently rerun, or an opened paper whose theorem crosses a boundary"]\n  ]));'
new_tail = '"checker receipt for exact Boolean statement independently rerun, or an opened paper whose theorem crosses a boundary"],\n    ["Foundational originals (Cook 1971; Levin 1973; Karp 1972; Razborov-Rudich 1994; Aaronson-Wigderson 2009; Lipton-Young 1994; Feige-Kilian 1997)","CORRECTIONS: antichecker is Lipton-Young not Feige-Kilian; AW definition is asymmetric and contains no VP/VNP transfer; Levin domination is 1986 not 1973; Lipton-Young set existence is conditional on hardness; range avoidance is not a Lipton-Young object","verifies barrier attributions; exposes unmapped objects (Karp 21 problems, Levin universal search, RR AC0-natural proofs, AW non-k-algebrizing, Feige-Kilian refereed games)","an opened original reversing any correction, e.g. Feige-Kilian authoring the antichecker theorem or AW stating a VP!=VNP transfer"]\n  ]));'
print('ledger', old_tail in s)
s = s.replace(old_tail, new_tail, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = '<text x="545" y="872" fill="#ffe9bd">NAMED: Condition 2, Efficient Adversaries (CCC 2026) — set A exists; EF proving F efficiently open; adaptive GapLearn OPEN, adaptive Avoid CLOSED (AM and coAM)</text>'
new = '<text x="545" y="872" fill="#ffe9bd">NAMED: Condition 2, Efficient Adversaries (CCC 2026) — set A exists under hardness premise; EF proving F efficiently open; adaptive GapLearn OPEN, adaptive Avoid CLOSED</text>'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')
