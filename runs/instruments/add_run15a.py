from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'an unconditional discharge of NP subset of NC1, or an EF-proved set A with the four premises discharged"]\n  ]));'
row = 'an unconditional discharge of NP subset of NC1, or an EF-proved set A with the four premises discharged"],\n' + \
 '    ["AI formalization agents / catalogs (openai/math; anthropics/formal-math; DeepMind formal-conjectures; ProofAtlas; Plectis atlas; Pich-Santhanam)","catalogs hold statements and per-project kernel/comparator receipts; passing a Lean comparator certifies the Lean statement, not the English class claim; the only A-with-EF-bridge is nonuniform and conditional","no terminal receipt; no explicit NP-verifiable A; feasible construction explicitly open","independent semantic review of the terminal proposition + an explicit NP-verifiable A + EF lower bound"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures = NO unconditional NP-verifiable A; only conditional A under NP subset of NC1 (Lemma 27); WE silent on x in L without witness; GCT occurrence CLOSED, multiplicity OPEN; no crossing, no receipt. Fig 2 :31 — receipts cover arrangement only.'
new = 'all imported closures = NO unconditional NP-verifiable A; only conditional A under NP subset of NC1 (Lemma 27); AI catalogs certify statements, not English class claims; WE silent on x in L without witness; GCT occurrence CLOSED, multiplicity OPEN; no crossing, no receipt. Fig 2 :31 — receipts cover arrangement only.'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 15, part 1: AI formalization agents (2026-11-28)

Opened openai/math (730 manuscripts, ~42% top-line formalization, raw research
data), anthropics/formal-math (per-project kernel/comparator receipts for
zeta23, 3sum-apsp, eth, vp-vnp), DeepMind formal-conjectures (5093 statements,
1942 open), ProofAtlas (P vs NP workspace, no claimed separation), Plectis
atlas (a comparator pass certifies the Lean statement, not the English claim)
and Pich-Santhanam. No terminal receipt, no explicit NP-verifiable A; the only
A-with-EF-bridge is nonuniform and conditional.

Reverser: independent semantic review of the terminal proposition plus an
explicit NP-verifiable A and EF lower bound. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
