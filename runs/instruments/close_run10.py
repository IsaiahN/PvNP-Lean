from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an explicit input-dependent NP-verifiable antichecker set A with EF-proved transformation, or an adaptive gap-closing reduction"]\n  ]));'
row = 'an explicit input-dependent NP-verifiable antichecker set A with EF-proved transformation, or an adaptive gap-closing reduction"],\n' + \
 '    ["Tacit-knowledge / proof-explanation practice (substack essay; FAILURE_MODES.md; METHOD/10; METHOD/12; local record; README)","text carries context, some subtext, almost no pretext; only the ground settles truth; a complete sourced typed map can still leave the answer unreachable; calling the map the theorem is verdict overreach","rule imported, not a crossing: the map is lineage, arrangement and head start, never the answer without a checker receipt","an opened checker receipt, a proof crossing the gate, or an outside frame reporting a shape failure"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 10, part 3: tacit-knowledge / proof-explanation practice (2026-11-28)

Opened the tacit-knowledge essay, FAILURE_MODES.md, METHOD/10, METHOD/12,
the local record and README. Rule: text carries context, some subtext and
almost no pretext; only the ground settles truth. A complete, sourced, typed
map can still leave the answer unreachable. Calling the map the theorem is
verdict overreach. Every boundary must be scoped to what was measured and carry
a named reverser; only a ground receipt makes a claim grounded.

This is a rule import, not a crossing. Reverser: an opened checker receipt, a
proof crossing the gate, or an outside frame reporting a shape failure. The
circle is unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
