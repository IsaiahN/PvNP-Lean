from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
old = '"a ground receipt inverting hardness -> antichecker into antichecker -> circuit lower bound without extra premises"]\n  ]));'
new = '"a ground receipt inverting hardness -> antichecker into antichecker -> circuit lower bound without extra premises"],\n    ["GCT originals (Mulmuley-Sohoni; Bürgisser-Ikenmeyer-Panova 2016; Bürgisser-Landsberg-Manivel-Weyman; Grochow-Mulmuley-Qiao; Blasiak et al; Christandl et al)","occurrence obstructions ruled out (Thm 1.4, n >= m^25); multiplicity obstructions explicitly NOT ruled out; P vs NP is program motivation, not a proved implication; no explicit candidate family constructed","corrected boundary: GCT occurrence route closed, multiplicity route OPEN; still no Boolean crossing","a proved multiplicity obstruction, or any GCT implication from arithmetic separation to Boolean P vs NP"]\n  ]));'
print('html', old in s)
s = s.replace(old, new, 1)
# update barrier row for GCT occurrence to reflect scope
old2 = '["GCT occurrence obstructions","5","occurrence-obstruction route","non-occurrence GCT","prior record: excluded"]'
new2 = '["GCT occurrence obstructions","5","occurrence-obstruction route ONLY (BIP Thm 1.4)","multiplicity obstructions OPEN; non-occurrence GCT","original opened: occurrence closed, multiplicity NOT ruled out"]'
print('barrier row', old2 in s)
s = s.replace(old2, new2, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old3 = 'algebraic natural proofs*</text>'
print('svg has algebraic natural proofs', old3 in v)
# frame 1 row text for GCT occurrence obstructions
old4 = 'GCT occurrence obstructions'
print('svg GCT row', old4 in v)
v = v.replace('GCT occurrence obstructions</text>', 'GCT occurrence only (multiplicity OPEN)</text>', 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 6, part 2: GCT originals (2026-11-28)

Opened Mulmuley-Sohoni, Bürgisser-Ikenmeyer-Panova (arXiv 1604.06431),
Bürgisser-Landsberg-Manivel-Weyman, Grochow-Mulmuley-Qiao, Blasiak et al and
Christandl et al. Correction: the occurrence-obstruction impossibility
(Theorem 1.4, n >= m^25) rules out ONLY the occurrence route for separating
padded permanent from the determinant orbit closure. The paper explicitly does
not rule out multiplicity obstructions, and Mulmuley's GCT V redirects to them.
P vs NP appears as motivation/analogy, not a proved implication. No explicit
candidate family and no explicit antichecker A is constructed; matrix-multiplication
barriers are separate method-specific results.

Reverser: a proved multiplicity obstruction, or a GCT implication reaching
Boolean P vs NP. crosses_to_boolean = false. The map's earlier broad label
"GCT occurrence obstructions excluded" is narrowed to the occurrence route only;
multiplicity remains OPEN. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
