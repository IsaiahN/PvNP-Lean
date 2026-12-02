from pathlib import Path

def rep(s, old, new, label):
    if old not in s:
        print('NOT FOUND:', label)
        return s
    s = s.replace(old, new, 1)
    print('updated:', label)
    return s

# ---------------- literature_graph.html ----------------
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

s = rep(s,
    'A recurring job (aut_221d61db1001qSfigvHMtC7ejw, every 15 minutes, expires 2026-11-29T14:38:53-06:00) keeps the traversal running.',
    'A recurring job (aut_22874e71f001XhGOo2jdyeUQRb, every 20 minutes, America/Chicago) keeps the traversal running; it deletes itself only on a ground-certified receipt.',
    'automation reference')

s = rep(s, 'Clay lists P vs NP unsolved as of 26 Nov 2026',
    'Clay lists P vs NP unsolved as of 29 Nov 2026', 'Clay date')

s = rep(s, 'Traversal ends at SATURATION, not at P=NP or P not equal NP.',
    'Traversal ends at SATURATION, not at P=NP or P not equal NP. All crossings are inward/outward between frames in a web, never upward/downward in a rank hierarchy (Fig 13 :4).',
    'web correction in TETHER RULING')

s = rep(s, "['77','runs logged']", "['118','runs logged']", 'runs logged banner')

s = rep(s,
    'STATUS: 1 uncrossed composition · 8 inclusion rules · 4 open premises · NO terminal receipt. Nothing here settles P vs NP.',
    'STATUS: 1 uncrossed composition · 8 inclusion rules · 4 open premises · NO terminal receipt. Web, not spine — crossings are inward/outward (Fig 13 :4). Nothing here settles P vs NP.',
    'index status line')

p.write_text(s, encoding='utf-8')

# ---------------- p_np_venn.html ----------------
p2 = Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html')
v = p2.read_text(encoding='utf-8')

v = rep(v, '312 opened closures', '392 opened closures', 'venn closure count (table)')
v = rep(v, 'no witness was found in 312 closures', 'no witness was found in 392 closures', 'venn closure count (legend)')

anchor = '      <tr data-s="open"><td>P = NP ?</td>'
new_row = ('      <tr data-s="conditional"><td>NP ⊄ SIZE(n^ℓ) for every ℓ (ℓ-gap)</td>'
           '<td class="cond">conditional, not realized</td>'
           '<td>CCC 2026 requires efficient EF-provable anticheckers (Condition 2); ECCC TR23-199 requires feasible S¹₂-provable anticheckers and EF not p-bounded</td>'
           '<td>an unconditional explicit NP-verifiable antichecker set A over SAT truth tables</td></tr>\n')
if anchor in v:
    v = v.replace(anchor, new_row + anchor, 1)
    print('updated: venn conditional row')
else:
    print('NOT FOUND: venn conditional row anchor')

panel = """
<div class="panel">
  <h2>5 · Where the traversal stands (run 118, 29 Nov 2026)</h2>
  <p class="sub">One composition, eight inclusion rules, four open premises, no terminal receipt. 118 runs logged; 392 differing closures opened; every one returned constructs_set_A = false with no crossing. Nothing here settles P vs NP.</p>
  <p class="sub">What the last stretch established: a checker certificate is issued from inside the frame it grades (runs 115-116). The frame sits behind a membrane on another stratum; only output crosses down, and the ground maintainers mechanisms stay hidden. A maintainer inside the machine with power to alter the result is the circularity (run 117). Crossings are inward/outward between frames in a web, never upward/downward in a rank hierarchy; the parents ground does not name the childs checker (Fig 13 :4, Fig 8 :27-31).</p>
  <p class="sub">Run 118 tested reach in a web from four directions: percolation (a finite cluster looks infinite from inside), graph reachability (path existence, a preorder not a ranking), sheaf gluing (the obstruction lives in the overlaps, outside any single patch), and belief revision (the record grows while reachable conclusions fall). Reach is adjacency, nonmonotone against a monotone record; depth and genuine absence look the same from inside. Two claimed topological/categorical P!=NP proofs were downgraded to filters: neither supplies a certified antichecker set A. Fig 9 :60 — filters for the budget, witnesses for the verdict.</p>
  <p class="sub">Four premises remain uncut: EF not p-bounded; a feasible/S¹₂-provable antichecker generator for SAT; E hard for subexponential-size circuits; an adaptive ℓ-gap reduction. Search that finds nothing is never a proof of absence, and convergence is corroboration, not a verdict.</p>
</div>

"""
if '<script>\nfunction flt(mode)' in v:
    v = v.replace('<script>\nfunction flt(mode)', panel + '<script>\nfunction flt(mode)', 1)
    print('updated: venn status panel')
else:
    print('NOT FOUND: venn script anchor')

p2.write_text(v, encoding='utf-8')
