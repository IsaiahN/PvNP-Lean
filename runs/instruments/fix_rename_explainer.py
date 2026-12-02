import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# ---------- 1. the RENAME: literature_graph.html -> problem_space_graph.html ----------
old_p = Path('literature_graph.html')
new_p = Path('problem_space_graph.html')
if old_p.exists():
    s = old_p.read_text(encoding='utf-8')
    # the page's own identity
    s = s.replace('<title>Literature-Derived Problem-Space Graph', '<title>The Problem-Space Graph')
    s = s.replace('Literature-Derived Problem-Space Graph', 'The Problem-Space Graph')
    new_p.write_text(s, encoding='utf-8')
    old_p.unlink()
    print('renamed -> problem_space_graph.html')

# the repo-copy too
repo_old = Path('PvNP-Lean/docs/literature_graph.html')
repo_new = Path('PvNP-Lean/docs/problem_space_graph.html')
if repo_old.exists():
    repo_old.unlink()
    print('repo-copy old removed (the publish re-syncs)')

# ---------- 2. the references ----------
def sub_in(f, pairs):
    p = Path(f)
    if not p.exists():
        return
    s = p.read_text(encoding='utf-8')
    o = s
    for a, b in pairs:
        s = s.replace(a, b)
    if s != o:
        p.write_text(s, encoding='utf-8')
        print(f'{f}: references updated')

pairs = [
    ('literature_graph.html', 'problem_space_graph.html'),
    ('Literature Graph', 'Problem Space Graph'),
    ('The Literature Graph', 'The Problem-Space Graph'),
]
for f in ['inject_nav.py', 'make_hub.py', 'convert_docs.py', 'check_compositions_vs_ledger.py']:
    sub_in(f, pairs)

# the README's references (the site-links)
sub_in('PvNP-Lean/README.md', pairs)
sub_in('README.md', pairs)

# ---------- 3. the explainer on the problem-space-graph page ----------
p = Path('problem_space_graph.html')
s = p.read_text(encoding='utf-8')
explainer = '''
<section id="psg-explainer" style="margin: 0 0 22px; padding: 14px 18px; background: var(--bg-card); border: 1px solid var(--border); border-left: 3px solid var(--accent); border-radius: 10px; font-size: 0.86rem; line-height: 1.7; color: var(--text-secondary);">
  <div style="font-size: 0.65rem; font-weight: 700; letter-spacing: 0.1em; text-transform: uppercase; color: var(--accent); margin-bottom: 6px;">Why this is called a problem-space graph</div>
  <p style="margin: 0 0 8px;">The thought experiment behind the original design: P vs NP is a locked door, and the set of keys could be anywhere in the world. So the search was drawn as a literal map. Six levels organized the view: <strong style="color:var(--text-primary)">L0 World</strong> (the whole cut-ladder at a glance), <strong style="color:var(--text-primary)">L1 Continents</strong> (the major regions of the literature), <strong style="color:var(--text-primary)">L2 Countries</strong> (the theorem-classes and the barrier-cut inside each region), <strong style="color:var(--text-primary)">L3 Frontier</strong> (the typed bonds between live edges), <strong style="color:var(--text-primary)">L4 Node worksheet</strong> (one result at a time), and <strong style="color:var(--text-primary)">L5 Ladder rungs</strong> (the path from a rung to the keys).</p>
  <p style="margin: 0;">Over time the geographic analogue became less useful than the structure it was carrying. For the final record it was stripped out, so the problem-space graph could be organized into the components you see here: classes, barriers, routes, and rungs - navigable, searchable, and honest about what is cut, conditional, or live.</p>
</section>
'''
i = s.find('</h1>')
if i == -1:
    i = s.find('<h1')
    i = s.find('</h1>', i)
i = s.find('\n', i) + 1
s = s[:i] + explainer + s[i:]
p.write_text(s, encoding='utf-8')
print('explainer inserted')
