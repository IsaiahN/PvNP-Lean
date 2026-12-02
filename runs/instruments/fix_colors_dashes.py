import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# ---------- 1. the color-remap: the legacy-palette -> the pathfinder-palette ----------
# the semantic-families: the greens, the blues, the gold->amber, the purples, the reds,
# the pale-tints -> the family-lights, the dark-navy-fills -> the bg-tokens
COLORMAP = {
    '#4fd18b': '#4ade80', '#8fcba7': '#4ade80',
    '#6cc6ff': '#60a5fa', '#3b6ea8': '#60a5fa',
    '#9fd8ff': '#93c5fd', '#9ec8e8': '#93c5fd', '#cfe4f7': '#93c5fd',
    '#e6f0fa': '#93c5fd', '#dff1ff': '#93c5fd',
    '#d8a23a': '#f0a050', '#ffe9bd': '#fdba74',
    '#d6ffe6': '#86efac', '#9fffc0': '#86efac', '#9fd8a8': '#86efac', '#b7e8cb': '#86efac',
    '#c0b0ea': '#c084fc', '#a99bd6': '#c084fc',
    '#ffb0b0': '#fca5a5', '#d9a1a1': '#fca5a5', '#ffe3e3': '#fca5a5',
    '#93a7bd': '#9aa0b0', '#8a8aaa': '#6b7280',
    '#070b14': '#0d0f14', '#0e1726': '#0f1117', '#101c2b': '#1a1d27',
    '#142239': '#1a1d27', '#1b2940': '#242836', '#27405e': '#242836',
    '#3a3560': '#242836', '#3a2a10': '#242836', '#2a1417': '#1a1d27',
    '#12321f': '#1a1d27', '#9b4b52': 'rgba(249,115,115,0.18)',
}
for f in ['literature_graph.html', 'p_np_venn.html', 'proto_instrument.html', 'problem_space_graph.svg']:
    p = Path(f)
    s = p.read_text(encoding='utf-8')
    n = 0
    for old, new in COLORMAP.items():
        n += s.count(old)
        s = re.sub(re.escape(old), new, s, flags=re.I)
    p.write_text(s, encoding='utf-8')
    print(f'{f}: {n} colors remapped')

# ---------- 2. the em-dash-purge: every html-page, the em/en-dashes -> " - " ----------
for f in Path('.').glob('*.html'):
    if f.name.startswith('svg_') or f.name.startswith('debug'):
        continue
    s = f.read_text(encoding='utf-8')
    n = s.count('\u2014') + s.count('\u2013')
    if n:
        s = s.replace('\u2014', ' - ').replace('\u2013', ' - ')
        f.write_text(s, encoding='utf-8')
        print(f'{f.name}: {n} dashes purged')

# the convert-time guard: the sources' dashes render purged from now on
c = Path('convert_docs.py')
s = c.read_text(encoding='utf-8')
if "inline_md_dashes" not in s:
    old_i = "def inline(t, quote=False):"
    new_i = ("def inline(t, quote=False):\n"
             "    t = t.replace('\\u2014', ' - ').replace('\\u2013', ' - ')  # no em-dashes on the pages")
    assert old_i in s
    s = s.replace(old_i, new_i, 1)
    c.write_text(s, encoding='utf-8')
    print('convert_docs: the dash-guard added')
