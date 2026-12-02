import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('problem_space_graph.html')
s = p.read_text(encoding='utf-8')
css = """
/* -- the field-rows (the rung/panel detail-lines): the aligned bordered table-look -- */
.f {
  display: flex; align-items: baseline;
  border-top: 1px solid rgba(255,255,255,0.08);
  padding: 8px 10px; margin: 0;
}
.f:first-of-type { border-top: none; }
.f b {
  flex: 0 0 190px; color: var(--accent, #f0a050); font-size: 0.66rem; font-weight: 700;
  letter-spacing: 0.07em; text-transform: uppercase; padding-right: 14px;
}
.f span { color: #e8eaed; font-size: 0.88rem; line-height: 1.6; }
.f:hover { background: rgba(255,255,255,0.03); }
"""
if '.f b {' not in s:
    i = s.find('</style>')
    s = s[:i] + css + s[i:]
    p.write_text(s, encoding='utf-8')
    print('.f field-row styles added')
else:
    print('.f styles already present')
