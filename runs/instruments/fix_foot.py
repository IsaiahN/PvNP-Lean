from pathlib import Path

# 1. pvnp.css: the statusbar fixed-bottom + the body's clearance + the foot's pill-only
p = Path('pvnp.css')
s = p.read_text(encoding='utf-8')
changed = []
old_sb = """.pvnp-statusbar {
  border-top: 1px solid var(--border); background: var(--bg-secondary);
  color: var(--text-muted); font-family: var(--font-mono); font-size: 0.66rem;
  padding: 6px 16px; display: flex; gap: 8px; align-items: center;
}"""
new_sb = """.pvnp-statusbar {
  position: fixed; bottom: 0; left: 0; right: 0; z-index: 250;
  border-top: 1px solid var(--border); background: var(--bg-secondary);
  color: var(--text-muted); font-family: var(--font-mono); font-size: 0.66rem;
  padding: 6px 16px; display: flex; gap: 8px; align-items: center;
}
html.pvnp-page body { padding-bottom: 40px !important; }"""
if old_sb in s:
    s = s.replace(old_sb, new_sb)
    changed.append('statusbar fixed-bottom')
old_foot = """.pvnp-sidebar .side-foot {
  margin-top: auto; padding: 10px 10px 4px;
  display: flex; align-items: center; justify-content: space-between; gap: 9px;
}"""
new_foot = """.pvnp-sidebar .side-foot {
  margin-top: auto; padding: 10px 10px 4px;
  display: flex; align-items: center; justify-content: flex-start; gap: 9px;
}"""
if old_foot in s:
    s = s.replace(old_foot, new_foot)
    changed.append('foot pill-only')
p.write_text(s, encoding='utf-8')
print('css:', changed)

# 2. inject_nav.py: remove the collapse-btn line from the sidebar() builder
p2 = Path('inject_nav.py')
s2 = p2.read_text(encoding='utf-8')
old_btn = """            '  <div class="side-sep"></div>\\n'
            '  <div class="side-foot">\\n'
            '    <button class="collapse-btn" id="pvnp-collapse" title="Collapse or expand navigation">\u27e8</button>\\n'
            '    <span class="pvnp-status-pill open">P ?= NP: OPEN</span>\\n'
            '  </div>\\n'"""
new_btn = """            '  <div class="side-sep"></div>\\n'
            '  <div class="side-foot">\\n'
            '    <span class="pvnp-status-pill open">P ?= NP: OPEN</span>\\n'
            '  </div>\\n'"""
if old_btn in s2:
    s2 = s2.replace(old_btn, new_btn)
    changed.append('injector: collapse-btn removed')
p2.write_text(s2, encoding='utf-8')
print('injector:', changed)

# 3. strip the collapse-btn from the THREE master maps' existing sidebars (idempotent re-inject handles it too)
for f in ('literature_graph.html', 'p_np_venn.html', 'proto_instrument.html'):
    pf = Path(f)
    sf = pf.read_text(encoding='utf-8')
    old_line = '    <button class="collapse-btn" id="pvnp-collapse" title="Collapse or expand navigation">\u27e8</button>\n'
    if old_line in sf:
        sf = sf.replace(old_line, '')
        pf.write_text(sf, encoding='utf-8')
        changed.append(f + ': btn stripped')
print('maps:', changed)
