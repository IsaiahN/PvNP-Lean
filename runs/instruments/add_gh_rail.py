from pathlib import Path

# 1. pvnp.css: the rail-link styles (lifted from the pathfinder's rail-links)
p = Path('pvnp.css')
s = p.read_text(encoding='utf-8')
if 'rail-link-title' not in s:
    s += """
/* ── Sidebar GitHub rail-links (the pathfinder rail-link style) ── */
.pvnp-sidebar .rail-link-title {
  font-size: 0.65rem; font-weight: 700; letter-spacing: 0.08em; text-transform: uppercase;
  color: var(--text-muted); padding: 6px 10px 4px;
}
.pvnp-sidebar .rail-link {
  display: flex; align-items: center; gap: 8px; padding: 5px 10px;
  color: var(--text-secondary); font-size: 0.76rem; text-decoration: none;
  border-radius: var(--radius-sm); white-space: nowrap;
}
.pvnp-sidebar .rail-link svg { width: 13px; height: 13px; fill: currentColor; flex: 0 0 auto; }
.pvnp-sidebar .rail-link:hover { color: var(--accent); background: var(--bg-hover); text-decoration: none; }
html.pvnp-collapsed .pvnp-sidebar .rail-link,
html.pvnp-collapsed .pvnp-sidebar .rail-link-title { display: none; }
"""
    p.write_text(s, encoding='utf-8')
    print('css rail-links added')
else:
    print('css already has rail-links')

# 2. inject_nav.py: the GitHub-rail-section after the main links
p2 = Path('inject_nav.py')
s2 = p2.read_text(encoding='utf-8')
old = """  <div class="side-sep"></div>\\n'
            '  <div class="side-foot">\\n'
            '    <span class="pvnp-status-pill open">P ?= NP: OPEN</span>\\n'
            '  </div>\\n'"""
gh = '''<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0016 8c0-4.42-3.58-8-8-8z"/></svg>'''
ghblock = (
    "  <div class=\"side-sep\"></div>\\n'\n"
    "            '  <div class=\"rail-link-title\">GitHub</div>\\n'\n"
    "            '  <a class=\"rail-link\" href=\"https://github.com/IsaiahN/PvNP-Lean\" target=\"_blank\" rel=\"noopener\">" + gh + " Repository \\u2197</a>\\n'\n"
    "            '  <a class=\"rail-link\" href=\"https://github.com/IsaiahN/PvNP-Lean/issues\" target=\"_blank\" rel=\"noopener\">" + gh + " Issues \\u2197</a>\\n'\n"
    "            '  <a class=\"rail-link\" href=\"https://github.com/IsaiahN/PvNP-Lean/discussions\" target=\"_blank\" rel=\"noopener\">" + gh + " Discussions \\u2197</a>\\n'\n"
    "            '  <a class=\"rail-link\" href=\"https://github.com/IsaiahN/PvNP-Lean#readme\" target=\"_blank\" rel=\"noopener\">" + gh + " About and method \\u2197</a>\\n'\n"
    "            '  <div class=\"side-foot\">\\n'\n"
    "            '    <span class=\"pvnp-status-pill open\">P ?= NP: OPEN</span>\\n'\n"
    "            '  </div>\\n'")
if old in s2:
    s2 = s2.replace(old, ghblock)
    p2.write_text(s2, encoding='utf-8')
    print('injector: GitHub rail-section added')
else:
    print('injector anchor not found')
