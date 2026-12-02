import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# ---------- 1. inject_nav.py: the banner into the shared sidebar() ----------
p = Path('inject_nav.py')
s = p.read_text(encoding='utf-8')

old_ret = """    return ('<button class="pvnp-hamburger" id="pvnp-hamburger" aria-label="Toggle navigation">\u2630</button>\\n'"""
banner = """    banner = ('<div class="pvnp-banner" id="pvnp-banner">\\n'
              '  <span class="q">P = NP ?</span>\\n'
              '  <span class="a">OPEN - ACTIVELY WORKED</span>\\n'
              '  <span class="spill closed">CLOSED: RUNGS 1-5 + n=8 CEILING</span>\\n'
              '  <span class="spill data">CLOSED: n=10 COLLAPSE (MIN DNF 13)</span>\\n'
              '  <span class="spill progress">CURRENT: S=12 WITNESS ASSEMBLY</span>\\n'
              '  <span class="note">no proof exists in either direction in this repository - every closed row links its machine-checked proof</span>\\n'
              '</div>\\n')
"""
assert old_ret in s, 'return anchor'
s = s.replace(old_ret, banner + "    return ('" + old_ret.split("return ('")[1])
p.write_text(s, encoding='utf-8')
print('inject_nav: banner added to sidebar()')

# ---------- 2. make_hub.py: drop the in-flow banner (the fixed one covers it) + restore the grid close ----------
p2 = Path('make_hub.py')
s2 = p2.read_text(encoding='utf-8')
i = s2.find('    <div class="status-banner">')
j = s2.find('    </div>', i)
assert i != -1 and j != -1, 'banner block'
s2 = s2[:i] + s2[j + len('    </div>\n'):]
# the grid's closing div was dropped by the earlier reorder - restore it before the footer
old_f = "    <footer>"
assert old_f in s2 and '</a>\n\n    <footer>' in s2, 'footer anchor'
s2 = s2.replace('</a>\n\n    <footer>', '</a>\n\n    </div>\n\n    <footer>', 1)
p2.write_text(s2, encoding='utf-8')
print('make_hub: in-flow banner removed, grid close restored')

# ---------- 3. pvnp.css: the banner styles + the hub grid/width + the mobile-drawer fixes ----------
p3 = Path('pvnp.css')
s3 = p3.read_text(encoding='utf-8')

# 3a. the hub grid -> 4 wide with the responsive fallbacks
old_g = """  display: grid; grid-template-columns: repeat(auto-fill, minmax(280px, 1fr)); gap: 14px;"""
new_g = """  display: grid; grid-template-columns: repeat(4, 1fr); gap: 14px;"""
assert old_g in s3
s3 = s3.replace(old_g, new_g)

# 3b. the hub width: at least 85 percent of the viewport minus the sidebar
old_w = ".pvnp-hub .hub-inner { max-width: 980px; margin: 0 auto; }"
new_w = """.pvnp-hub .hub-inner {
  width: calc(85vw - var(--pvnp-nav-w, 240px)); max-width: none; margin: 0 auto;
}
html.pvnp-collapsed .pvnp-hub .hub-inner { width: calc(85vw - var(--pvnp-nav-w-c, 56px)); }"""
assert old_w in s3
s3 = s3.replace(old_w, new_w)

# 3c. the body clearance for the fixed banner (desktop; the mobile block already has 58px)
old_p = """html.pvnp-page body {
  padding-left: calc(var(--pvnp-nav-w) + 24px) !important;"""
new_p = """html.pvnp-page body {
  padding-left: calc(var(--pvnp-nav-w) + 24px) !important;
  padding-top: 58px !important;"""
assert old_p in s3
s3 = s3.replace(old_p, new_p)

# 3d. the banner styles + the drawer fixes, appended
s3 += """

/* \u2500\u2500 Fixed status banner (injected on every page) \u2500\u2500 */
.pvnp-banner {
  position: fixed; top: 0; left: var(--pvnp-nav-w, 240px); right: 0; z-index: 260;
  display: flex; align-items: center; gap: 10px; flex-wrap: wrap;
  min-height: 44px; padding: 6px 18px;
  background: var(--bg-secondary); border-bottom: 1px solid var(--border);
  font-family: var(--font-sans); font-size: 0.7rem;
}
html.pvnp-collapsed .pvnp-banner { left: var(--pvnp-nav-w-c, 56px); }
.pvnp-banner .q { font-weight: 800; letter-spacing: 0.04em; color: var(--text-primary); white-space: nowrap; }
.pvnp-banner .a { font-weight: 700; letter-spacing: 0.04em; color: var(--accent); white-space: nowrap; }
.pvnp-banner .spill {
  font-size: 0.6rem; font-weight: 700; letter-spacing: 0.05em; text-transform: uppercase;
  padding: 3px 10px; border-radius: 100px; white-space: nowrap;
}
.pvnp-banner .spill.closed { background: var(--green-bg); color: var(--green); border: 1px solid rgba(74, 222, 128, 0.25); }
.pvnp-banner .spill.data { background: var(--blue-bg); color: var(--blue); border: 1px solid rgba(96, 165, 250, 0.25); }
.pvnp-banner .spill.progress { background: var(--accent-subtle); color: var(--accent); border: 1px solid var(--accent-border); }
.pvnp-banner .note { margin-left: auto; color: var(--text-muted); font-size: 0.66rem; }

/* the hub grid's responsive fallbacks */
@media (max-width: 1100px) { .pvnp-hub .grid { grid-template-columns: repeat(2, 1fr); } }
@media (max-width: 640px) { .pvnp-hub .grid { grid-template-columns: 1fr; } }
@media (max-width: 900px) { .pvnp-hub .hub-inner { width: 92vw; } }

/* the mobile drawer: full-height, scrollable, and the hamburger stays clickable above it */
@media (max-width: 900px) {
  .pvnp-sidebar {
    top: 0; height: 100dvh; overflow-y: auto; -webkit-overflow-scrolling: touch;
    z-index: 335;
  }
  .pvnp-hamburger { z-index: 340; }
  .pvnp-banner { left: 0; padding-left: 58px; overflow-x: auto; flex-wrap: nowrap; }
  .pvnp-banner .note { display: none; }
}
"""
p3.write_text(s3, encoding='utf-8')
print('pvnp.css: banner styles + hub 4-wide + width + drawer fixes')
