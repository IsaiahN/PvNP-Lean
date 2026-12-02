from pathlib import Path

# 1. the make_hub's status-banner: the pills + the honest static line
p = Path('make_hub.py')
s = p.read_text(encoding='utf-8')
old = """    <div class="status-banner">
      <span class="q">P = NP ?</span>
      <span class="a">OPEN - actively worked</span>
      <span style="color:var(--text-muted);font-size:0.78rem">no proof exists in either direction in this repository; rungs 1-3 of the ladder are kernel-closed; rung 4 is in progress</span>
    </div>"""
new = """    <div class="status-banner">
      <span class="q">P = NP ?</span>
      <span class="a">OPEN - actively worked</span>
      <span class="spill closed">CLOSED: RUNGS 1-5 + n=8 CEILING</span>
      <span class="spill data">CLOSED: n=10 COLLAPSE (MIN DNF 13)</span>
      <span class="spill progress">CURRENT: S=12 WITNESS ASSEMBLY</span>
      <span style="color:var(--text-muted);font-size:0.78rem;flex-basis:100%">no proof exists in either direction in this repository - every closed row links its machine-checked proof; the open rows are priced, not assumed</span>
    </div>"""
assert old in s, 'banner anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('banner pills added')

# 2. the pvnp.css: the spill-pill styles
p2 = Path('pvnp.css')
s2 = p2.read_text(encoding='utf-8')
if '.spill' not in s2:
    s2 += """
/* the status-banner's status pills */
.pvnp-hub .spill {
  font-size: 0.6rem; font-weight: 700; letter-spacing: 0.05em; text-transform: uppercase;
  padding: 3px 10px; border-radius: 100px; white-space: nowrap;
}
.pvnp-hub .spill.closed { background: var(--green-bg); color: var(--green); border: 1px solid rgba(74, 222, 128, 0.25); }
.pvnp-hub .spill.data { background: var(--blue-bg); color: var(--blue); border: 1px solid rgba(96, 165, 250, 0.25); }
.pvnp-hub .spill.progress { background: var(--accent-subtle); color: var(--accent); border: 1px solid var(--accent-border); }
"""
    p2.write_text(s2, encoding='utf-8')
    print('spill styles added')
