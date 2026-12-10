"""Inject the responsive left-sidebar navigation into the master HTML pages (idempotent:
an existing pvnp-topnav block is REPLACED). Also scrubs the Riemann-hypothesis ledger row
from the REPO copy of problem_space_graph.html (the master keeps its history)."""
from pathlib import Path

def sidebar(active):
    links = [
        ('index.html', 'Hub', '◈'),
        ('why.html', 'Why', '✦'),
        ('problem_space_graph.html', 'Problem Space Graph', '▤'),
        ('p_np_venn.html', 'Venn', '◍'),
        ('proto_instrument.html', 'Proto Instrument', '◔'),
        ('record.html', 'Record', '≡'),
        ('census.html', 'Census', '▦'),
        ('receipts.html', 'Receipts', '✓'),
        ('truth_table.html', 'Truth Table', '⊞'),
        ('reversers.html', 'Reversers', '⇄'),
    ]
    rows = []
    for href, label, ico in links:
        cls = 'navlink active' if href == active else 'navlink'
        rows.append(f'  <a class="{cls}" href="{href}"><span class="ico">{ico}</span><span class="label">{label}</span></a>')
    banner = ('<div class="pvnp-banner" id="pvnp-banner">\n'
              '  <span class="q">P = NP ?</span>\n'
              '  <span class="a">OPEN - ACTIVELY WORKED</span>\n'
              '  <span class="spill closed">CLOSED: RUNGS 1-5 + n=8 CEILING</span>\n'
              '  <span class="spill data">CLOSED: n=10 COLLAPSE (MIN DNF 13)</span>\n'
              '  <span class="spill progress">CURRENT: S=12 WITNESS ASSEMBLY</span>\n'
              '  <span class="note">no proof exists in either direction in this repository - every closed row links its machine-checked proof</span>\n'
              '</div>\n')
    return (banner
            + '<button class="pvnp-hamburger" id="pvnp-hamburger" aria-label="Toggle navigation">☰</button>\n'
            '<div class="pvnp-sidebar-backdrop" id="pvnp-backdrop"></div>\n'
            '<nav class="pvnp-sidebar" id="pvnp-sidebar">\n'
            '  <a class="brand" href="index.html"><span class="brand-mark">Π?</span><span class="label">PvNP Lean</span></a>\n'
            + '\n'.join(rows) + '\n'
            '  <div class="side-sep"></div>\n'
            '  <div class="rail-link-title">GitHub</div>\n'
            '  <a class="rail-link" href="https://github.com/IsaiahN/PvNP-Lean" target="_blank" rel="noopener"><svg width="13" height="13" viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0016 8c0-4.42-3.58-8-8-8z"/></svg> Repository \u2197</a>\n'
            '  <a class="rail-link" href="https://github.com/IsaiahN/PvNP-Lean/issues" target="_blank" rel="noopener"><svg width="13" height="13" viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0016 8c0-4.42-3.58-8-8-8z"/></svg> Issues \u2197</a>\n'
            '  <a class="rail-link" href="https://github.com/IsaiahN/PvNP-Lean/discussions" target="_blank" rel="noopener"><svg width="13" height="13" viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0016 8c0-4.42-3.58-8-8-8z"/></svg> Discussions \u2197</a>\n'
            '  <a class="rail-link" href="https://github.com/IsaiahN/PvNP-Lean#readme" target="_blank" rel="noopener"><svg width="13" height="13" viewBox="0 0 16 16" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0016 8c0-4.42-3.58-8-8-8z"/></svg> About and method \u2197</a>\n'
            '  <div class="side-foot">\n'
            '    <span class="pvnp-status-pill open">P ?= NP: OPEN</span>\n'
            '  </div>\n'
            '</nav>\n'
            '<script>\n'
            '(function () {\n'
            "  var root = document.documentElement;\n"
            "  root.classList.add('pvnp-page');\n"
            "  try { if (localStorage.getItem('pvnp-nav') === 'c') root.classList.add('pvnp-collapsed'); } catch (e) {}\n"
            "  var col = document.getElementById('pvnp-collapse');\n"
            "  if (col) col.addEventListener('click', function () {\n"
            "    root.classList.toggle('pvnp-collapsed');\n"
            "    try { localStorage.setItem('pvnp-nav', root.classList.contains('pvnp-collapsed') ? 'c' : 'x'); } catch (e) {}\n"
            "  });\n"
            "  var hb = document.getElementById('pvnp-hamburger');\n"
            "  var bd = document.getElementById('pvnp-backdrop');\n"
            "  if (hb) hb.addEventListener('click', function () { document.body.classList.toggle('pvnp-nav-open'); });\n"
            "  if (bd) bd.addEventListener('click', function () { document.body.classList.remove('pvnp-nav-open'); });\n"
            '})();\n'
            '</script>')

def inject(path, active):
    p = Path(path)
    s = p.read_text(encoding='utf-8')
    # strip every existing hamburger+backdrop unit (same reason as the banner dedup below:
    # the refresh branch replaces only the nav, so repeated injections stacked these - 50
    # were found and removed from problem_space_graph, p_np_venn and proto_instrument)
    while 'id="pvnp-hamburger"' in s:
        hb = s.find('<button class="pvnp-hamburger"')
        hb_end = s.find('</button>', hb)
        bd = s.find('id="pvnp-backdrop"', hb_end)
        bd_end = s.find('</div>', bd)
        if hb == -1 or hb_end == -1 or bd == -1 or bd_end == -1:
            break
        s = s[:hb] + s[bd_end + len('</div>'):]
        print('hamburger+backdrop stripped from', path)    # strip every existing banner (the dedup: the banners live OUTSIDE the nav-span, so the
    # nav-replacement alone never removed them and repeated injections stacked them)
    while '<div class="pvnp-banner"' in s:
        i = s.find('<div class="pvnp-banner"')
        j = s.find('</div>', i)
        if j == -1:
            s = s[:i]  # malformed tail
            break
        s = s[:i] + s[j + len('</div>'):]
        print('banner stripped from', path)
    # replace an existing legacy topnav block if present
    start = s.find('<nav class="pvnp-topnav"')
    if start != -1:
        end = s.find('</nav>', start) + len('</nav>')
        s = s[:start] + sidebar(active) + s[end:]
        print('replaced legacy topnav:', path)
    elif 'pvnp-sidebar' in s:
        i2 = s.find('<nav class="pvnp-sidebar"')
        i2e = s.find('</nav>', i2) + len('</nav>')
        s = s[:i2] + sidebar(active) + s[i2e:]
        print('sidebar refreshed:', path)
    else:
        low = s.lower()
        i = low.find('<body')
        block = sidebar(active)
        if i == -1:
            s = block + s
        else:
            j = s.find('>', i) + 1
            s = s[:j] + '\n' + block + s[j:]
        print('injected sidebar:', path, 'active:', active)
    # the stylesheet into head (after the fonts so the tokens win)
    link = '<link rel="stylesheet" href="assets/pvnp.css">\n'
    if 'assets/pvnp.css' not in s:
        if '</head>' in s:
            s = s.replace('</head>', link + '</head>', 1)
        else:
            s = link + s
    p.write_text(s, encoding='utf-8')

inject('problem_space_graph.html', 'problem_space_graph.html')
inject('p_np_venn.html', 'p_np_venn.html')
inject('proto_instrument.html', 'proto_instrument.html')

# ---------- the RH row scrub in the REPO copy only (docs/ now) ----------
repo = Path(r'PvNP-Lean\docs\problem_space_graph.html')
if repo.exists():
    s = repo.read_text(encoding='utf-8')
    key = '["Analytic number theory / Riemann hypothesis closure'
    i = s.find(key)
    if i != -1:
        line_start = s.rfind('\n', 0, i) + 1
        j = s.find('],', i)
        s = s[:line_start] + s[j + 3:]
        repo.write_text(s, encoding='utf-8')
        print('RH ledger row scrubbed from the repo copy (docs/)')
    else:
        print('RH row not present in the repo copy')
else:
    print('repo docs copy not present yet')
