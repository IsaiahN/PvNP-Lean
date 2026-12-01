"""Inject the responsive left-sidebar navigation into the master HTML pages (idempotent:
an existing pvnp-topnav block is REPLACED). Also scrubs the Riemann-hypothesis ledger row
from the REPO copy of literature_graph.html (the master keeps its history)."""
from pathlib import Path

def sidebar(active):
    links = [
        ('index.html', 'Hub', '◈'),
        ('literature_graph.html', 'Literature Graph', '▤'),
        ('p_np_venn.html', 'Venn', '◍'),
        ('proto_instrument.html', 'Proto Instrument', '◔'),
        ('record.html', 'Record', '≡'),
        ('census.html', 'Census', '▦'),
        ('receipts.html', 'Receipts', '✓'),
        ('truth_table.html', 'Truth Table', '⊞'),
        ('reversers.html', 'Reversers', '⇄'),
        ('why.html', 'Why', '✦'),
    ]
    rows = []
    for href, label, ico in links:
        cls = 'navlink active' if href == active else 'navlink'
        rows.append(f'  <a class="{cls}" href="{href}"><span class="ico">{ico}</span><span class="label">{label}</span></a>')
    return ('<button class="pvnp-hamburger" id="pvnp-hamburger" aria-label="Toggle navigation">☰</button>\n'
            '<div class="pvnp-sidebar-backdrop" id="pvnp-backdrop"></div>\n'
            '<nav class="pvnp-sidebar" id="pvnp-sidebar">\n'
            '  <a class="brand" href="index.html"><span class="brand-mark">Π?</span><span class="label">PvNP Lean</span></a>\n'
            + '\n'.join(rows) + '\n'
            '  <div class="side-sep"></div>\n'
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

inject('literature_graph.html', 'literature_graph.html')
inject('p_np_venn.html', 'p_np_venn.html')
inject('proto_instrument.html', 'proto_instrument.html')

# ---------- the RH row scrub in the REPO copy only (docs/ now) ----------
repo = Path(r'PvNP-Lean\docs\literature_graph.html')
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
