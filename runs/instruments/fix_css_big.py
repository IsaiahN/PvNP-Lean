import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('pvnp.css')
s = p.read_text(encoding='utf-8')

# ---- 1. the width-standardization: one formula everywhere (the hub's 85vw + 10% = 93.5vw) ----
old_doc = """.pvnp-doc {
  max-width: 95%;
  margin: 26px auto 60px;
  padding: 0 22px;"""
new_doc = """.pvnp-doc {
  width: calc(93.5vw - var(--pvnp-nav-w, 240px));
  max-width: none;
  margin: 26px auto 60px;
  padding: 0 24px;"""
assert old_doc in s, 'doc container'
s = s.replace(old_doc, new_doc)

old_h = """.pvnp-hub .hub-inner {
  width: calc(85vw - var(--pvnp-nav-w, 240px)); max-width: none; margin: 0 auto;
}"""
new_h = """.pvnp-hub .hub-inner {
  width: calc(93.5vw - var(--pvnp-nav-w, 240px)); max-width: none; margin: 0 auto;
}"""
assert old_h in s, 'hub inner'
s = s.replace(old_h, new_h)
# the collapsed-variants follow the same formula
s = s.replace('html.pvnp-collapsed .pvnp-hub .hub-inner { width: calc(85vw - var(--pvnp-nav-w-c, 56px)); }',
              'html.pvnp-collapsed .pvnp-hub .hub-inner { width: calc(93.5vw - var(--pvnp-nav-w-c, 56px)); }')
s += ('\nhtml.pvnp-collapsed .pvnp-doc { width: calc(93.5vw - var(--pvnp-nav-w-c, 56px)); }\n'
      '@media (max-width: 900px) { .pvnp-doc { width: 92vw; } }\n')

# ---- 2. the uniform h1 + the rule underneath ----
s += """
/* -- the uniform page-headers: the same size, the rule underneath -- */
.pvnp-doc h1, .pvnp-hub h1, .pvnp-page h1 {
  font-size: 1.8rem !important; letter-spacing: -0.01em;
  border-bottom: 1px solid var(--border); padding-bottom: 12px; margin-bottom: 18px;
}
"""

# ---- 3. the doc-pages' formatting upgrade (the record's deliniation/code/formulas) ----
s += """
/* -- the doc-pages' section-deliniation + code/formula highlighting -- */
.pvnp-doc h2 {
  border-top: 1px solid var(--border); padding-top: 22px; margin-top: 34px;
  font-size: 1.25rem;
}
.pvnp-doc h2:first-of-type { border-top: none; padding-top: 0; }
.pvnp-doc h3 { font-size: 1.02rem; color: var(--accent); }
.pvnp-doc code {
  font-family: var(--font-mono); font-size: 0.82em;
  background: var(--bg-tertiary); border: 1px solid var(--border);
  padding: 1px 5px; border-radius: 4px; color: var(--text-primary);
}
.pvnp-doc pre {
  background: var(--editor-bg); border: 1px solid var(--border); border-radius: var(--radius-sm);
  padding: 12px 14px; overflow-x: auto; font-family: var(--font-mono); font-size: 0.78rem;
}
.pvnp-doc pre code { background: none; border: none; padding: 0; }
.pvnp-doc strong { color: var(--text-primary); }
.pvnp-doc blockquote {
  border-left: 3px solid var(--accent); background: var(--accent-subtle);
  padding: 8px 14px; color: var(--text-primary); margin: 12px 0;
}
"""
p.write_text(s, encoding='utf-8')
print('pvnp.css: widths + h1 + doc-format done')
