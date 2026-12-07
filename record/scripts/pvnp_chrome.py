# -*- coding: utf-8 -*-
"""pvnp_chrome.py - the shared chrome injector for the GENERATED pages: the banner +
hamburger + backdrop + canonical sidebar + the toggle JS + the dark content styling.
Idempotent: pages that already carry the sidebar are skipped (the hand pages)."""
import os

_DIR = os.path.dirname(os.path.abspath(__file__))

def _read(name):
    return open(os.path.join(_DIR, name), encoding="utf-8").read()

_BANNER = _read("_chrome_banner.html")
_HAMBURGER = _read("_chrome_hamburger.html")
_BACKDROP = _read("_chrome_backdrop.html")
_NAV = _read("_nav_tmp.html")
_TOGGLE = _read("_chrome_toggle.html")

_DARK_STYLE = """<style>
body { background: #0b0f17; color: #e5e7eb; font-family: Inter, 'Segoe UI', Georgia, serif; max-width: 960px; margin: 2em auto; padding: 0 1.2em; line-height: 1.55; }
h1 { border-bottom: 2px solid #334155; color: #f9fafb; }
h2 { margin-top: 1.6em; color: #4ade80; }
code { background: #1e293b; color: #93c5fd; padding: 1px 4px; border-radius: 3px; font-size: 0.95em; }
table { border-collapse: collapse; width: 100%; margin: 1em 0; }
td, th { border: 1px solid #334155; padding: 3px 7px; text-align: left; font-size: 0.93em; vertical-align: top; color: #cbd5e1; }
th { background: #1e293b; color: #e5e7eb; }
input { padding: 4px 8px; width: 320px; margin: 0.5em 0; background: #0f172a; color: #e5e7eb; border: 1px solid #334155; border-radius: 4px; }
.note { background: #271a03; padding: 8px 12px; border-left: 4px solid #eab308; color: #fde68a; }
.hero { background: #04150a; padding: 16px 20px; border: 2px solid #16a34a; font-size: 1.1em; color: #bbf7d0; }
.verbatim { background: #04150a; padding: 12px 16px; border-left: 4px solid #16a34a; color: #bbf7d0; font-style: italic; }
h3 { color: #4ade80; }
.payload { background: #04150a; padding: 14px 18px; border: 2px solid #16a34a; font-size: 1.05em; color: #bbf7d0; }
.reverse { color: #94a3b8; }

a { color: #7dd3fc; }
i { color: #94a3b8; }
</style>"""

def inject(html):
    if "pvnp-sidebar" in html:
        return html  # the hand pages already carry the chrome
    # the dark content style replaces the legacy light style block
    if "Georgia, serif" in html and "<style>" in html:
        html = _replace_first_style(html)
    # the stylesheet + fonts
    if "assets/pvnp.css" not in html:
        html = html.replace("</head>",
            '<link rel="preconnect" href="https://fonts.googleapis.com">\n'
            '<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>\n'
            '<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;600&display=swap" rel="stylesheet">\n'
            '<link rel="stylesheet" href="assets/pvnp.css">\n</head>', 1)
    # the chrome after <body>
    html = html.replace("<body>", "<body>\n" + _BANNER + "\n" + _HAMBURGER + "\n" + _BACKDROP + "\n" + _NAV, 1)
    # the toggle JS before </body>
    html = html.replace("</body>", "<script>" + _TOGGLE + "</script>\n</body>", 1)
    return html

def _replace_first_style(html):
    i = html.find("<style>")
    j = html.find("</style>", i)
    if i < 0 or j < 0:
        return html
    return html[:i] + _DARK_STYLE + html[j + len("</style>"):]
