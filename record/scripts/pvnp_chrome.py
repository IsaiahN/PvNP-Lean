# -*- coding: utf-8 -*-
"""pvnp_chrome.py - the shared chrome injector for the GENERATED pages: the banner +
hamburger + backdrop + canonical sidebar + the toggle JS + the dark content styling.
Idempotent: pages that already carry the sidebar are skipped (the hand pages)."""
import os
import re

_DIR = os.path.dirname(os.path.abspath(__file__))

def _read(name):
    return open(os.path.join(_DIR, name), encoding="utf-8").read()

_BANNER = _read("_chrome_banner.html")
_HAMBURGER = _read("_chrome_hamburger.html")
_BACKDROP = _read("_chrome_backdrop.html")
_NAV = _read("_nav_tmp.html")
_TOGGLE = _read("_chrome_toggle.html")

_DARK_STYLE = """<style>
body { background: var(--bg-primary, #0f1117); color: var(--text-secondary, #9aa0b0); font-family: var(--font-sans, 'Inter', -apple-system, 'Segoe UI', sans-serif); margin: 0; max-width: none; padding: 0; }
input { padding: 4px 8px; width: 320px; margin: 0.5em 0; background: #0f172a; color: #e5e7eb; border: 1px solid #334155; border-radius: 4px; }
.note { background: rgba(234, 179, 8, 0.08); border-left: 3px solid #eab308; padding: 8px 14px; margin: 12px 0; color: #fde68a; }
.hero { background: #04150a; padding: 16px 20px; border: 2px solid #16a34a; color: #bbf7d0; }
.verbatim { background: rgba(74, 222, 128, 0.08); border-left: 3px solid #4ade80; padding: 12px 16px; margin: 12px 0; color: #bbf7d0; font-style: italic; }
</style>"""

CIRCLE_PASS = [
    ("No P vs NP claim. Circle.", "No P vs NP claim."),
    ("NO P VS NP CLAIM. Circle.", "NO P VS NP CLAIM."),
    ("No P=NP or P!=NP claim. Circle.", "No P=NP or P!=NP claim."),
    ("NO P=NP OR P!=NP CLAIM. Circle.", "NO P=NP OR P!=NP CLAIM."),
    ("No P/NP claim. Circle.", "No P/NP claim."),
    (" Circle.", ""),
    ("Circle.", ""),
]

def inject(html):
    if "pvnp-sidebar" in html:
        return html  # the hand pages already carry the chrome
    # the local-path scrub at render time (the record file stays verbatim; the public
    # layer carries no machine-local paths - the GitHub repo is the only reference).
    # whitespace-tolerant: the verbatim run text sometimes line-breaks inside a path.
    html = re.sub(r'(?is)[A-Za-z]:\s*\\+\s*Users\s*\\+\s*Admin\s*\\+\s*Desktop\s*\\+\s*[A-Za-z0-9_\-\.]+(?:\s*\\+\s*[A-Za-z0-9_\-\.]+)*', 'the workspace', html)
    html = re.sub(r'(?i)Desktop\s*[/\\]+\s*(decode|figures|riemann-archive|PvNP-Lean)', 'the workspace', html)
    # the Circle. sign-off retired at render time (the record file stays verbatim)
    for a, b in CIRCLE_PASS:
        html = html.replace(a, b)
    # the Fig citations -> the figures text (every generated page's citations resolve)
    if "figlink" not in html:
        FIG_URL = "https://github.com/IsaiahN/tether/blob/general-agent/docs/01-FOUNDATIONS/03-FIGURES_TEXT.md"
        parts = re.split(r"(<a\b[^>]*>.*?</a>)", html, flags=re.S)
        for i, seg in enumerate(parts):
            if seg.startswith("<a"):
                continue
            parts[i] = re.sub(r"\b(Fig(?:ure)?\s+\d+)\b",
                              '<a href="' + FIG_URL + '" target="_blank" rel="noopener" class="figlink">\\1</a>', seg)
        html = "".join(parts)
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
    html = html.replace("<body>", "<body>\n" + _BANNER + "\n" + _HAMBURGER + "\n" + _BACKDROP + "\n" + _NAV + '\n<main class="pvnp-doc">' + "<!-- pvnp-doc-wrap -->", 1)  # pvnp-doc-wrap
    # the toggle JS before </body>
    html = html.replace("</body>", "</main><script>" + _TOGGLE + "</script>\n</body>", 1)
    return html

def _replace_first_style(html):
    i = html.find("<style>")
    j = html.find("</style>", i)
    if i < 0 or j < 0:
        return html
    return html[:i] + _DARK_STYLE + html[j + len("</style>"):]
