# -*- coding: utf-8 -*-
"""gen_fulllog.py — renders the COMPLETE stamped record (all 834 runs, verbatim,

with their timestamps) as the work's chronological log page. Filterable. The
transcript-of-record: not the last 60 — everything."""

def NORM(s):
    # em-dash/en-dash normalization at render time (the local convention: plain hyphens)
    return s.replace('\u2014', '-').replace('\u2013', '-').replace('&#8212;', '-').replace('&mdash;', '-')

import pvnp_chrome as _pvnp_chrome
_NORM_prev = NORM
def NORM(s):
    return _pvnp_chrome.inject(_NORM_prev(s))
import sys, re, os, datetime, html
sys.stdout.reconfigure(encoding="utf-8")

ROOT = r"C:\Users\Admin\Desktop\decode\PvNP-Lean"
RECORD = os.path.join(ROOT, "record", "TETHER_VPVNP_TRANSFER_RECORD.md")
DOCS = os.path.join(ROOT, "docs")

# parse the record: every RUN stamp line + everything until the next stamp (the full verbatim body)
runs = []  # (num, headline, [body lines])
cur = None
for l in open(RECORD, encoding="utf-8", errors="replace"):
    m = re.match(r"^RUN (\d+[a-z]?)\s*-?\s*(.{0,130})", l.strip())
    if m:
        if cur:
            runs.append(cur)
        cur = (m.group(1), m.group(2).strip(), [])
    elif cur is not None:
        cur[2].append(l.rstrip())
if cur:
    runs.append(cur)

def esc(s):
    return html.escape(s, quote=False)

body_parts = []
body_parts.append("""<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>The Full Log — every stamped run of the work, verbatim</title>
<style>
body { font-family: Georgia, serif; max-width: 1000px; margin: 2em auto; padding: 0 1em; line-height: 1.45; color: #222; }
h1 { border-bottom: 2px solid #333; }
input { padding: 6px 10px; width: 420px; margin: 0.6em 0; font-size: 1em; }
.run { border-left: 3px solid #14532d; padding: 8px 14px; margin: 1em 0; background: #fafafa; }
.run h3 { margin: 0 0 6px 0; color: #14532d; font-size: 1.02em; }
.run .stamp { color: #6b7280; font-size: 0.85em; }
.run pre { white-space: pre-wrap; word-wrap: break-word; font-family: Georgia, serif; font-size: 0.93em; margin: 6px 0 0 0; }
.hidden { display: none; }
.note { background: #fef9c3; padding: 8px 12px; border-left: 4px solid #eab308; }
</style></head><body>
<h1>The Full Log — every stamped run of the work, verbatim</h1>
<p><i>The complete chronological transcript-of-record: every RUN stamp in
record/TETHER_VPVNP_TRANSFER_RECORD.md, rendered verbatim with its full body — the exact
timestamps and logging that went into the instrument's certification. This page is
GENERATED from the record file on every sync (never hand-edited). The raw .md is
<a href="../record/TETHER_VPVNP_TRANSFER_RECORD.md">here</a>.</i></p>
<input id="f" placeholder="filter by run number, keyword, or date..." onkeyup="filt()" style="width:100%">
<p><span id="count"></span></p>
""")

count = 0
for num, headline, bodylines in runs:
    count += 1
    txt = esc("\n".join(bodylines).strip())
    if not txt:
        txt = "(the stamp's full body is in the record file)"
    blob = esc(num + " " + headline).lower()
    body_parts.append('<div class="run" data-n="' + blob + '"><h3>RUN ' + esc(num)
                      + ' — ' + esc(headline) + '</h3><pre>' + txt + "</pre></div>")

body_parts.append("""<script>
const total = document.querySelectorAll('.run').length;
document.getElementById('count').textContent = total + ' stamped runs rendered';
function filt(){
  const f = document.getElementById('f').value.toLowerCase();
  let vis = 0;
  document.querySelectorAll('.run').forEach(d => {
    const show = d.dataset.n.includes(f);
    d.classList.toggle('hidden', !show);
    if (show) vis++;
  });
  document.getElementById('count').textContent = vis + ' of ' + total + ' runs shown';
}
</script>
<p><a href="STATE_OF_THE_INSTRUMENT.html">&#8592; the instrument's state</a> ·
<a href="../record/TETHER_VPVNP_TRANSFER_RECORD.md">the raw record file</a></p>
</body></html>""")

out = os.path.join(DOCS, "fulllog.html")
open(out, "w", encoding="utf-8").write(NORM("\n".join(body_parts)))
print("fulllog.html generated:", count, "runs, verbatim")
