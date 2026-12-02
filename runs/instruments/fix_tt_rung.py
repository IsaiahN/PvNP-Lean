import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# ---------- 1. make_hub: the truth-table via the converter's md-render (the real tables) ----------
p = Path('make_hub.py')
s = p.read_text(encoding='utf-8')

old_import = "from convert_docs import nav, TEMPLATE"
new_import = "from convert_docs import nav, TEMPLATE, md_to_html"
assert old_import in s
s = s.replace(old_import, new_import)

old_intro = """<p>The fixed-n ladder terminates: past the minimum DNF size for SAT_n every point set is
correctly classified, so each fixed n ends in COLLAPSE. The ladder is a measurement window,
not an ascent.</p>
<h2>The measured table</h2>
\"\"\"

body = intro + '<pre style="white-space:pre-wrap">' + tt.replace('<', '&lt;') + '</pre>'"""
new_intro = """\"\"\"

body = intro + md_to_html(tt)"""
assert old_intro in s, 'intro anchor'
s = s.replace(old_intro, new_intro)
p.write_text(s, encoding='utf-8')
print('make_hub: the truth-table rendered via md_to_html')

# ---------- 2. the rung-panel: the field-divs -> a real table ----------
p2 = Path('problem_space_graph.html')
s2 = p2.read_text(encoding='utf-8')

old_row = """ var row=(k,v)=>{var d=s2('div','f','');d.appendChild(s2('b','',k));d.appendChild(s2('span','',v));w.appendChild(d);};"""
new_row = """ var tbl=s2('table','rungtable','');w.appendChild(tbl);
 var row=(k,v)=>{var tr=s2('tr','','');tr.appendChild(s2('th','',k));tr.appendChild(s2('td','',v));tbl.appendChild(tr);};"""
assert old_row in s2, 'row anchor'
s2 = s2.replace(old_row, new_row)

css = """
/* the rung-detail's field-table */
.rungtable { width: 100%; border-collapse: collapse; margin: 10px 0 16px; }
.rungtable th {
  width: 190px; text-align: left; vertical-align: top; padding: 8px 14px;
  color: var(--accent, #f0a050); font-size: 0.66rem; font-weight: 700;
  letter-spacing: 0.07em; text-transform: uppercase; border-top: 1px solid rgba(255,255,255,0.08);
}
.rungtable td {
  padding: 8px 14px; border-top: 1px solid rgba(255,255,255,0.08);
  color: #e8eaed; font-size: 0.88rem;
}
.rungtable tr:hover td { background: rgba(255,255,255,0.03); }
"""
if '.rungtable' not in s2:
    i = s2.find('</style>')
    s2 = s2[:i] + css + s2[i:]
p2.write_text(s2, encoding='utf-8')
print('rung-panel: the field-table restructured')
