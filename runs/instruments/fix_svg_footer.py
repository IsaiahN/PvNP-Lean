from pathlib import Path
import re

svg_p = Path('problem_space_graph.svg')
svg = svg_p.read_text(encoding='utf-8')

i = svg.find('IMPORTS: all closes')
start = svg.rfind('<text', 0, i)
end = svg.find('</text>', i) + len('</text>')
elem = svg[start:end]
m = re.search(r'>(.*)</text>', elem, re.S)
content = m.group(1)

# archive the full accumulated trail (nothing lost)
Path('svg_footer_archive.txt').write_text(
    "# THE SVG FOOTER TRAIL (archived run 189 before bounding; the element had grown to\n"
    "# 22,292 chars / 104,202 rendered px - the standing 320/0 validation was run-18's\n"
    "# measurement, carried forward unmeasured; the fix keeps the element, bounds the text,\n"
    "# archives the trail; the full run-history lives in TETHER_VPVNP_TRANSFER_RECORD.md)\n\n" + content,
    encoding='utf-8')
print('trail archived:', len(content), 'chars')

new_text = ('IMPORTS: all closes = NO unconditional NP-verifiable A; only conditional A under NP subset of NC1 '
            '(Lemma 27); no SAT-A, no receipt, no crossing. LADDER: rungs 1-3 PROVEN (kernel; A5 vs 2-term, A6 '
            'vs 3-term; the M=1 dual measure); rung 4 next; the top rung frontier-priced. '
            'Fig 2 :31: receipts cover arrangement only. HAND-OFF: effect sentence + name + source + '
            'prediction BEFORE searching; none of this solves P vs NP.')
print('new footer chars:', len(new_text), '~rendered px:', round(len(new_text) * 4.67))

new_elem = elem[:len('<text')] + elem[elem.index('>', start if False else 0)+1-1:][:0] + ''  # noop guard
# rebuild: keep the element's attributes, replace only the content
open_tag_end = elem.index('>') + 1
new_elem = elem[:open_tag_end] + new_text + '</text>'
svg2 = svg[:start] + new_elem + svg[end:]
svg_p.write_text(svg2, encoding='utf-8')
print('footer bounded')
