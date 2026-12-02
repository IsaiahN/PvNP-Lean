from pathlib import Path

# 1. the make_hub's card-order: the Why first, then the green-doc cards (Receipts, Record, Census), then the rest
p = Path('make_hub.py')
s = p.read_text(encoding='utf-8')
# the extract the cards-block and reorder
i0 = s.find('    <div class="grid">')
i1 = s.find('    <footer>', i0)
grid = s[i0:i1]
cards = {}
import re
for m in re.finditer(r'      <a class="card" href="([^"]+)">\n(        <h2>.*?</h2>\n.*?</a>)\n', grid, re.S):
    cards[m.group(1)] = m.group(0)
order = ['why.html', 'receipts.html', 'record.html', 'census.html',
         'literature_graph.html', 'p_np_venn.html', 'proto_instrument.html',
         'truth_table.html', 'reversers.html', 'https://github.com/IsaiahN/PvNP-Lean']
newgrid = '    <div class="grid">\n' + '\n'.join(cards[h] for h in order if h in cards) + '\n'
s = s[:i0] + newgrid + s[i1:]
p.write_text(s, encoding='utf-8')
print('hub order:', order[:4], '...')

# 2. the sidebar's link-order: the Why second (after the Hub)
p2 = Path('inject_nav.py')
s2 = p2.read_text(encoding='utf-8')
old_hub = "('index.html', 'Hub', '\u25c8')"
old_why = "('why.html', 'Why', '\u2726')"
assert old_hub in s2 and old_why in s2, 'link anchors'
# remove the why-entry from its current position and insert after the Hub
s2 = s2.replace('\n        ' + old_why, '')
s2 = s2.replace(old_hub, old_hub + ',\n        ' + old_why)
p2.write_text(s2, encoding='utf-8')
print('sidebar: Why second after Hub')
