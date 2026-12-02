import re
s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read()
names = []
for m in re.finditer(r'^\s*\["([^"]{4,110}?)"', s, re.M):
    n = m.group(1)
    if 'result yielding' not in n and n not in names:
        names.append(n)
print('unique first fields:', len(names))
for cand in ['Cellular automata', 'Mycology', 'Pharmaceutics', 'Cardiology', 'Parasitology',
             'Term rewriting', 'Drug delivery', 'Fungal', 'Nanotechnology', 'Virology',
             'Hematology', 'Nephrology', 'Surgery']:
    hit = [n for n in names if cand.lower() in n.lower()]
    print(cand, '->', hit[:3] if hit else 'NEW')
