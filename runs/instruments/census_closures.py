import re
s = open(r'C:\Users\Admin\Desktop\decode\literature_graph.html', encoding='utf-8').read()
# L2 ledger rows look like:     ["Name originals ( ...","verification ...","no explicit ...","a ... result yielding ..."]
names = []
for m in re.finditer(r'^\s*\["([^"\[]{4,90}?) originals \(', s, re.M):
    names.append(m.group(1).strip())
seen = []
for n in names:
    if n not in seen:
        seen.append(n)
print('ledger rows:', len(names))
print('unique names:', len(seen))
for n in seen:
    print(' -', n)
