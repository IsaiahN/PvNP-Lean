import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
from collections import Counter

for f in ['literature_graph.html', 'p_np_venn.html', 'proto_instrument.html', 'index.html']:
    s = Path(f).read_text(encoding='utf-8')
    hexes = re.findall(r'#[0-9a-fA-F]{6}\b', s)
    c = Counter(h.lower() for h in hexes)
    styles = len(re.findall(r'<style', s))
    print(f'{f}: <style> blocks: {styles}, hex-colors: {len(hexes)}')
    for h, n in c.most_common(14):
        print('   ', h, n)
    print()

s = Path('problem_space_graph.svg').read_text(encoding='utf-8')
c = Counter(h.lower() for h in re.findall(r'#[0-9a-fA-F]{6}\b', s))
print('problem_space_graph.svg hex-colors:', sum(c.values()))
for h, n in c.most_common(20):
    print('   ', h, n)
