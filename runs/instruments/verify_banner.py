import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# the hub: the banner present, the footer OUTSIDE the grid, the grid 4-wide
s = Path('index.html').read_text(encoding='utf-8')
print('hub has banner:', 'pvnp-banner' in s)
i = s.find('<div class="grid">')
j = s.find('<footer>', i)
between = s[i:j]
print('hub grid closed before footer:', between.count('</div>') - between.count('<div') >= 1)
print('hub cards:', len(re.findall(r'class="card"', between)))

# a doc page: the banner + the sidebar order
d = Path('why.html').read_text(encoding='utf-8')
print('why has banner:', 'pvnp-banner' in d)
print('why banner pills:', re.findall(r'class="spill ([a-z]+)"', d))
# the sidebar's second link
m = re.search(r'pvnp-sidebar.*?navlink" href="([^"]+)"', d, re.S)
first = re.findall(r'class="navlink" href="([^"]+)"', d)
print('sidebar link order (first 3):', first[:3])

# the css checks
c = Path('pvnp.css').read_text(encoding='utf-8')
print('grid 4-wide:', 'repeat(4, 1fr)' in c)
print('hub width calc:', '85vw - var(--pvnp-nav-w' in c)
print('drawer scroll fix:', '100dvh' in c)
