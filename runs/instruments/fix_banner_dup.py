import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('inject_nav.py')
s = p.read_text(encoding='utf-8')

# 1. the rail-link SVGs: explicit size-attributes (the CSS-fallback)
n = s.count('<svg viewBox="0 0 16 16" aria-hidden="true">')
s = s.replace('<svg viewBox="0 0 16 16" aria-hidden="true">',
              '<svg width="13" height="13" viewBox="0 0 16 16" aria-hidden="true">')
print('rail SVGs sized:', n)

# 2. the banner-dedup in inject(): strip ALL existing pvnp-banner divs before the sidebar-insert
old = """def inject(path, active):
    p = Path(path)
    s = p.read_text(encoding='utf-8')"""
new = """def inject(path, active):
    p = Path(path)
    s = p.read_text(encoding='utf-8')
    # strip every existing banner (the dedup: the banners live OUTSIDE the nav-span, so the
    # nav-replacement alone never removed them and repeated injections stacked them)
    while '<div class="pvnp-banner"' in s:
        i = s.find('<div class="pvnp-banner"')
        j = s.find('</div>', i)
        if j == -1:
            s = s[:i]  # malformed tail
            break
        s = s[:i] + s[j + len('</div>'):]
        print('banner stripped from', path)"""
assert old in s, 'inject anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('inject: banner-dedup added')
