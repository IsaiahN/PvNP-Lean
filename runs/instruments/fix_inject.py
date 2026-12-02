from pathlib import Path

p = Path('inject_nav.py')
s = p.read_text(encoding='utf-8')
old = """  elif 'pvnp-sidebar' in s:
        print('already has sidebar:', path)
        return"""
new = """  elif 'pvnp-sidebar' in s:
        i2 = s.find('<nav class="pvnp-sidebar"')
        i2e = s.find('</nav>', i2) + len('</nav>')
        s = s[:i2] + sidebar(active) + s[i2e:]
        print('sidebar refreshed:', path)"""
assert old in s, 'sidebar-skip anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('injector refresh-mode added')
