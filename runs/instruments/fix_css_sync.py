import sys, shutil
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# 1. the immediate sync: the root -> the local assets/
shutil.copy2('pvnp.css', 'assets/pvnp.css')
print('assets/pvnp.css synced:', Path('assets/pvnp.css').stat().st_size, 'bytes')

# 2. the pipeline-fix: publish_repo.py also refreshes the LOCAL assets-copy
p = Path('publish_repo.py')
s = p.read_text(encoding='utf-8')
old = """css_src = ROOT / 'pvnp.css'
css_dst = REPO / 'docs' / 'assets' / 'pvnp.css'
css_dst.parent.mkdir(parents=True, exist_ok=True)
shutil.copy2(css_src, css_dst)"""
new = """css_src = ROOT / 'pvnp.css'
css_dst = REPO / 'docs' / 'assets' / 'pvnp.css'
css_dst.parent.mkdir(parents=True, exist_ok=True)
shutil.copy2(css_src, css_dst)
# the LOCAL assets-copy too: the pages load assets/pvnp.css, and a stale local copy
# silently kills every late-file rule (the rail-links, the pills, the banner)
shutil.copy2(css_src, ROOT / 'assets' / 'pvnp.css')"""
assert old in s, 'css sync anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('publish_repo: local-assets sync added')
