import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('make_hub.py').read_text(encoding='utf-8')
i = s.find("body = intro +")
print(s[i:i+500])
