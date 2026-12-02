import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
s = Path('convert_docs.py').read_text(encoding='utf-8')
j = s.find('for raw in md')
print(s[max(0,j-400):j+600])
