import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('gen_rung12w.py')
s = p.read_text(encoding='utf-8')

# THE CHAR-BUG: the bit-strings are str, so every char is truthy ('0' too)
old1 = 'def chain(bits):\n    return " :: ".join(("true" if b else "false") for b in bits) + " :: []"'
new1 = "def chain(bits):\n    return \" :: \".join((\"true\" if b == '1' else \"false\") for b in bits) + \" :: []\""
assert old1 in s, 'chain'
s = s.replace(old1, new1)

old2 = '    return "[" + ", ".join(("Lit.one" if b else "Lit.zero") for b in bits) + "]"'
new2 = "    return \"[\" + \", \".join((\"Lit.one\" if b == '1' else \"Lit.zero\") for b in bits) + \"]\""
assert old2 in s, 'litlist'
s = s.replace(old2, new2)

old3 = '  | fuel+1, lo => allW12 fuel lo && allW12 fuel (lo + 3^fuel)'
new3 = '  | fuel+1, lo => allW12 fuel lo && allW12 fuel (lo + 2^fuel)'
assert old3 in s, 'offset'
s = s.replace(old3, new3)

s = s.replace('the chunked 3-ary scan over all 3^10 patterns',
              'the chunked binary scan covering all 3^10 patterns')
p.write_text(s, encoding='utf-8')
print('gen fixed: char-bug + offset')
