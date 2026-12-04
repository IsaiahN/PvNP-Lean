import re, sys
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
p = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_block5z.py'
src = open(p, encoding='utf-8').read()

# 1. move the spreadPred def before the spread_of_chk doc comment
sp_lines = (
 'A_("def spreadPred (ons offl : List (List Bool)) (u : List Lit) : Bool :=")\n'
 'A_("  !(onSpreadFire ons u) || offFire offl u")\n'
 'A_("")\n'
)
assert sp_lines in src
src = src.replace(sp_lines, '', 1)
anchor = 'A_("/-- The spread census\'s bridge'
assert anchor in src
src = src.replace(anchor, sp_lines + anchor, 1)
print('spreadPred moved')

# 2. swap filter_nested_le / filter_le_len blocks
m_nested = re.search(r'^A_\("theorem filter_nested_le.*$', src, re.M)
m_le = re.search(r'^A_\("theorem filter_le_len.*$', src, re.M)
m_pigeon = src.index('A_("/-- THE COUNTING PIGGEONHOLE')
start, mid, end = m_nested.start(), m_le.start(), m_pigeon
assert start < mid < end
nested_block = src[start:mid]
le_block = src[mid:end]
src = src[:start] + le_block + nested_block + src[end:]
print('filter order swapped')

open(p, 'w', encoding='utf-8').write(src)
print('done')
