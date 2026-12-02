"""Can any composition from the six recreate the relation ledger or nested spine?"""
from pathlib import Path
import re

STATES=['space','time','energy']; STRUCTURES=['spectrum','gradient','network']; SIX=STATES+STRUCTURES
def kind(x): return 'state' if x in STATES else 'structure' if x in STRUCTURES else 'comp'
def comp(a,b):
    if kind(a)==kind(b): return None
    return f"({a}○{b})"

reach=set(); frontier=[]
for a in SIX:
    for b in SIX:
        t=comp(a,b)
        if t: reach.add(t); frontier.append(t)
for d in range(2,6):
    nxt=[]
    for c in frontier:
        for p in SIX:
            t=comp(c,p)
            if t and t not in reach: nxt.append(t)
    reach.update(nxt); frontier=nxt

# ledger terms and spine labels from the two artefacts
html=Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.html').read_text(encoding='utf-8').lower()
venn=Path(r'C:\Users\Admin\Desktop\decode\p_np_venn.html').read_text(encoding='utf-8').lower()
ledger=['p','np','conp','pspace','exp','nexp','expspace','ph','bpp','p/poly','nc','sat','sat-a','ell-gap','ef','s1_2','p equals np','p not equal np']
spine=['l','nl','l2','l3','polyl','exp','nexp','pspace','expspace']
found_ledger=[t for t in ledger if any(t in c.lower() for c in reach)]
found_spine=[t for t in spine if any(t in c.lower() for c in reach)]
print('compositions generated:', len(reach))
print('kinds present:', sorted(SIX))
print('ledger terms recreatable:', found_ledger)
print('spine labels recreatable:', found_spine)
print('answer: ', 'YES' if found_ledger or found_spine else 'NO — closed reach of six cannot produce ledger/spine content')
print('reason: Fig 13 :115-118 "no amount of arranging produces a seventh: a new member would have to be a new kind"')
