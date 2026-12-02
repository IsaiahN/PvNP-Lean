import re
STATES=['space','time','energy']; STRUCTURES=['spectrum','gradient','network']; SIX=STATES+STRUCTURES
def kind(x): return 'state' if x in STATES else 'structure' if x in STRUCTURES else 'comp'
def comp(a,b):
    if kind(a)==kind(b): return None
    return f'{a}|{b}'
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
# exact token match: the atoms of any composition are ALWAYS from SIX
atoms=set()
for c in reach:
    for tok in c.split('|'): atoms.add(tok)
ledger=['P','NP','coNP','PSPACE','EXP','NEXP','EXPSPACE','PH','BPP','P/poly','NC','SAT','SAT-A','ell-gap','EF','S1_2']
spine=['L','NL','L2','L3','polyL','EXP','NEXP','PSPACE','EXPSPACE']
def wb(term, text):
    return re.search(r'(?<![A-Za-z])'+re.escape(term)+r'(?![A-Za-z])', text, re.I) is not None
found_ledger=[t for t in ledger if any(wb(t,c) for c in reach)]
found_spine=[t for t in spine if any(wb(t,c) for c in reach)]
print('compositions:',len(reach))
print('atoms ever appearing in ANY composition:',sorted(atoms))
print('new atoms beyond the six:',sorted(atoms-set(SIX)))
print('ledger terms recreatable:',found_ledger)
print('spine labels recreatable:',found_spine)
