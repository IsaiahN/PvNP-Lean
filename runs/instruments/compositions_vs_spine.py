"""Corrected enumeration: compositions pair with compositions (Fig 13 :107-109),
and we search for STRUCTURES (state+structure pairings), not labels."""
from pathlib import Path

STATES=['space','time','energy']; STRUCTURES=['spectrum','gradient','network']; SIX=STATES+STRUCTURES

def kind_of(t, depth):
    # Fig 13 :86-87 colours alternate by construction
    return 'state' if depth % 2 == 0 else 'structure'

def atoms(t):
    return set(x for x in t.split('|') if x in SIX)

# depth-1: state x structure both orders
reach={}
frontier=[]
for a in STATES:
    for b in STRUCTURES:
        for pair in [(a,b),(b,a)]:
            t=pair[0]+'|'+pair[1]
            if t not in reach:
                reach[t]=1; frontier.append((t,1))

for d in range(2,5):
    nxt=[]
    for (c,cd) in frontier:
        ck=kind_of(c,cd)
        # operands: the six AND every link already made (Fig 13 :108)
        for (o,od) in [(x,0) for x in SIX]+[(x,kd) for x,kd in reach.items()]:
            ok=kind_of(o,od)
            if ck==ok: continue     # cross kinds only
            t=c+'|'+o
            if t not in reach:
                reach[t]=d; nxt.append((t,d))
    frontier=nxt

print('total compositions to depth 4:', len(reach))
print()

# structural signatures: which spine rungs exist as compositions
sigs={
 'ordering over time  (time+spectrum)': lambda a: 'time' in a and 'spectrum' in a,
 'ordering over space (space+spectrum)': lambda a: 'space' in a and 'spectrum' in a,
 'ordering over energy': lambda a: 'energy' in a and 'spectrum' in a,
 'spendable over time (time+gradient)': lambda a: 'time' in a and 'gradient' in a,
 'spendable over space (space+gradient)': lambda a: 'space' in a and 'gradient' in a,
 'network over time': lambda a: 'time' in a and 'network' in a,
 'network over space': lambda a: 'space' in a and 'network' in a,
}
print('SPINE RUNG STRUCTURES FOUND IN THE CLOSURE:')
for name,f in sigs.items():
    hits=[c for c in reach if f(c)]
    print(f'  {name}: {len(hits)} compositions  e.g. {hits[0] if hits else "-"}')
print()

# how deep before a given signature appears
print('first depth each signature appears:')
for name,f in sigs.items():
    ds=[reach[c] for c in reach if f(c)]
    print(f'  {name}: depth {min(ds) if ds else "-"}')
print()

# the spine mapping
print('MAPPING TO THE SPINE:')
print('  a TIME rung  = (time state) composed with (spectrum structure) + a bound  -> DTIME(t)')
print('  a SPACE rung = (space state) composed with (spectrum structure) + a bound -> DSPACE(s)')
print('  the SEALS    = where the bound family absorbs the round trip (squaring-closed)')
print('  so the spine IS inside the closure - as compositions, not as labels.')
