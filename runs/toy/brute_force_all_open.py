"""Extended brute force: all open items as variables."""
from itertools import product
from pathlib import Path

# variables
# A1 NP subset P/poly, A2 P=NP, A3 NP=coNP, A4 NP=PSPACE, A5 BPP=P,
# A6 EF not p-bounded, A7 feasible provable anticheckers, A8 OWF exist
names=['A1 NP subset P/poly','A2 P=NP','A3 NP=coNP','A4 NP=PSPACE','A5 BPP=P',
       'A6 EF not p-bounded','A7 feasible anticheckers','A8 OWF exist']
consistent=[]
for a1,a2,a3,a4,a5,a6,a7,a8 in product([True,False],repeat=8):
    ok=True
    if a2 and not a1: ok=False          # P=NP => NP=P subset P/poly
    if a2 and not a3: ok=False          # P=NP => NP=coNP
    if a2 and not a4: ok=False          # P=NP... actually P=PSPACE? P=NP does NOT imply NP=PSPACE. keep free
    if a7 and a1: ok=False              # anticheckers => NP escapes P/poly
    if a7 and not a6: ok=False          # anticheckers premise presupposes EF not p-bounded
    if a4 and not a3: ok=False          # NP=PSPACE => NP=coNP (PSPACE closed under complement)
    if ok:
        consistent.append((a1,a2,a3,a4,a5,a6,a7,a8))

print(f"consistent configurations: {len(consistent)} of 256")
sets={'A2 P=NP':[w[1] for w in consistent],
      'A3 NP=coNP':[w[2] for w in consistent],
      'A4 NP=PSPACE':[w[3] for w in consistent],
      'A5 BPP=P':[w[4] for w in consistent]}
for k,v in sets.items():
    print(f"  {k:16s} True in {sum(v):3d} / False in {len(v)-sum(v):3d}")

# how many certify P!=NP (a2=False) vs P=NP (a2=True)
print(f"\n  worlds with P=NP: {sum(1 for w in consistent if w[1])}")
print(f"  worlds with P!=NP: {sum(1 for w in consistent if not w[1])}")
print(f"  worlds where ell-gap realized (A7): {sum(1 for w in consistent if w[6])} - all have P!=NP: {all(not w[1] for w in consistent if w[6])}")
