"""
BRUTE-FORCE THE CONDITIONAL CONFIGURATION SPACE
Enumerate every truth assignment of the conditionals' premises, keep only the
logically consistent ones (using the proved implications), and count the worlds.

Premises (each a bivalent fact about the world, even if unprovable):
  A1: NP subseteq P/poly          (Karp-Lipton premise)
  A2: P = NP                      (master seal)
  A3: NP = coNP                   (complement seal on the time axis)
  A5: EF is not p-bounded         (proof-system premise)
  A6: S1_2 proves feasible anticheckers for SAT   (Pich-Santhanam Condition)
  A7: one-way functions exist     (average-case axis)

Proved implications used as constraints (world receipts, not assumptions):
  A2 => A1    (P=NP => NP=P subset P/poly)
  A2 => A3    (P=NP => NP=coNP, P closed under complement)
  A2 => A7    (P=NP => OWFs do not exist? NO - kept free, recorded as open)
  A6 => not A1  (feasible anticheckers => NP not subset SIZE(n^ell) for all ell => NP not subset P/poly)
  A6 => A5    (antichecker provability presupposes EF is not p-bounded)
  A3 <=> NP=coNP; A3 does not imply A2 (consistent with P != NP)
  A1 and A6 are mutually exclusive by the above.
"""
from itertools import product
from pathlib import Path

names = ['A1:NP subseteq P/poly','A2:P=NP','A3:NP=coNP','A5:EF not p-bounded','A6:feasible anticheckers','A7:OWF exist']
consistent = []
for a1,a2,a3,a5,a6,a7 in product([True,False],repeat=6):
    ok = True
    if a2 and not a1: ok = False      # A2 => A1
    if a2 and not a3: ok = False      # A2 => A3
    if a6 and a1:    ok = False       # A6 => not A1
    if a6 and not a5: ok = False      # A6 => A5
    if ok:
        consistent.append((a1,a2,a3,a5,a6,a7))

print(f"consistent world-configurations: {len(consistent)} of 64")
print()
lines=[]
lines.append("BRUTE-FORCE OF THE CONDITIONAL CONFIGURATION SPACE")
lines.append("="*70)
lines.append("premises: " + " | ".join(names))
lines.append("")
# group by the master axis
for grp, label in [(True,'WORLD GROUP: P = NP  (Algorithmica)'),(False,'WORLD GROUP: P != NP')]:
    sub=[w for w in consistent if w[1]==grp]
    lines.append(label + f"  ({len(sub)} configurations)")
    for w in sub:
        d={n:v for n,v in zip(names,w)}
        tags=[]
        tags.append('NP in P/poly' if d['A1:NP subseteq P/poly'] else 'NP escapes P/poly')
        tags.append('NP=coNP' if d['A3:NP=coNP'] else 'NP!=coNP')
        if d['A6:feasible anticheckers']: tags.append('ELL-GAP REALIZED (P!=NP witnessed)')
        tags.append('OWF exist' if d['A7:OWF exist'] else 'no OWF')
        lines.append(f"   - " + ", ".join(tags))
    lines.append("")
lines.append("Impagliazzo's five worlds are exactly this enumeration, coarser:")
lines.append("  Algorithmica (P=NP) | Heuristica (worst-hard, avg-easy) | Pessiland (avg-hard, no OWF)")
lines.append("  Minicrypt (OWF, no public key) | Cryptomania (public key)")
lines.append("")
lines.append("WHY THE BRUTE FORCE CANNOT PICK ONE:")
lines.append("  Baker-Gill-Solovay built oracles realizing both P=NP and P!=NP; every configuration above")
lines.append("  is oracle-consistent. So the enumeration returns the SHAPE of the possibility space,")
lines.append("  not a verdict (Fig 9 :60).")
lines.append("")
lines.append("THE ONE LEVER: A6 (feasible provable anticheckers for SAT). If A6 is certified, then")
lines.append("  A1 and A2 are forced FALSE - the ell-gap's realization would PROVE P != NP. That is")
lines.append("  the only configuration variable whose certification settles the master seal.")
lines.append("")
lines.append("No P=NP or P!=NP claim. No ground-certified receipt.")

out=Path(r'C:\Users\Admin\Desktop\decode\conditional_worlds.txt')
out.write_text("\n".join(lines), encoding='utf-8')
print("\n".join(lines))
