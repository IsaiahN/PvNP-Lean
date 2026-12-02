"""RUN 178 local: corrected configuration model - OWF existence implies P!=NP (a8 => not a2),
which run 175's model omitted (A8 was disconnected by omission). Re-run the sensitivity sweep."""
from itertools import product, combinations
from pathlib import Path

out = []
def say(*a):
    line = ' '.join(str(x) for x in a)
    print(line)
    out.append(line)

names = ['A1 NP in P/poly', 'A2 P=NP', 'A3 NP=coNP', 'A4 NP=PSPACE', 'A5 BPP=P',
         'A6 EF not p-bounded', 'A7 feasible anticheckers', 'A8 OWF exist']

def consistent(w):
    a1, a2, a3, a4, a5, a6, a7, a8 = w
    if a2 and not a1: return False   # P=NP => NP=P in P/poly
    if a2 and not a3: return False   # P=NP => NP=coNP
    if a4 and not a3: return False   # NP=PSPACE => NP=coNP
    if a7 and a1:     return False   # feasible anticheckers => NP escapes P/poly
    if a7 and not a6: return False   # anticheckers presuppose EF not p-bounded
    if a8 and a2:     return False   # OWF exist => P!=NP (superset premise; added run 178)
    return True

W = [w for w in product([True, False], repeat=8) if consistent(w)]
say(f"corrected-again configuration space: {len(W)} of 256 consistent (run 175: 76; the a8=>not-a2")
say(f"  constraint removes {76 - len(W)} worlds where OWFs exist alongside P=NP - those were model bugs by omission)")
say(f"  worlds with P=NP: {sum(1 for w in W if w[1])}   with P!=NP: {len(W) - sum(1 for w in W if w[1])}")
say("")
say("--- single-variable sweep (corrected-again model) ---")
levers = {}
for i in range(8):
    for b in (True, False):
        sub = [w for w in W if w[i] == b]
        if not sub:
            continue
        forced = {names[c]: ({w[c] for w in sub}).pop() for c in (1, 2, 3, 4)
                  if len({w[c] for w in sub}) == 1}
        lever = forced.get('A2 P=NP') is False
        if lever:
            levers[(i, b)] = len(sub)
        say(f"  {names[i]:24s} = {b!s:5s} -> {len(sub):3d} completions"
            + (f"  forced: {', '.join(k + '=' + str(v) for k, v in forced.items())}" if forced else "")
            + ("  << LEVER (forces P!=NP everywhere)" if lever else ""))
say("")
say("--- pair/triple sweep (strict) ---")
pair_levers = []
for i, j in combinations(range(8), 2):
    for bi, bj in product([True, False], repeat=2):
        sub = [w for w in W if w[i] == bi and w[j] == bj]
        if sub and all(w[1] is False for w in sub):
            if not all(w[1] is False for w in W if w[i] == bi) and not all(w[1] is False for w in W if w[j] == bj):
                pair_levers.append((names[i], bi, names[j], bj))
say("  pair levers beyond singles: " + ("; ".join(f"{p[0]}={p[1]}&{p[2]}={p[3]}" for p in pair_levers) if pair_levers else "NONE"))
triple_extra = 0
for tri in combinations(range(8), 3):
    for vals in product([True, False], repeat=3):
        sub = [w for w in W if all(w[t] == v for t, v in zip(tri, vals))]
        if sub and all(w[1] is False for w in sub):
            red = any(([w for w in W if w[t] == v] and all(w[1] is False for w in W if w[t] == v)) for t, v in zip(tri, vals))
            if not red and not pair_levers:
                triple_extra += 1
say("  triple levers beyond singles/pairs: " + str(triple_extra))
say("")
say("--- verdict ---")
for (i, b), cnt in sorted(levers.items(), key=lambda kv: kv[1]):
    say(f"  LEVER {names[i]} = {b}: {cnt} worlds, all P!=NP")
say("  classification (unchanged in substance, corrected in counts):")
say("    A8=True is now ALSO a lever - but it is the SUPERSET premise: importing OWF existence imports")
say("    the conclusion (P!=NP) PLUS an unproven cryptographic atom; the debit eats the route (Fig 6 :25).")
say("    A7=True remains the sole lever with an ITEMIZED construction cost (the print chain).")
say("  No P=NP or P!=NP claim - configuration-space bookkeeping, not a receipt.")

Path(r'C:\Users\Admin\Desktop\decode\TETHER_config_space_corrected2.txt').write_text(chr(10).join(out) + chr(10), encoding='utf-8')
print()
print("artefact written: TETHER_config_space_corrected2.txt")
