"""RUN 180 room-4 local half: the complement at toy scale - the NO-label asymmetry made concrete."""
from pathlib import Path

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

out = []
def say(*a):
    line = ' '.join(str(x) for x in a)
    print(line)
    out.append(line)

say("THE COMPLEMENT AT TOY SCALE - the NO-label asymmetry made concrete (run 180, room 4 local half)")
say("=" * 74)
for n in (8, 10, 12):
    T = {}
    for i in range(1 << n):
        x = format(i, f'0{n}b')
        t = parse_prefix(x)
        T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
    on = [x for x in T if T[x] == 1]
    off = [x for x in T if T[x] == 0]
    s_sat = min_dnf_terms(on, off, n)
    s_unsat = min_dnf_terms(off, on, n)   # the complement: flip roles
    say(f"n={n}: SAT_n DNF terms = {s_sat}   UNSAT_n (complement) DNF terms = {s_unsat}")
    say(f"  cost of the complement at toy scale: a table flip - the complement witness is HELD")
    say(f"  (a lookup), not a proof: both certificates fit because the table fits")
say("")
say("AT SCALE the table IS the problem: the complement witness becomes a PROOF (a refutation), and")
say("the proved wall at the resolution level (Haken: Tseitin refutations exponential) is the first")
say("certified price on the complement certificate. The YES label carries its witness (a satisfying")
say("assignment - polynomially checkable); the NO label carries nothing at scale unless short UNSAT")
say("certificates exist for the chosen points - the complement witness is INSIDE the antichecker object.")
say("An NP-VERIFIABLE antichecker presupposes short UNSAT certificates for its NO points - a partial")
say("p-bounded proof system. No P=NP or P!=NP claim; no asymptotic claim from toy n.")

Path(r'C:\Users\Admin\Desktop\decode\TETHER_toy_complement.txt').write_text(chr(10).join(out) + chr(10), encoding='utf-8')
print()
print("artefact written: TETHER_toy_complement.txt")
