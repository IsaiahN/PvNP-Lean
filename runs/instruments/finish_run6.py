from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = '"an unrelativized classical consequence or conversion of a quantum separation into an NP-verifiable NO-instance"]\n  ]));'
rows = '"an unrelativized classical consequence or conversion of a quantum separation into an NP-verifiable NO-instance"],\n' + \
 '    ["Communication complexity originals (Yao 1979; Babai-Frankl-Simon 1986; Kushilevitz-Nisan; Sherstov; Jukna; Rothvoss log-rank; Lipton-Young)","CC separations are model-internal: P^cc not equal NP^cc explicitly not Turing-machine P vs NP; only polylog-vs-sqrt rank gap; hardness -> antichecker only","no explicit NP-verifiable A; no crossing; inversion needs S1_2 generator AND EF not p-bounded","a ground receipt inverting hardness -> antichecker into circuit lower bound without extra premises"],\n' + \
 '    ["GCT originals (Mulmuley-Sohoni; Bürgisser-Ikenmeyer-Panova; BLMW; Grochow-Mulmuley-Qiao; Blasiak et al)","occurrence obstructions ruled out (Thm 1.4, n >= m^25); multiplicity obstructions explicitly NOT ruled out; P vs NP only motivation","corrected boundary: occurrence route closed, multiplicity route OPEN; no Boolean crossing","a proved multiplicity obstruction or a GCT implication to Boolean P vs NP"],\n' + \
 '    ["Computability / recursion theory (Turing 1936; Rice; arithmetical hierarchy/Post; Friedberg-Muchnik; BGS; time hierarchy)","diagonalization proves undecidability and time hierarchies (P ⊊ EXPTIME, NP ⊊ NEXPTIME) but relativizes; arithmetical strictness does not descend to PH","no non-relativizing route to P vs NP; no explicit NP-verifiable A; feasible antichecker remains a hypothesis in Pich-Santhanam","an oracle-free diagonalization or a resource-bounded hierarchy result crossing P vs NP"]\n  ]));'
print('html anchor', anchor in s)
s = s.replace(anchor, rows, 1)
old_bar = '{name:"GCT occurrence obstructions",hits:5,excludes:"occurrence-obstruction route",leaves:"non-occurrence GCT",status:"prior record: excluded"}'
new_bar = '{name:"GCT occurrence obstructions",hits:5,excludes:"occurrence route ONLY (BIP Thm 1.4)",leaves:"multiplicity obstructions OPEN",status:"original opened: occurrence closed, multiplicity NOT ruled out"}'
print('bar row', old_bar in s)
s = s.replace(old_bar, new_bar, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old2 = 'IMPORTS: SAT certs per-instance; formalization statements only; monographs no Boolean bridge; refereeing no survivor; pseudorandomness/coding/quantum/communication = no explicit NP-verifiable A and no classical crossing. Fig 2 :31 — receipts cover arrangement only.'
if old2 not in v:
    old2 = 'IMPORTS: SAT certificates are per-instance receipts; formalization libraries hold STATEMENTS, not the four premises; monographs give no unconditional proof-to-Boolean-circuit implication (IPS lands at VP!=VNP). Fig 2 :31 — receipts cover arrangement only.'
new2 = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability = no NP-verifiable A; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
print('svg footer', old2 in v)
v = v.replace(old2, new2, 1)
v = v.replace('GCT occurrence obstructions</text>', 'GCT occurrence only (multiplicity OPEN)</text>', 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 6: communication, GCT, computability (2026-11-28)

Communication originals (Yao, Babai-Frankl-Simon, Kushilevitz-Nisan, Sherstov,
Jukna, Rothvoss): CC separations are model-internal and explicitly not Turing-
machine P vs NP; the only polylog gap is log-rank. No explicit A or crossing.

GCT originals: Bürgisser-Ikenmeyer-Panova Theorem 1.4 rules out occurrence
obstructions for n >= m^25; it explicitly does NOT rule out multiplicity
obstructions. P vs NP is motivation only; no explicit candidate family and no
Boolean implication. Corrected boundary: occurrence route closed, multiplicity
route OPEN.

Computability / recursion: Turing/Rice/Friedberg-Muchnik diagonalization proves
undecidability and time hierarchies (P ⊊ EXPTIME, NP ⊊ NEXPTIME) but relativizes;
arithmetical strictness does not descend to PH. No non-relativizing P vs NP route
and no explicit NP-verifiable A; feasible antichecker remains a hypothesis.

Reversers named for each; none found. Circle unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
