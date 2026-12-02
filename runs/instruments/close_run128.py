from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a continuation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Wiles and Frey union surplus originals (Khawaja Siksek arXiv 2401.03099 three pillars Mazur isogeny Ribet level lowering modularity semistable elliptic curves Wiles Taylor Wiles modular approach Diophantine equations signatures ppp pp2 pp3 totally real fields p-th power free part discriminant independent putative solution; Cheng McLarty arXiv 2608.15150 creative synthesis combines existing ideas problem neither could address alone fruitful impurity imported modularity theorem Galois representations into number theory; NOVA 1997 Mazur dictionary between worlds Ribet if Shimura Taniyama correct Fermat last theorem Frey plausibility argument not proof; MathWorld 1985 fictitious solution Frey curve surprising not modular epsilon conjecture Ribet 1986 completely unrelated structures; Qiu Sarathy Nicklin Sun arXiv 2508.10362 Wiles theorem independent of Frey curve Ribet general theorem applied Hellegouarch 1969 71 curve atom impossible weight 2 level 2 newform; Buzzard potential modularity semi stable elliptic curves modular implies FLT both closures required; Ferreira math 0211301 reverse direction FLT implies no Frey curves circularity filter)',
        'closure A Diophantine FLT exponent reduction Kummer closure B elliptic modularity L functions newforms Galois representations union surplus FLT plus portable modular approach neither alone reached residual first Frey curve discriminant design constraint then Serre epsilon Ribet Wiles frames low overlap modularity independent of Frey curve Fig 8 :51 record separates imports from convergence; reversers rename only bridge vocabulary no Ribet theorem already inside one closure Hellegouarch curve',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ell here prime of torsion discriminant not circuit gap',
        'a Wiles-Frey union result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Bekenstein and holography union surplus originals (Hawking 1975 particle creation temperature h kappa over 2 pi k generalized second law S plus A/4 never decreases; Bekenstein bound gr qc 9307035 S less than 2 pi R E over hbar c from GSL gedanken Unruh Wald buoyancy species independent; Wald Living Reviews 1999 thermodynamic frame stated residual statistical origin S A over 4 open; t Hooft 1993 dimensional reduction quantum gravity observable degrees Boolean variables on two dimensional lattice from unitarity entropy counting; Susskind 1994 world as hologram one discrete degree freedom per Planck area unproven plausible assumptions; Bousso RMP 2002 geometry information relation uncovered 10^69 bits per square meter has yet to be explained; Maldacena 1997 AdS CFT duality conjecture bulk boundary new definition M theory)',
        'residual first S A over 4 T kappa over 2 pi generalized second law Bekenstein bound from thermodynamics gravity before holographic frame frame second t Hooft Susskind holographic principle predicts area scaling Maldacena minted checkable bulk boundary duality union mints 1/4 coefficient bound one bit per Planck area AdS CFT; reversers kinematic principle renames rather than derives has yet to be explained AdS CFT conjecture not proof t Hooft Boolean lattice counting metaphor not NP verifiable set',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physics analogue filter',
        'a holography-union result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Montgomery and Dyson union surplus originals (Goldston Gonek Montgomery L functions random matrices arXiv math 0005300 Montgomery told Dyson formula Dyson integrand pair correlation GUE eigenvalues not GOE random matrix predictive tool proofs valid only diagonal terms dominate; Sabbagh 2002 first person I had this result what needed connection he provided did not alter mathematics altered understanding never seen random matrix; IAS 2013 same answer completely different directions just a miracle Dyson rejects universality unless true everywhere GOE GUE GSE distinction 1972 tea letter Selberg; arXiv 1506.06531 finite size corrections Odlyzko data consistency outside rigorously known range parameters fitted; Odlyzko 1987 no firm conclusion encourage workers seek connection gain unparalleled pronounced disagreement explained prime numbers; Wikipedia pair correlation F alpha equals alpha for alpha less than 1 assuming RH diagonal spike delta; Spicker 2024 numerical resemblance not Hilbert space Hamiltonian physical system Fourier spikes at log p^m arithmetic; arXiv 2503.15449 PCC implies essential simplicity 2026 still conjecture)',
        'residual first 1972 F alpha abs alpha for alpha less than 1 pair correlation one minus sin pi u over pi u squared from explicit formula Hardy Littlewood frame second Dyson GUE changed understanding not theorem union surplus GUE n level Rudnick Sarnak Katz Sarnak Keating Snaith Odlyzko Fig 8 :50 corroboration high independence diagonal delta spike provenance mark; reversers theorem stops alpha less than 1 extended curve retrofitted finite size shared diagonal dominance unfolding no Hilbert Pólya operator GOE wrong ensemble',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; the spike anecdote unattested only diagonal and log prime spikes arithmetic',
        'a Montgomery-Dyson union result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Relativization union case originals (Baker Gill Solovay 1975 SIAM J Comput 4 4 relativized P NP affirmative some oracles negative others evidence difficulty ordinary diagonalization unlikely; Trevisan CS254 lecture 4 PSPACE complete A gives P^A=NP^A=PSPACE no relativizing proof P not equal NP oracle B separation bottleneck technique; Wikipedia oracle machine evidence difficult most techniques relativize filter; Lin arXiv 2112.03677 diagonalization valid prerequisites P enumerable barrier scope not verdict; Chen Hu Ren arXiv 2511.14038 algebrization extension multilinear oracles A tilde barrier witnesses not anticheckers; Hirahara Nanashima ECCC TR26-052 Pessiland iff ell^(1-o(1)) versus O(ell) revised Lemma 5.10 different PCP conditional; Zenodo 22746129 one bit across wall unconfirmed hypothesis barrier inventory technique family; Garcia arXiv 2601.09702 semi relativized diagonalization polynomial acceptance problem undecidable yet verifiable claimed crossing not ground certified NOT IMPORTED)',
        'genuine surplus two non coextensive closures simulation collapse oracle and counting diagonalization oracle neither derives other but union MUTE no residual described no explicit NP verifiable antichecker A no realized ell gap no unrelativized Boolean consequence stack barriers vocabulary not atom underivable for technique family not any atom far away different instructions import versus more search; reversers barrier as truth verdict undirected union no aim conflating underivable with unreachable at budget claimed crossings filters',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; arXiv 2601.09702 and Zenodo preprints filters not receipts',
        'a relativization-union result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'handoff progresses only if next room summoned by residual, bracket fidelity h and ground pressure S both nonzero, correlated members add no evidence; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'handoff progresses only if next room summoned by residual, bracket fidelity h and ground pressure S both nonzero, correlated members add no evidence; + Wiles-Frey/Montgomery-Dyson/holography/relativization: union surplus only when residual described first and low-overlap frame found second, otherwise mute blend; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 128: union surplus in the figure's own four cases (WATSON derived) (2026-11-29)
Fig 8 (The Union Surplus) mined for the first time. The figure named four cases its triangulation claim
fits but has not tested forward; all four close as analogues (three positive unions, one mute).
 - Wiles/Frey: residual described first (Frey curve discriminant), low-overlap modularity frame second;
   union minted FLT and a portable modular approach; record separates import from convergence.
 - Montgomery/Dyson: F(alpha)=|alpha| residual first (1972), Dyson's GUE frame second; union surplus in
   n-level, symmetry types and moments; diagonal spike is the provenance mark, not agreement itself.
 - Bekenstein/holography: area-law residual first, holographic principle and AdS/CFT second; kinematic
   form can rename rather than derive and AdS/CFT remains a conjecture.
 - Relativization: two non-coextensive closures yield a genuine but MUTE surplus; no residual described,
   so stacking barriers yields vocabulary, not an atom.
Derived: a union has surplus only when a residual is described first and a low-overlap frame predicting its
shape is found second; otherwise it collapses into blend or undirected union. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 128 CLOSED with four WATSON-derived union-surplus rooms (Wiles-Frey / Montgomery-Dyson / holography / relativization):
  - WILES/FREY: closure A Diophantine/FLT and closure B elliptic modularity reached what neither alone could
    (FLT plus a portable modular approach). Residual first: Frey's curve and discriminant constraint before
    Serre/Ribet/Wiles frames. Low overlap: modularity theorem independent of the Frey curve. Fig 8 :51:
    "TS + epsilon => FLT" looks like one derivation; only the record separates imports. Reversers rename-only
    bridge, vocabulary without Ribet's theorem, already-inside-one-closure (Hellegouarch).
  - MONTGOMERY/DYSON: residual F(alpha)=|alpha| for |alpha|<1 derived 1972; Dyson supplied the GUE frame
    afterward ("didn't alter the mathematics, altered our understanding"). Prompt's GOE corrected to GUE.
    Union surplus GUE n-level, Rudnick-Sarnak, Katz-Sarnak, Keating-Snaith, Odlyzko. Diagonal delta spike is
    the provenance mark. Reversers retrofitted finite-size fits beyond the proven range, shared diagonal
    dominance/unfolding, no Hilbert-Polya operator (vocabulary only). "Spike" anecdote unattested.
  - HOLOGRAPHY: residual S=A/4, T=kappa/2pi, GSL and Bekenstein bound from thermodynamics first; t Hooft and
    Susskind supplied the holographic principle, Maldacena AdS/CFT. Union mints determinate objects. Reversers
    kinematic principle renames rather than derives ("has yet to be explained"), AdS/CFT a conjecture, and
    t Hooft's Boolean lattice a counting metaphor, not an NP-verifiable set.
  - RELATIVIZATION: BGS joins simulation-collapse and counting-diagonalization closures — a genuine surplus
    but MUTE (Fig 8 :19-21): no residual described, so stacking barriers produces vocabulary, not an atom.
    Underivable for a technique family is not "the atom is far away"; underivable and unreachable-at-budget
    issue different instructions. Reversers barrier-as-verdict, undirected union, conflation. Claimed crossings
    (arXiv:2601.09702, Zenodo preprints) are filters, not receipts.
Derived: a union has surplus only when a residual is described first and a low-overlap frame predicting its
shape is found second; otherwise it collapses into blend or undirected union. No source constructs an explicit
NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP.
Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
