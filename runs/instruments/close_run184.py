from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a lean-receipt result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    (
        'Kernel edge originals (this record run 184 local build: the certified-theorem table sat7 antichecker8 '
        'sat10 A8_dies_at_s2 all kernel-passing, antichecker10 failing at maxRecDepth 3M - the enumeration edge '
        'measured between 6561 and 59049 list steps in our encoding; decide +kernel also budget-failing; '
        'kernel cost room Lean 4.10 blog maxRecDepth default 512 times 16 for the kernel issue 15973, Lean4Lean '
        'arXiv 2403.14064 kernel whnf fuel limited and proof by reflection is where the limit bites, decide +kernel '
        'reference skips elaborator pre reduction, native_decide since 4.32 emits ONE BESPOKE AXIOM per computation '
        'not axiom free and not kernel checked, MIT scribe 10000x faster but trusted compiler, GMP backed Nat '
        'literal primitives only on plus minus times pow mod div beq ble bitwise shifts and div pow on SYMBOLIC '
        'args fall back to the slow logical model, Array getElem is O(n) LINEAR in the kernel, well founded Acc '
        'recursion is 1000x slower than fuel recursion Nat.sqrt 441 1400ms versus 2ms, reachability benchmarks '
        'kernel decide tops around 100 vertices, mefyi study most native facts are kernel reprovable but chunked '
        'certificates needed at 10 4 to 10 7 scale, LEAN_NAT_MAX_SIZE 128MB literal cap)',
        'the kernel edge is measured: enumeration certification dies between 6561 and 59049 list steps in our '
        'encoding; budget failures are NOT falsifications the Python ground still certifies antichecker10 true; '
        'past the edge receipts need dual objects measures not lists; reversers native_decide counted axiom free, '
        'rfl cost confused with proof strength, kernel limits read as logical limits',
        'kernel-certified theorems to n=8 enumeration and n=10 collapse; no Boolean crossing',
        'a kernel-edge result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Set cover duality originals (the set cover ILP dual is a fractional packing a measure on elements with '
        'per set mass at most 1 so certifying NO k cover exists = exhibiting a dual feasible solution of value '
        'greater than k; fractional covers and communication complexity SIAM the dual measure lower bounds '
        'nondeterministic communication; Lee Shraibman the fractional cover definition and the measure program; '
        'Kothari 2015 subcube cover complexity and the partition bound discrepancy rank norm methods all dual side; '
        'Kothari Racicot Desloges Santha hard distributions for subcube systems; Dvorak Kolmogorov 2026 Farkas and '
        'strong LP duality FORMALIZED in Lean 4; leanprover/lp the oracle plus certificate pipeline solver untrusted '
        'certificates kernel checked build kernel proof terms no certificate data reaches the kernel; Paulson Ramsey '
        'Bounds the formalized non existence certificate is a counting inequality over colorings; formal_ramsey '
        'W 2 3 lower by brute force and LRAT refutation certificates checked in Lean via trestle)',
        'for non existence claims the verdict witness must be a DUAL object: LP dual multipliers, fractional '
        'packing measures, hard distributions, discrepancy, or LRAT refutations - each with polynomial kernel side '
        'verification replacing C m k enumeration; the integrality gap caveat: dual at most k does not decide '
        'integral covers; the subcube cover dual for our 16 point instance is at most 16 rationals plus one linear '
        'check per candidate; reversers dual claimed integral, measure claimed constructive without exhibited '
        'multipliers, enumeration hidden in a lemma',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; duality filters',
        'a set-cover-duality result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Random 3CNF circuit complexity originals (Feige Kim Ofek FOCS 2006 poly size poly time CHECKABLE '
        'unsatisfiability witnesses for random 3CNF above m = c n 1.4 findable in 2 O(n 0.2 log n); Feige Ofek 2007 '
        'deterministic spectral refutation at Theta n 1.5 with the Theta n gap open; Mueller Tzameret 2011 '
        'TC0 Frege poly refutations of random 3CNF at n 1.4 WHERE RESOLUTION IS EXPONENTIAL so proof system bounds '
        'do not lift to circuits even at depth; Guruswami Kothari Manohar STOC 2022 smoothed CSP refutation below '
        'the spectral threshold via Kikuchi matrices; Bogdanov Trevisan no nonadaptive worst case to average case '
        'reduction for NP complete unless NP poly equals coNP poly; Golovnev Kulikov Williams ITCS 2021 no function '
        'in P or NP or ENP known to require even 3.1n the concrete hard instance problem verbatim; Mishra Santhanam '
        'TR26-260 the explicit frontier 4n; ECCC TR25-124 WITHDRAWN the one claimed AC0 average case lower bound '
        'for random satisfiable 3CNF retracted after the Goldreich dull distribution objection)',
        'certificate easy NO families exist and are real (FKO GKM) but NO technique certifies circuit hardness of '
        'any of them: witness existence is orthogonal to SAT decision circuit size; the whp statements are filters '
        'never concrete instance verdicts; the restricted NO window stays open at the price of at least the '
        'concrete hard instances problem; reversers whp as concrete lower bound, proof system bounds lifted to '
        'circuits, witnesses as hardness evidence, avg case traded to worst case, shallow model receipts',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; instance-hardness filters',
        'a random-3cnf result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Invariant extraction originals (the certificate to invariant gap has the exact classical shape NP cap coNP '
        'versus P: a certificate easy NO family sits in NP cap coNP and certifying its circuit hardness requires '
        'its SAT decision to escape P which is the open NP cap coNP subset P question - FACTORING home; MathOverflow '
        '31821 census factoring discrete log parity games simple stochastic games GI knots GapSVP all both '
        'certificates none with an extractor and oracle worlds where P fails NP cap coNP via random permutation '
        'oracles; universally extraction is equivalent to the Cook Reckhow question NP = coNP; per family it is '
        'NP hard Atserias Muller 2019 resolution not automatable unless P = NP; crypto blocked Krajicek Pudlak 1998 '
        'EF not weakly automatable unless RSA insecure against P poly; relativization barren Dose Glaser TR19-050 '
        'oracle worlds where NP cap coNP has NO complete sets so optimal proof systems are pairwise independent; '
        'Aharonov Regev 2005 the lattice Fourier succinctness invariant per family ad hoc discovery might be useful '
        'elsewhere; LIVE REVERSER RECEIPT the van der Heijden parity games polynomial time preprint arXiv 2511.03752 '
        'claimed to end a decades long search and was WITHDRAWN 22 Nov 2026 on a four vertex counterexample; '
        'Papadimitriou 1984 certificate multiplicity as a complexity measure Delta2 complete unique optimum)',
        'the invariant extraction gap IS NP cap coNP versus P; no uniform extraction theorem exists anywhere - the '
        'Tseitin charge is the exception not the rule (a completed per family invariant = the family is P decidable = '
        'the leak); a robust NO family must have no closed form NO side invariant; any heuristic invariant claimed '
        'complete carries the factoring standard of receipt; reversers NP cap coNP assumed in P, factoring cited as '
        'settled either way, heuristic invariant claimed complete',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; extraction filters',
        'an invariant-extraction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
]

for i, row in enumerate(rows):
    for f in row:
        assert Q not in f, 'quote in row %d' % i
        assert chr(39) not in f, 'apostrophe in row %d' % i

lines = []
for i, row in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in row) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'and the deterministic endpoint of protocol soundness is exactly NP=coNP (Goldwasser-Sipser verbatim); conditional A only under NC1/feasible anticheckers (arXiv 1706.04582'
new = ('and the deterministic endpoint of protocol soundness is exactly NP=coNP (Goldwasser-Sipser verbatim); '
       '+ run 184 the kernel edge and the dual-object edge: enumeration certification dies between 6561 and 59049 '
       'list steps in our encoding (budget failures are not falsifications), past the edge the verdict witness must '
       'be a DUAL object - LP-dual packing measures, Farkas multipliers, hard distributions, LRAT refutations - each '
       'polynomially kernel-checkable (formalized Farkas duality, certificate pipelines), the certificate-easy NO '
       'families exist (FKO random 3CNF n 1.4, smoothed extension) but no technique certifies circuit-hardness of '
       'any of them (the explicit frontier 4n; one shallow-model claim withdrawn after the dull-distribution '
       'objection), and the invariant-extraction gap IS NP-cap-coNP versus P - factoring home, extraction equivalent '
       'to Cook-Reckhow universally, NP-hard per family, crypto-blocked for EF, with a withdrawn parity-games claim '
       'as the live failure-mode receipt; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582')
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 184: the kernel's edge and the dual-object edge (heartbeat, 30 Nov 2026)
 - Kernel edge measured: enumeration certification dies between 6,561 and 59,049 list-steps in our encoding;
   four theorems kernel-certified (sat7, antichecker8, sat10, A8_dies_at_s2); budget failures are not falsifications.
 - Non-existence verdicts need DUAL objects: LP-dual packing measures / Farkas multipliers / hard distributions /
   LRAT refutations, each polynomially kernel-checkable; the subcube-cover dual for the 16-point instance is at
   most 16 rationals plus linear checks.
 - Certificate-easy NO families exist (FKO/GKM) but no technique certifies circuit-hardness of any of them; the
   restricted-NO window's price is at least the concrete-hard-instances problem.
 - The invariant-extraction gap IS NP-cap-coNP vs P (factoring's home); no uniform extraction theorem exists;
   the withdrawn parity-games claim is the live failure-mode receipt.
 - Two room flags (constructs_set_A=true contradicting their own text) DOWNGRADED per reverser_flag_notice.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 184 CLOSED with four WATSON-derived rooms on the kernel's edge (set-cover duality / random 3CNF circuit
complexity / invariant extraction / kernel reduction cost) plus the local Lean scaling build:
  - THE KERNEL EDGE, MEASURED: the extended LeanReceipts build certifies FOUR theorems (sat7_is_3termDNF over 128
    inputs; antichecker8 over 6,561 patterns; sat10_is_13termDNF over 1,024 inputs; A8_dies_at_s2 - the s=2 wall
    certified POSITIVELY by the covering pair *1****** / 1*******), while antichecker10 (59,049 patterns) fails at
    maxRecDepth 3M under both rfl and decide+kernel - the enumeration-certification edge sits between 6,561 and
    59,049 list-steps in our encoding. A budget failure is NOT a falsification: the Python ground still certifies
    antichecker10's statement true; the kernel check awaits the chunked-certificate pattern.
  - THE DUAL-OBJECT EDGE: for non-existence claims ("no k-cover exists") the verdict's witness must be a DUAL
    object - the set-cover ILP's dual is a fractional packing measure (at most 16 rationals + one linear check per
    candidate subcube for our instance), with the full formalization machinery existing in Lean 4 (Dvorak-
    Kolmogorov's Farkas/strong duality; leanprover/lp's untrusted-solver + kernel-checked-certificate pipeline);
    alternatives at the integrality gap: hard distributions (Kothari-RDS), discrepancy measures, LRAT refutation
    certificates (formal_ramsey's W(2,3) lower bound pattern). The proof-engineering edge (enumeration dies) and
    the combinatorial edge (duality required) are the same edge: past it, VERDICTS ARE DUALS.
  - RANDOM 3CNF: certificate-easy NO families are real (FKO 2006: poly-checkable UNSAT witnesses above m = c
    n^{1.4}; GKM22's smoothed extension below the spectral threshold) but NO technique certifies circuit-hardness
    of any of them: witness existence is orthogonal to SAT-decision circuit size; Mueller-Tzameret shows the lifts
    fail even at depth (TC0-Frege refutes what resolution cannot); the explicit frontier is 4n (TR26-260); the one
    shallow-model claim (TR25-124) was WITHDRAWN after Goldreich's dull-distribution objection. The restricted-NO
    window's price is at least the concrete-hard-instances problem (GKW: no function in P/NP/ENP known to require
    even 3.1n).
  - INVARIANT EXTRACTION: the certificate-to-invariant gap has the exact classical shape NP cap coNP versus P -
    FACTORING's home (MO 31821 census: factoring, discrete log, parity games, GI, knots, GapSVP - all
    dual-certificated, none with extractors; oracle worlds where P fails NP cap coNP via random permutations).
    Universally, extraction is equivalent to Cook-Reckhow (NP=coNP); per family it is NP-hard (Atserias-Muller);
    for EF automatization it is crypto-blocked (Krajicek-Pudlak 1998: EF not weakly automatable unless RSA
    insecure vs P/poly); and relativization is barren (Dose-Glaser: oracle worlds where NP cap coNP has NO complete
    sets). The Tseitin charge is the exception that proves the shape: a COMPLETED per-family invariant = the family
    is P-decidable = the leak. A robust NO family must have no closed-form NO-side invariant. LIVE RECEIPT of the
    failure mode: the van der Heijden parity-games P-claim (arXiv 2511.03752) withdrawn 22 Nov 2026 on a four-vertex
    counterexample.
  - FLAG DOWNGRADES (per reverser_flag_notice): two rooms returned constructs_set_A=true while their own text
    concluded no source constructs any antichecker - self-contradicting agent flags, downgraded to false/filter
    before integration.
Derived: past the kernel's enumeration edge, every verdict is a dual object; the dual objects exist as
  formalization machinery; the NO-family construction window's price is certified to be at least the concrete-hard-
  instances problem. No source constructs an explicit NP-verifiable (or IP-verifiable) antichecker set A over SAT
  truth tables for general circuits, realizes the ell-gap, or crosses Boolean P vs NP. Reversers named; none fired
  as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
