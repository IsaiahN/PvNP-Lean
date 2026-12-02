from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'an interactive-verification result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    (
        'IP formalization originals (Khaniki FOCS 2024 the soundness of the sum check protocol formalized in S1_2 '
        'plus 1-EXP used by Arteche Khaniki Pich Santhanam ICALP 2024 whose propositional counterpart is implicit '
        'Extended Frege iEF bounded arithmetic counterpart V1_2; the reason one cannot feasibly talk about #SAT '
        'directly in EF or S1_2 unless FP = #P so the standard formulation needs the stronger theory; Je_rabek 2007 '
        'APC1 = PV1 + dWPHP(PV) formalizes BPP APP MA AM soundness; Je_rabek 2004 dWPHP(PV) over S1_2 equivalent to '
        'Boolean functions of exponential circuit complexity so the seed counting embeds the static gate; Atserias '
        'Tzameret STOC 2025 feasible Schwartz-Zippel formalizable in S1_2 with the counting corollaries PIT hitting '
        'sets EQUIVALENT to dWPHP(PV) over S1_2; CLOW STOC 2026 APX1 the cheapest certified currency for union bound '
        'error reduction Schwartz-Zippel and Yao still an approximate counting oracle theory above PV1; only the MA '
        'soundness side formalized anywhere the prover completeness side of IP = PSPACE unformalized and named an '
        'open problem by AKPS)',
        'the interactive gate is certified and DISCHARGED at S1_2 plus 1-EXP / iEF (a theorem, Khaniki 2024) where '
        'the static gate was the OPEN top rung (NP = coNP); dearer in theory strength but an executed formalization; '
        'the seed counting embeds the hard function wall verbatim; reversers approximate counting assumed in bare '
        'S1_2, completeness claimed with soundness, seed-free read from seed-counting formalizations',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; formalization filters',
        'an ip-formalization result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'No counterexample interpretation originals (Krajicek 1992 NCI and interactive computation origin; Krajicek '
        'CSL 2010 Herbrand Student Teacher counterexample driven computation the seed free quantifier structure; '
        'KPT theorem Krajicek Oliveira 2017 every PV theorem of the form forall w exists u forall v A unfolds into '
        'finitely many p-time terms; Je_rabek 2004 the MFRP certificate smallness of the bad seed set is an '
        'EXISTENTIAL SURJECTION CERTIFICATE exists C forall bad w exists v j i C(v,j) = w,i definable in PV - most '
        'is never counted; the sum check soundness certified SEED FREE in bare PV: a false claim forces a nonzero '
        'degree d difference polynomial, accepting seeds lie in Roots(h) x F m-1, at most d roots enumerable by '
        'brute force over a poly size field so the covering map is p-time constructible - a forall P exists C forall '
        'seed KPT shape statement; Je_rabek 2021 Sipser coding lemma hashing; class level AM soundness needs APC2 '
        '(Sipser hashing lemma) so the PV route is per protocol algebra specific not a class principle; Krajicek '
        '2021 TPV holds the PCP theorem and NP completeness of SAT seed free but dWPHP is NOT provable in TPV and '
        'the unprovability of dWPHP in TPV implies P not NP; Rabin Miller bad seeds in a proper subgroup smallness '
        'witnessed by coset multiplication a genuine no counting certification)',
        'the stamped price question resolves BOTH ways on different formulations: the #SAT formulation of sum check '
        'soundness prices at S1_2 plus 1-EXP (room 1) but the KPT covering-certificate formulation prices at bare PV '
        'seed free - per protocol algebra specific (roots enumerable over poly fields); the union bound is NOT '
        'available in bare PV every use needs a constructed covering witness; reversers NCI read as eliminating '
        'randomness, special case claimed for general protocols, union bound assumed in bare PV, SGL in PV',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certificate-formulation filters',
        'an nci-formalization result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Counting notch invariance originals (Mueller Pich TR17-144 constructive lower bounds land in APC1 parity '
        'AC0 mod q AC0 p k clique monotone at log n; Pich Santhanam 2312.08163 the antichecker route stalls at the '
        'APC1 feasible MinMax an explicit unproved gap; Je_rabek 2007 two sided padded surjections counting without '
        'counting X approximately s with error slack sparse set counting IMPOSSIBLE in this setup needs APC2; '
        'Je_rabek 2004 dWPHP(PV) over S1_2 EQUIVALENT to exponential circuit complexity existence; Krajicek 2021 '
        'under SAT in SIZE n d the truth table function tt from circuits to tables IS a surjection so dWPHP is '
        'unprovable in PV1 - THE NOTCH AND THE BOOLEAN LOWER BOUND ARE THE SAME WALL in two vocabularies; CLOW STOC '
        '2026 the calibrated profile worst case parity AC0 actually formalizes in PV1 deterministic restrictions '
        'replace counting average case sits at the new APX1 tied to prBPP prP only surjection refuting counting sits '
        'at APC1 = PV1 + rWPHP(PV); LossyCode range avoidance TFNP captures the forall Sigma b 1 fragment of APC1 '
        'avoidance is counting without counting; Je_rabek JLC 2007 sPHP iPHP rWPHP variants mutually independent so '
        'the notch is an AXIS of surjection principles not one schema)',
        'the invariance holds at the WALL level: every route whose witness certification must refute a PV computable '
        'surjection prices at the same notch and the notch content IS the hard function existence - the counting '
        'notch and the circuit lower bound are one wall in two vocabularies; the profile is calibrated PV1 worst '
        'case explicit, APX1 probabilistic, APC1 surjection crossing; reversers PV1 claimed where APC1 used post '
        'CLOW, WPHP variants conflated, one route landing read as another',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; notch filters',
        'a notch-invariance result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Minimum randomness originals (Goldwasser Sipser STOC 1986 both definitions would collapse to NP if no coins '
        'were flipped verbatim so a ZERO randomness IP for UNSAT IS an NP machine for UNSAT hence NP = coNP '
        'randomness is essential unless NP = coNP; Boppana Hastad Zachos 1987 coNP subset AM implies PH collapses to '
        'Sigma2 cap Pi2; Zachos Furer 1987 the probabilistic quantifier exists plus for most as the seed pool '
        'majority test; Klivans van Melkebeek 1998 AM to subexponential nondeterministic proofs under SAT oracle '
        'circuit lower bounds an import shrinking the seed dependent object; Zoo AM = NP only under 2 omega n '
        'nondeterministic circuit lower bounds MV99 KM99; coNP subset AM polylog ROUNDS collapses EH SS04 PV04 a '
        'rounds claim not a seed claim; Je_rabek 2007 the exact randomness to theory boundary poly seed pool '
        'formalizes in bare PV by enumeration exponential needs dWPHP import; no unconditional minimum randomness '
        'lower bound known the question strictly weaker than NP = coNP at every positive randomness level)',
        'the seed pool IS the formalization budget poly pool PV enumerable exponential pool dWPHP import; the '
        'deterministic endpoint is exactly the COLLAPSE leaf in protocol clothing; the sum check sits on the '
        'exponential side of the pool but the KPT covering route sidesteps counting per protocol; reversers log seed '
        'protocols assumed existing, GNI in AM read as coNP subset AM, deterministic triviality misstated, polylog '
        'rounds read as polylog randomness',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; randomness-budget filters',
        'a minimum-randomness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'with no known source verifying antichecker labels interactively (this cut product); conditional A only under NC1/feasible anticheckers'
new = ('with no known source verifying antichecker labels interactively (this cut product); + run 182 the new gate '
       'priced: sum-check soundness is formalized at S1_2+1-EXP/iEF (Khaniki FOCS 2024 - a theorem, where the static '
       'gate was the open top rung) AND its content certifies SEED-FREE in bare PV via the KPT covering-certificate '
       'form (per-protocol: the algebraic roots are enumerable over poly fields), the counting notch is an AXIS '
       '(refuting a PV-computable surjection) whose content IS the hard-function existence - the notch and the circuit '
       'lower bound are one wall in two vocabularies (Jerabek 2004, Krajicek 2021), and the deterministic endpoint of '
       'protocol soundness is exactly NP=coNP (Goldwasser-Sipser verbatim); conditional A only under NC1/feasible anticheckers')
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 182: the new gate priced (heartbeat, 30 Nov 2026)
 - IP formalization: sum-check soundness formalized at S1_2+1-EXP / iEF (Khaniki FOCS 2024) - dearer in theory
   strength than the static gate but DISCHARGED (a theorem) where the static gate was the open top rung (NP=coNP);
   only the MA-soundness side; prover power is AKPS's named open problem.
 - NCI: the soundness content ALSO certifies seed-free in bare PV via the KPT covering-certificate form - a false
   claim forces a nonzero difference polynomial whose roots are enumerable over a poly field, so the covering map is
   p-time constructible; per-protocol (algebra-specific), not a class principle (class-level AM needs APC2).
 - Notch invariance: the notch is an AXIS (refuting a PV-computable surjection); its content IS hard-function
   existence (Jerabek 2004 equivalence; Krajicek 2021: under SAT in SIZE(n^d) tt IS a surjection) - the counting
   notch and the circuit lower bound are ONE WALL in two vocabularies; calibrated profile PV1 / APX1 / APC1.
 - Minimum randomness: the seed pool is the formalization budget; the deterministic endpoint is exactly NP=coNP
   (Goldwasser-Sipser verbatim); randomness is essential unless the collapse leaf holds.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 182 CLOSED with four WATSON-derived rooms pricing the new gate (IP formalization / no-counterexample
interpretation / counting-notch invariance / minimum randomness of sound protocols):
  - THE GATE IS DISCHARGED, TWICE OVER, AT DIFFERENT LEVELS: (1) the standard #SAT formulation of sum-check
    soundness is formalized in S1_2+1-EXP / iEF (Khaniki FOCS 2024, deployed by AKPS ICALP 2024) - DEARER in theory
    strength than the static gate but an EXECUTED formalization, where the static gate (p-bounded proof system) was
    the OPEN top rung (NP=coNP); only the MA-soundness side is formalized - prover power is AKPS's named open
    problem. (2) The NCI route: the soundness CONTENT certifies SEED-FREE IN BARE PV via the KPT covering-certificate
    form - a false claim forces a nonzero degree-d difference polynomial; accepting seeds lie in Roots(h) x F^{m-1};
    the at most d roots are enumerable by brute force over a poly-size field; so the covering map (the MFRP
    certificate) is p-time constructible: a forall-Prover-exists-C-forall-seed statement in bare PV. Per-protocol
    (algebra-specific): class-level AM soundness still needs APC2 (Sipser hashing). The stamped three prices resolved:
    (a) APC1-invariance holds at the class level, (b) NCI seed-free is REALIZED for the sum-check specifically,
    (c) the standard formulation is dearer (1-EXP) because #SAT cannot be stated below it.
  - THE NOTCH IS AN AXIS, AND IT IS THE WALL: every witness-certification route that must refute a PV-computable
    surjection prices at the same notch; Je_rabek 2004: dWPHP(PV) over S1_2 is EQUIVALENT to the existence of
    exponentially-hard Boolean functions; Krajicek 2021: under SAT in SIZE(n^d) the truth-table function tt IS a
    surjection, making dWPHP unprovable in PV1 - THE COUNTING NOTCH AND THE CIRCUIT LOWER BOUND ARE ONE WALL IN TWO
    VOCABULARIES. The calibrated profile (CLOW STOC 2026): PV1 for worst-case explicit witnessing, APX1 for
    probabilistic, APC1 for surjection-crossing; LossyCode (range avoidance, TFNP) captures APC1's forall-Sigma-b-1
    fragment - avoidance is counting without counting. WPHP variants are mutually independent (Je_rabek JLC 2007) -
    the axis is a family of surjection principles, not one schema.
  - MINIMUM RANDOMNESS: the seed pool IS the formalization budget (poly pool: PV enumerable; 2^{poly} pool: dWPHP
    import; Je_rabek 2007). The deterministic endpoint is EXACTLY NP=coNP (Goldwasser-Sipser verbatim: both
    definitions collapse to NP if no coins are flipped) - the minimum-randomness question at zero randomness is the
    COLLAPSE LEAF in protocol clothing. Filters: coNP subset AM => PH collapses to Sigma2 cap Pi2 (BHZ87); AM=NP only
    under 2^{Omega(n)} nondeterministic circuit lower bounds; no unconditional minimum-randomness lower bound exists.
  - NET FOR THE O1 BUILD: the verification/provability components are now fully mapped at their cheapest levels -
    the IP-verifiable NO labels are certified twice (S1_2+1-EXP for the standard formulation; bare-PV via the KPT
    covering form for the algebraic content); what REMAINS for the build is exactly the two non-verificational
    premises: the NO-point family's circuit-hardness (run 181's open window) and the generator construction
    (P3/P4, the frontier-priced imports). The contact object's spec has no remaining unpriced formalization
    obligations.
  - Reversers: NCI read as eliminating randomness (it reformulates the seed quantifier into an existential covering
    certificate - the good seed need not be FINDABLE, which is precisely what dWPHP-failure shows); special-case PV
    formalizations claimed for general protocols; the union bound assumed in bare PV; WPHP variants conflated;
    seed-free read from seed-counting formalizations; GNI in AM read as coNP subset AM. No source constructs an
    explicit NP-verifiable (or IP-verifiable) antichecker set A over SAT truth tables for general circuits, realizes
    the ell-gap, or crosses Boolean P vs NP. Circle unchanged: one composition, eight rules, four open premises,
    no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
