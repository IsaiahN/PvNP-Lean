from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a toy-witness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'EF p-boundedness frontier originals (Cook Reckhow 1971 a p-bounded proof system exists iff TAUT in NP iff NP = coNP so EF p-bounded implies NP = coNP and via Kannan implies NP not SIZE n ell for all ell hence P = NP or NP subset P poly would imply EF NOT p bounded the contrapositive; Haken 1985 resolution exponential for PHP; Ajtai 1988 1994 AC0 Frege superpolynomial; Pitassi Beame Impagliazzo 1993 and Krajicek Pudlak Woods 1995 exponential AC0 Frege; Krajicek Pudlak 1989 EF lower bounds unprovable in PV PV1; Cook Krajicek 2007 NP subset P poly corresponds to EF WITH ADVICE EF/O(1) not plain EF so the equivalence with NP subset P poly is a direction misread; Krajicek 2004 generator route conditional on Nisan Wigderson generator hardness; Krajicek 2012 only quadratic lower bounds known for Frege systems; Pich Santhanam FOCS 2019 lose lose; Pich Santhanam 2312.08163 Proposition 1 any general unconditional implication from proof complexity lower bounds to circuit lower bounds gives NEXP not P poly; Arteche Khaniki Pich Santhanam ICALP 2024 iEF conditional #P not FP/poly; Hsieh Jain Li Mathialagan 2026 EF lower bounds unprovable in PV1; Alekseev Gryaznov Pitassi Robere Shekhovtsov Tzameret Nov 2026 depth 3.5 AC0[2] Frege quasipolynomial the sharpest sub Frege progress)',
        'frontier: nothing above constant depth AC0 Frege; Frege only quadratic; EF none; EF lower bounds unprovable in PV1; an EF lower bound certifies only the CONSISTENCY of NP not coNP with PV; every strategy contains a circuit lower bound of comparable strength; the EF premise is DOWNSTREAM of NP not coNP (NP not coNP implies EF not p bounded) not an independent import; run 172 record correction: Cook 1975 direction was a misread; reversers EF lower bound claimed where only resolution or AC0 Frege exists, equivalence direction misread, conditional as unconditional',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; EF filters',
        'an ef-frontier result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'E hardness frontier originals (Mishra Santhanam ECCC TR26-260 Oct 2026 explicit 4n minus O(log n) lower bound against general B2 circuits via affine dispersers and gate elimination lineage Kloss Malyshev 2n Schnorr 2n Paul 2.5n Blum 1984 3n Demenkov Kulikov 2011 Find Golovnev Hirsch Kulikov 3 plus 1/86 n Li Yang STOC 2022 3.1n then 3.5n then 4n; Iwama Morizumi 2002 5n minus o n against U2 only the XOR-free basis Lachish Raz 4.5n; Amano Tarui mixed function with U2 complexity 5n caps the technique; Shannon 1949 counting 2n over n gates for a random function Lupanov 1 plus o 1 2n over n upper bound unknown even for NP or EXP functions; Williams JACM 2014 NTIME 2n not ACC poly ENP not ACC 2 n o1 E only depth d tradeoffs E not ACC0 open; Murray Williams 2018 easy witness for NQP NP conditional on 2 eps n circuit analysis algorithms nobody has; IW97 E hardness 2 n eps implies P BPP one direction only; Tell TR18-003 prBPP prP implies NTIME n omega(1) not P poly with NP not P poly the hard ceiling; Allender Koucky self reducibility n 1 plus eps amplification NC1 type only for SAT would first require P NP; Razborov Rudich CONSTRUCTIVITY is the failing leg at crypto thresholds largeness is free up there; Chow discrimination almost natural; Miles Viola AES inspired candidates conjectured 2n hardness no proofs)',
        'explicit frontier 4n minus O log n against general circuits 5n only over U2 a basis conflation reverser; the explicitness gap 4n explicit versus 2n over n existence is a 2n over n squared chasm unknown even for EXP; the O4 premise E hard for subexponential circuits 2 n eps sits ABOVE every known technique gate elimination capped near 5n counting non constructive constructivity barred by Razborov Rudich at crypto thresholds; no conditional route reaches O4 the algorithmic method tops out at ENP NQP and derandomization back propagates only to barely superpoly nondeterministic; the largest single import on offer; reversers restricted class as general 5n as general counting as construction conditional as unconditional',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness filters',
        'an e-hardness-frontier result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'OWF crypto originals (Impagliazzo 1995 five worlds Algorithmica Heuristica Pessiland Minana Cryptomania OWF existence separates the first three from the last two and is strictly stronger than P not NP; Impagliazzo Luby 1989 almost all classical crypto implies OWFs; HILL 1999 OWF iff PRG; Diffie Hellman 1976 candidates not proofs factoring and discrete log broken by Shor quantumly SHA and SPN candidates Miles Viola 2015 assuming the security of our candidates lattice SIS LWE reductions still assume unproven worst case lattice hardness; Bogdanov Trevisan 2006 worst case to average case for NP open and not bridgeable by relativizing techniques; Liu Pass 2020 OWF iff mild average case hardness of K t meta complexity exchange rates are distance measures not bridges; Impagliazzo Rudich 1989 relativized world with P not NP and NO OWFs so not black box recoverable; Quantum Pessiland 2026 NP hard on average still no OWFs; Kretschmer Qian Tal STOC 2025 oracle with P NP yet quantum trapdoor OWFs classical Algorithmica quantum Cryptomania; Morimae Shirakawa Yamakawa ICALP 2026 iO plus infinitely often NP worst case hardness implies OWFs again a superset premise)',
        'the debit prices three ways: SUPERSET PREMISE importing OWF existence imports the conclusion plus the whole symmetric crypto closure zero independence left in the frame; WRONG ATOM no candidate has a one wayness proof two are quantum broken and the atom is not recoverable from P not NP; TECHNIQUE DEBIT in an OWF world naturalizing lower bound proofs are self defeating; relativization runs BOTH directions; reversers candidate as proven average case evidence as worst case proof superset premise as independent route',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; crypto filters',
        'an owf-crypto result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Independence state of art originals (Aaronson 2003 Is P versus NP formally independent P not NP is Pi2 well approximated by Pi1 sentences the KOR Ben David Halevi trap independence from PA plus Pi1 would force every Pi1 sentence implying P not NP to be false or unprovable probably impossible with current techniques; Aaronson 2016 open problems ZF independence would be historically unprecedented unlike any known independence proof five classes; Razborov 1995 unprovability of circuit lower bounds in S2 2 alpha and S2 1 alpha CONDITIONAL on strong PRGs the direction is NON REFUTABILITY of lower bounds not unprovability of P not NP; Ben David Halevi 1992 deflationary if P not NP were independent of PA then NP has extremely close to polynomial deterministic upper bounds almost P NP and their earlier P NP unprovability claim was withdrawn; Oliveira 2025 meta mathematics census the live program is bounded arithmetic PV1 does not prove P subset SIZE n k unconditional Krajicek Oliveira 2017 PV1 cannot feasibly prove P NP is a weakening; Krajicek forcing with random variables 2004 2011 pseudofinite models delivered bounded arithmetic independence only never PA or ZFC; Honzik 2026 Shoenfield absoluteness P not NP is Pi2 arithmetical absolute across transitive inner models forcing cannot decide it nonstandard models required and no candidate method beyond Godel self reference is known; Gasarch Dorais P vs NP is Delta 1 1 definable absolute for inner models and Baker Gill Solovay is not relevant to ZFC independence)',
        'no unprovability result for unrelativized P vs NP from PA ZFC or PV exists unconditional or conditional; the indeterminacy case has exactly ONE live program (forcing with random variables in bounded arithmetic) which has never crossed to the Boolean question; an independence receipt would be a receipt ABOUT the question not a verdict and by Ben David Halevi it would force almost P NP commitments; reversers relativized independence as unrelativized, conditional unprovability as absolute, weak theory unprovability as independence from mathematics',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; independence filters',
        'an independence-frontier result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = ('general circuits open even at toy n, exact catalogs complete only to n=4); conditional A only under NC1/feasible anticheckers')
new = ('general circuits open even at toy n, exact catalogs complete only to n=4); + run 178 import-pricing: '
       'EF premise is downstream of NP not coNP with nothing above constant depth and every route already containing '
       'a circuit lower bound (no discounted premises around the frontier), explicit E-hardness frontier 4n-O(log n) '
       'over B2 (5n is U2 only) against the 2^n/n existence chasm unknown even for EXP, the crypto import is a superset '
       'premise debited three ways, and independence has one live program (bounded arithmetic) with Shoenfield '
       'absoluteness blocking forcing; conditional A only under NC1/feasible anticheckers')
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 178: the import scenarios priced (30 Nov 2026)
 - EF frontier: nothing above constant depth; Frege quadratic; EF none and unprovable in PV1; the premise is
   downstream of NP!=coNP (correction to run 172's Cook-1975 line); every route contains a circuit lower bound
   (Pich-Santhanam Proposition 1 barrier + lose-lose).
 - E-hardness frontier: explicit record 4n-O(log n) over B2 (Mishra-Santhanam 2026); 5n is U2-only; Shannon's
   2^n/n existence unknown even for EXP; the O4 premise (2^{n^eps} in E) sits above every technique; no
   conditional route reaches it (Tell's ceiling).
 - Crypto: the OWF import is a superset premise, debited three ways (imports the conclusion + closure; wrong
   atom; technique confiscation). Relativization runs both directions.
 - Independence: no unprovability result for unrelativized P vs NP exists (unconditional or conditional); the
   indeterminacy case has one live program (bounded arithmetic forcing); an independence receipt is about the
   question, not a verdict, and carries almost-P=NP commitments (Ben-David-Halevi).
Derived: no discounted premises around the frontier - every import costs the wall it moves. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 178 CLOSED with four WATSON-derived import-pricing rooms (EF frontier / E-hardness frontier / OWF crypto /
independence state of the art):
  - EF FRONTIER: superpoly proof-size lower bounds exist for resolution (Haken 1985), AC0-Frege (Ajtai 1988;
    PBI 1993 exponential; depth-3.5 AC0[2]-Frege quasipolynomial, Alekseev et al. NOV 2026 - the sharpest current
    data point) - and NOTHING above constant depth: Frege has only quadratic bounds (Krajicek 2012), EF has NONE,
    and EF lower bounds are unprovable in PV/PV1 (Krajicek-Pudlak 1989; Hsieh et al. 2026 confirm). An EF lower
    bound certifies only the CONSISTENCY of NP!=coNP with PV (Cook-Krajicek 2007). DIRECTION CORRECTIONS: (a)
    run 172's "Cook 1975 derives P!=NP from EF not p-bounded" was a misread - Cook-Reckhow gives EF p-bounded
    => NP=coNP, so the implication runs the OTHER way: NP!=coNP IMPLIES EF not p-bounded (the premise is
    downstream of the known high-value contact, not an independent import); (b) "EF p-bounded iff NP subset
    P/poly" is false - the non-uniform collapse corresponds to EF WITH ADVICE (EF/O(1), Cook-Krajicek Thm 6.8).
    Pich-Santhanam Proposition 1: any general unconditional PC=>CC implication would give NEXP not P/poly
    outright - so even certifying the BRIDGE costs the frontier. THE RULE: no strategy avoids the import - the
    wall can only be moved by paying for it, and the payment IS the proof. Third independent confirmation of
    "no discounted premises" (after Kabanets-Cai and the derandomization equivalence).
  - E-HARDNESS FRONTIER: the explicit record against GENERAL circuits (B2 basis) is 4n-O(log n) (Mishra-
    Santhanam ECCC TR26-260, Oct 2026, affine dispersers + gate elimination; lineage Kloss-Malyshev/Schnorr 2n,
    Paul 2.5n, Blum 1984 3n, Li-Yang 3.1n, 3.5n, 4n). The 5n-o(n) record is U2-ONLY (XOR-free basis; Iwama-
    Morizumi 2002; Amano-Tarui cap the technique) - quoting it as "general circuits" is a basis-conflation
    reverser (and corrects run 178's own stamp question). Shannon counting gives 2^n/n for a RANDOM function -
    unknown even for NP or EXP functions; the explicitness gap is a 2^n/n^2 chasm. The O4 premise (explicit
    f in E with circuit complexity 2^{n^eps}) sits ABOVE every known technique: gate elimination is structurally
    capped near 5n on the mixed functions it consumes; counting is non-constructive; at crypto thresholds
    CONSTRUCTIVITY (not largeness - a correction to earlier glosses) is the failing leg per Razborov-Rudich.
    No conditional route reaches O4: Williams' method tops out at ENP/NQP vs ACC-based classes; Tell 2018 shows
    even full derandomization back-propagates only to NTIME[n^{omega(1)}] not P/poly, with NP not P/poly as the
    hard ceiling. The O4 import is the largest single import on offer in this closure.
  - OWF CRYPTO: the debit prices three ways - (1) SUPERSET PREMISE: OWF existence contains the conclusion
    (OWF => P!=NP, via Cavalar et al. 2025 verbatim) plus its whole closure (HILL: OWF iff PRG; Impagliazzo-Luby:
    nearly all classical crypto implies OWFs; Liu-Pass: the meta-complexity exchange rates are exact) - zero
    independence left in the frame; (2) WRONG ATOM: no candidate (factoring, discrete log - both Shor-broken -
    SHA/SPN per Miles-Viola "assuming the security of our candidates", lattice SIS/LWE whose reductions still
    assume unproven worst-case lattice hardness) has a one-wayness proof, and Impagliazzo-Rudich show OWFs are
    not black-box recoverable from P!=NP; (3) TECHNIQUE DEBIT: in an OWF world, naturalizing lower-bound proofs
    are self-defeating (Williams). Relativization runs BOTH directions (Kretschmer-Qian-Tal STOC 2025: P=NP with
    quantum trapdoor OWFs; Quantum Pessiland 2026: NP hard on average, still no OWFs). Worst-case to average-case
    for NP is open and provably not bridgeable by relativizing techniques (Bogdanov-Trevisan).
  - INDEPENDENCE: NO unprovability result for unrelativized P vs NP from PA, ZFC, or PV exists - unconditional
    OR conditional. Razborov 1995 is non-REFUTABILITY of circuit lower bounds in S2^2(alpha)/S2^1(alpha),
    conditional on strong PRGs - a direction often garbled. Ben-David-Halevi 1992 (KOR variant): PA-independence
    of P!=NP would imply NP has extremely-close-to-polynomial upper bounds - "almost P=NP" - so the independence
    receipt is NOT neutral; their own earlier P=NP-unprovability claim was withdrawn. Aaronson 2003/2016: ZF-
    independence would be historically unprecedented and unlike any known proof. Shoenfield absoluteness blocks
    forcing (P!=NP is Pi2 arithmetical, absolute across transitive inner models - Dorais/Gasarch: BGS "is not
    relevant to ZFC independence"). The indeterminacy case has exactly ONE live program (Krajicek forcing with
    random variables; Atserias-Muller; Bydzovsky-Muller; Honzik 2026) - bounded arithmetic only, goal (star)
    "far from reaching" (Oliveira 2025). The one unconditional nugget: PV1 does not prove P subseteq SIZE[n^k]
    (Krajicek-Oliveira 2017).
  - PLUS the vp-vnp import event (recorded separately, kernel verification pending) and the corrected-again
    configuration model (68/256, a8=>not a2 wired in, lever uniqueness survives with A7 the sole itemized lever).
Derived: every import scenario now has a PRICE, and all prices are the frontier itself - the algebraic artifact
  is the first frame where a price was PAID (kernel pending). No source constructs an explicit NP-verifiable
  antichecker set A over SAT truth tables for general circuits, realizes the ell-gap, or crosses Boolean P vs NP.
  Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises,
  no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
