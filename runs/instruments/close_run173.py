from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'an antichecker-construction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Hardness randomness route originals (Nisan Wigderson 1994 JCSS design stretches short random seed using hard function nearly disjoint subsets equivalence lower bounds and pseudorandomness; Impagliazzo Wigderson STOC 1997 P BPP unless E subexponential circuits hard core XOR amplification expander walks N W designs conditional; Lipton Young STOC 1994 restated Muller Pich Thm 4.12 Q sigma b defined if Q restricted inputs y less 2 n not decidable circuits n ell then lb_A Q n k tautological antichecker A n size n ell; Impagliazzo 1995 five worlds Heuristica worst case intractable average tractable hard instances exist finding them intractable; Muller Pich TR17-144 antichecker sequence polynomially bounded lb_A tautologies exponentially more succinct PV witnessing functions all constructions conditional or non uniform no explicit A n for SAT; Pich Santhanam TR23-199 stacked conditional atoms hard h prime E OWF from NP S1 2 provability witnessing function; Kabanets Impagliazzo 2003 derandomizing PIT equivalent NEXP circuit lower bounds bidirectional dependency; IKW easy witness NEXP subset P poly implies NEXP MA no derandomization MA unless NEXP hard Boolean function)',
        'chain of imports E hardness atom amplification N W design PRG derandomization for Q SAT imported hardness is the wall itself circular ell gap Heuristica find hard instances intractable reversers conditional as unconditional importing equivalent hardness PRG existence as generator',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional chains filters',
        'a hardness-randomness-route result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'MCSP route originals (Kabanets Cai STOC 2000 ECCC TR99-045 MCSP unlikely in P or P poly natural NP completeness proof of MCSP implies E superpolynomial lower bounds; Murray Williams CCC 2015 not NP hard under n 1/2 eps projections NP hardness under AC0 would imply NP not P poly and E not io SIZE 2 delta n general poly would give EXP not NP cap P poly EXP not ZPP; Hirahara FOCS 2022 NP hardness learning programs partial MCSP MKTP star conditional Kolmogorov no small program knows many random functions non relativizing randomized; Ilango FOCS 2023 SAT reduces MCSP random oracle P poly vertex cover hypergraphs heuristic hash instantiation; Mazor Pass CCC 2024 Gap MCSP not Levin NP complete Obfustopia iO; Hirahara Ilango FOCS 2025 NIWI coNP subexp nondeterministic circuits P NP poly 2 n n three assumptions first evidence MCSP not coNP; Allender LATA 2020 SZK hardness 2 n 3 versus 2 n n2 window magnification obstacles)',
        'truth table witness maximally wide minimally succinct budget asymmetry Kabanets Cai efficient analyzer reads hard truth tables mints certificates import candidates natural reduction provably absent random oracle heuristic randomized partial only three heavy assumptions reversers easiness as lower bound tool reduction claimed natural hardness assumed established',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MCSP conditional filters',
        'an mcsp-route result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Uniform refuter originals (Chen Jin Santhanam Williams FOCS 2021 constructive separation refuter efficient algorithm finds counterexamples per C algorithm uniform version one bad instance depends on algorithm given making weak lower bounds constructive implies breakthroughs P NP polylogtime uniform AC0 quasipoly refuter for MCSP would BE P NP Theorem 1.7; Gutfreund Shaltiel Ta-Shma CCC 2005 three formulas witness error non black box search to decision conditional on solver failing; Vereshchagin TR11-167 error probability 1/3 assume NP not BPP; Santhanam ironic complicity TR12-084 Levin search meta algorithm composes log n candidates refutes composed machine infinitely often; Williams STOC 2010 improving exhaustive search implies superpolynomial lower bounds NEXP not P poly LOGSPACE not NP natural NP BPP problems; Oliveira Pich Santhanam antichecker lemma NP subset Circuit poly implies circuits print S f anti checker hypothesis disproven locality barrier; Chen Jin Williams STOC 2020 explicit obstruction poly time A outputs list x i f x i every S formula inconsistent explicit obstruction n 2 eps iff all polynomial iff E not 2 o n formulas; Santhanam CCC 2023 uniform lower bounds circuit sampling tasks necessary to separate NP P; Chen Tell Williams TR23-105 refutation equivalent derandomization)',
        'per algorithm refuters conditional per algorithm not per closure uniform refuter IS P NP in witness form explicit obstruction algorithm independent sharp threshold n2 below unconditional polynomial size equivalent breakthrough Levin search composes refutes one machine reversers per algorithm as closure wide conditioned failure unconditional non black box as uniform',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; sharp threshold conditional filters',
        'a uniform-refuter result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Learning route originals (Carmosino Impagliazzo Kabanets Kolokolova CCC 2016 best paper natural lower bounds imply learning algorithms same class BPP natural iff randomized compression quasipoly MQ AC0 p open SAT P poly; Razborov Rudich natural property largeness 1 o 1 constructivity efficient truth table usefulness fails small circuits PRG conjecture no natural property distinguishes; Angluin 1988 queries membership equivalence subset superset disjointness exhaustiveness adversary 2 n minus 1; Fortnow Klivans COLT 2006 efficient learner for C yields lower bound against C EXP NP not P poly; Klivans Kothari Oliveira CCC 2013 exact learnable membership equivalence DTIME n omega mistake bounded average case; Oliveira Santhanam CCC 2017 dichotomy learnability C poly iff no exponentially secure PRFs P natural useful C 2 n eps implies ZPEXP not C poly; Khaniki Pich Sokolov CCC 2026 EF provability condition anticheckers NP not Circuit n ell fixed ell; Rajgopal Santhanam 2025 BPE poly not weakly learned PH collapse NP hard learning NP poly black box)',
        'altitude brake transference lands above learner EXP NP ZPEXP BPE never NP witness brake learner compression step is RR distinguisher natural proof different coat reversers learner as lower bound equivalence as construction natural property hidden in learner',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional equivalences filters',
        'a learning-route result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'antichecker-construction/ef-provability/natural-proofs-circumvention/nonrelativizing-techniques: the proof obligations are constructible, EF-provable, barrier-evading, non-uniform existence vs explicit generator is the gap, one real crossing exists (NEXP not ACC0, class far above frontier), EF room flag downgraded to filter (double-conditional); conditional A only under NC1/feasible anticheckers'
new = 'antichecker-construction/ef-provability/natural-proofs-circumvention/nonrelativizing-techniques: the proof obligations are constructible, EF-provable, barrier-evading, non-uniform existence vs explicit generator is the gap, one real crossing exists (NEXP not ACC0, class far above frontier), EF room flag downgraded to filter (double-conditional); + hardness-randomness-route/mcsp-route/uniform-refuter/learning-route: four construction routes all hit one wall (Kabanets-Cai easy natural property breaks PRGs), imports import the wall itself for SAT, refuters are per-algorithm, learners overshoot NP, witness and separation are the same object at polynomial size; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 173: constructing the antichecker generator (30 Nov 2026)
Four construction routes, one wall.
 - Hardness-randomness: chain of imports (E-hardness atom, XOR amplification, N-W design, PRG); for Q=SAT the
   imported hardness IS the wall; ell-gap = Impagliazzo's "finding hard instances is itself intractable".
 - MCSP: witness format real (MCSP* partial truth tables), but the import is the hard function; projections
   blocked; Levin reductions closed in Obfustopia.
 - Uniform refuter: per-algorithm refuters conditional; the closure-wide object IS the separation; sharp
   threshold: unconditional witnesses below n2, polynomial-size equivalent to breakthrough.
 - Learning: altitude brake (hard functions land above NP) and witness brake (learner = natural proof in a coat).
Convergence: all four hit the Kabanets-Cai wall - an efficient hardness-certifying test is an easy natural
property breaking PRGs. Witness and separation are the same object at polynomial size. Reversers named; none
fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 173 CLOSED with four WATSON-derived construction-route rooms (hardness-randomness / MCSP / uniform refuter / learning):
  - HARDNESS-RANDOMNESS: the route is a chain of imports — (1) an explicit E-function with circuit complexity
    2^{Omega(n)} (never proven; a different frame's atom), (2) Impagliazzo's XOR/hard-core amplification to average-case
    2^{Omega(n)}, (3) the Nisan-Wigderson (k,m)-design converting the hard function into a PRG fooling subexponential
    circuits, (4) derandomization: P=BPP. The debit: the conclusion holds only in worlds where the imported atoms are
    true, and Kabanets-Impagliazzo shows the dependency is bidirectional (derandomizing PIT is essentially equivalent to
    NEXP circuit lower bounds). For Q=SAT the Lipton-Young import is the wall itself — the required atom IS
    SAT_n not in Circuit[n^ell], the separation being witnessed. The ell-gap is Impagliazzo's own sentence: "there exist
    hard instances of NP problems, but to find such hard instances is itself an intractable problem."
    Reversers conditional-as-unconditional, importing equivalent hardness, PRG existence as generator.
  - MCSP: the witness object is a full truth table (N=2^n) — maximally wide, minimally succinct. Kabanets-Cai: an
    efficient analyzer would read hard functions' truth tables and mint certificates (no strong PRGs, EXP not P/poly),
    so the E-wall stands unless imported. Murray-Williams: MCSP not NP-hard under n^{1/2-eps}-time projections; even
    poly-time NP-hardness would give EXP not ZPP. Mazor-Pass: GapMCSP not Levin-NP-complete in Obfustopia (iO).
    Progress: Hirahara's MCSP* (partial truth tables with don't-care stars — an NP-verifiable witness format) is NP-hard
    under randomized reductions, non-relativizing, via conditional Kolmogorov complexity ("no small program can know many
    random functions"); but the stars are load-bearing and the derandomization assumption is itself a lower-bound import.
    Hirahara-Ilango FOCS'25: NP-hardness under three heavy assumptions (NIWI, coNP subexp nondeterministic circuits,
    P^{NP/poly} requires 2^n/n circuits) — the hard-function wall moved by hand from E to P^{NP/poly}. Reversers
    easiness-as-lower-bound-tool (never fired; the SZK window sits at 2^n/3 vs 2^n/n^2), reduction claimed natural
    (random-oracle, heuristic), MCSP hardness assumed established.
  - UNIFORM REFUTER: CJSW's "uniform version" still takes the algorithm's code as input and outputs one bad instance
    depending on it; the algorithm-independent object is the explicit obstruction (antichecker set). Chen-Jin-Williams
    sharp threshold: explicit obstructions exist unconditionally against n^{2-eps}-size formulas, and an obstruction
    against ALL polynomial-size formulas is EQUIVALENT to E not having 2^{o(n)}-size formulas — a breakthrough.
    Santhanam's Levin-search composition refutes one composed meta-algorithm infinitely often, not all of P.
    Chen-Tell-Williams: refuting a class is equivalent to derandomizing it. So the uniform refuter IS P!=NP in witness
    form, not a route to it. Reversers per-algorithm as closure-wide, conditioned failure as unconditional, non-black-box
    access as uniform construction.
  - LEARNING: the double implication (natural lower bound <=> learning algorithm, CIKK Theorem 1.1; learning C =>
    lower bound against C, Fortnow-Klivans) is real but both ends stall: the ALTITUDE brake — every transference
    manufactures the hard function ABOVE the learner (EXP^NP, DTIME(n^{omega(1)}), ZPEXP, BPE), never in NP; the
    WITNESS brake — an efficient membership-query learner for a strong class contains, as its compression step,
    exactly a Razborov-Rudich efficient truth-table distinguisher (Oliveira-Santhanam's dichotomy makes the identity
    literal: non-trivial learning for C[poly] iff no exponentially secure PRFs in C[poly]). Rajgopal-Santhanam:
    BPE/poly cannot be weakly learned, unconditionally; and NP-hardness of learning NP/poly would collapse PH.
    Reversers learning claimed as lower-bound proof (affirming the consequent, hard function parked in EXP^NP),
    equivalence claimed as construction (existence characterizations transfer nothing), natural property hidden in
    the learner.
CONVERGENCE: four routes, one wall — the Kabanets-Cai object (an efficient hardness-certifying test is an easy
  natural property and breaks strong PRGs). Every route either imports hardness stronger than what it witnesses,
  overshoots NP, or stays per-algorithm and conditional. The sharp-threshold theorem (Chen-Jin-Williams) shows this
  is structural, not accidental: below n^2-size formulas witnesses are unconditional; at polynomial size, WITNESS
  AND SEPARATION ARE THE SAME OBJECT. So "let's construct it" = "let's prove the ell-gap": the construction is the
  proof in artefact form, and no frame manufactures it from inside (Fig 13 :112). No source constructs an explicit
  NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP. Reversers
  named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
  No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
