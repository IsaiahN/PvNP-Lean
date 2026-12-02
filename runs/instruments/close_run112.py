from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a statistical-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Worst-case to average-case connections originals (Levin distNP completeness distributional reduction correctness plus domination sum D_n(x) less than p(n) D prime_m(y) AvgP robustness Impagliazzo Levin uniform to every polynomial time samplable distribution Feigenbaum Fortnow 1993 and Bogdanov Trevisan 2003 non adaptive random reductions cannot transfer good average algorithm for distNP complete to worst case NP unless PH collapses Gurevich flat distribution limit domination price Livne condition all known natural NP complete have average case complete versions ECCC TR06-122 Bogdanov Trevisan survey ECCC TR26-253 mild gap t versus t plus poly n average case gap elimination works worst case reduction needs nonrelativizing recovery reductions 2025 corrupted truth table delta fraction five worlds Heuristica Pessiland eliminating Heuristica open)',
        'transfer operator carries worst case hardness to one samplable distribution only losing polynomial distortion m n blowup amplified error near random output and time gap; reversers non adaptivity forces PH collapse negligible image gadget maps fail domination flat distributions incomplete unless EXP=NEXP P computable versus P samplable separate no general transfer Heuristica Pessiland open worst case gap reduction must be nonrelativizing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; transfer does not carry hardness back to worst case',
        'an average-case-connections result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Random self-reducibility and distributional reductions originals (Luby Rackoff 1988 strong and weak random self reducibility p(i,x,r) permutation recovers B(x) majority of instances efficiently answered implies every instance answered; Bogdanov Trevisan survey Theorem 31 Impagliazzo Levin universal distributional inverter I(f_n(x)) statistically close joint pairs within delta time poly n 1/delta transfers uniform solver to arbitrary sampler via B(x)=A(I(x)); Jao Miller Venkatesan discrete log random reducible g^r y within endomorphism ring conductor gap ell blocks cross class; Wikipedia non adaptive generation no uniformity requirement NP complete non adaptive RSR collapses PH to Sigma_3; Haitner et al inaccessible entropy real minus accessible entropy noticeable inverter samples high entropy consistent preimages Hubacek no OWFs sampler coins sampled from output; ECCC TR05-015 non adaptive self-corrector for NP complete collapses PH coNP in NP/poly; Hirahara ECCC TR23-037 OWF exists iff NP hard to approximate distributional Kolmogorov complexity under randomized reductions plus worst case NP hard)',
        'universal distributional inverter pinned to absence of distributionally one way functions support fidelity conditional near uniformity universality over every PPT sampler; it inverts the sampler not SAT and transfers average case solvability only; reversers structure trapdoors one wayness conductor gap distribution mismatch PSamp versus PComp adaptivity PH collapse entropy error gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional transfer not worst case inversion',
        'a random-self-reduction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Hardness amplification originals (ECCC TR22-108 feasible hard core sets weak average case hard f upgrades to 1/2-o(1) hard on feasible core one query upward self reduction ECCC TR23-026 expansion precondition small to large instance bipartite graph matrix multiplication triangle counting planted clique ECCC TR04-087 nondeterminism plus derandomization plus balancedness needed black box 1/poly to 1/2-1/s prime the ODonnell 1/2-1/n barrier ECCC TR07-130 amplification proofs require majority on 1/eps bits Omega(log 1/delta / eps squared) queries tight Natural Proofs and PRFs confine standard amplification where standard lower bounds fail ECCC TR08-079 uniform direct product derandomized constant input length increase efficient local list decoding Goldreich Levin list size O(1/eps) delta O(log 1/eps / k); magnification locality arXiv 1911.08297 and 2212.09285 approximation method localizable cannot magnify constant depth to explicit NC1 ECCC TR23-199 anticheckers open)',
        'weak to strong operator carries decoding or self reduction witness costs hardness size loss majority necessary input blowup randomness assumptions balancedness nondeterminism derandomization OWF underlying hardness reversers black box 1/2-1/n barrier majority query lower bounds locality amplification upgrades a bound not creates one',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; magnified conclusions conditional on unproved antecedents',
        'a hardness-amplification result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Reductions and preserving properties originals (Berman Hartmanis conjecture all paddable NP complete languages p isomorphic conditional implies P not equal NP Fortnow if P=NP finite NP complete cannot isomorphic infinite SAT; Turing versus many one Hamkins Turing many oracle calls negation consumption many one single non negatable answer completeness NP coNP collapses with wrong bond; reduction complexity many one stronger separates more strength of bond not operands determines what separates parsimonious reduction bijection of solutions strong parsimony p time witness bijection gap reduction two promised cases middle dont-care gap preserving lifting n dependent gap not meaningful complexity theoretically Berman Hartmanis p isomorphism carries paddability density bijective invertibility one way f(SAT) NP complete not p isomorphic ECCC TR23-199 anticheckers open)',
        'bond carries single invariant chosen by reduction class and loses everything else many one one non negatable answer Turing adaptivity and negation erases NP coNP asymmetry parsimonious witness count gap promised cases p isomorphism paddability reverser same edge preserves wrong property isomorphism conjecture implies separation only conditionally',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional implications only',
        'a reduction-properties result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'local-to-universal is a counting license, universal step uncompleted; conditional A only under NC1/feasible anticheckers;'
new = 'local-to-universal is a counting license, universal step uncompleted; + average-case/random-self-reduction/amplification/reduction-properties; carrying operators exist only conditionally; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 112: four hardness-carrying operators (WATSON derived) (2026-11-29)

Governing lines Fig 8 :39-43 and THE_FORMULA step 7 re-opened: underivable and unreachable-at-budget
issue different instructions; SEARCHED is asked first. Derived shape: the missing thing is an
OPERATOR carrying a guarantee across regimes, not another atom. Four differing rooms test it; all
close negative, and the operators are found to exist only conditionally.
 - Average-case connections: Levin transfer carries worst-case hardness to one samplable distribution
   with measure and time loss; non-adaptive transfer collapses PH; five worlds keep Heuristica open.
 - Random self-reduction: the universal distributional inverter exists only absent distributionally
   one-way functions; it inverts the sampler not SAT; non-adaptive self-correctors collapse PH.
 - Hardness amplification: weak-to-strong carries a decoding witness at real cost; black-box barrier
   1/2-1/n, majority necessity, locality; upgrades a bound, does not create one.
 - Reduction properties: the bond carries one invariant and loses the rest; reverser is a bond
   preserving the wrong property; p-isomorphism implies separation only conditionally.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 112 CLOSED with four WATSON-derived hardness-carrying-operator rooms (average-case / random self-reduction / amplification / reduction properties):
  - AVERAGE CASE: Levin distributional reduction (correctness plus domination) carries worst-case
    hardness to ONE samplable distribution with polynomial distortion, length blowup, error and
    time gap; Feigenbaum-Fortnow and Bogdanov-Trevisan show non-adaptive transfer collapses PH;
    domination fails for negligible-image maps; flat distributions incomplete unless EXP=NEXP;
    five worlds keep Heuristica and Pessiland open; worst-case gap reductions need nonrelativizing.
  - RANDOM SELF-REDUCTION: the universal distributional inverter (Impagliazzo-Levin) is a randomized
    operator inverting the SAMPLER, not SAT; exists only absent distributional one-way functions;
    positive RSR depends on algebraic structure with conductor-gap limits; NP complete non-adaptive
    RSR collapses PH to Sigma_3; conditional transfer of average-case solvability only.
  - AMPLIFICATION: weak-to-strong carries a Goldreich-Levin/self-reduction witness at cost (hardness
    loss, necessary majority, input blowup, randomness, balancedness/nondeterminism/derandomization);
    black-box barrier 1/2-1/n; majority and query lower bounds tight with Natural Proofs and PRFs;
    locality blocks magnifying constant-depth bounds to explicit NC1; amplification upgrades a bound,
    does not create one; feasible SAT anticheckers still open (TR23-199).
  - REDUCTION PROPERTIES: the bond carries one invariant chosen by its class and loses the rest;
    Turing erases NP/coNP asymmetry, parsimony carries witness count, gap bonds lose the middle range
    and n-dependent gaps carry nothing; one-way f(SAT) is NP complete but not p-isomorphic; Berman-
    Hartmanis implies P not equal NP only conditionally.
Derived: the missing operator exists only conditionally and carries a guarantee at a real cost;
no operator found crosses to Boolean P vs NP unconditionally. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
