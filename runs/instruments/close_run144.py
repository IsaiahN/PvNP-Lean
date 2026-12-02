from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a perspective-taking result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Chaotic amplification originals (May 1976 simple mathematical models complicated dynamics deterministic stable points bifurcating hierarchy apparently random; Lorenz 1963 deterministic nonperiodic flow bounded unstable small modifications considerably different states; SEP chaos 2024 stretching explosive uncertainty folding confinement; Lyapunov exponents physics 0303077 epsilon t epsilon 0 e lambda t lambda positive invariant set Lorenz max 0.905 volume contraction Lambda minus sum lambda; weighted Birkhoff 2409.08496 exponents asymptotics not visual impression standard orthogonalization slow convergence stable circles lambda max zero; nonlinear 1993 sensitive dependence follows other conditions broad class not chaotic; shadowing 1506.03221 pseudo orbit true orbit horizon t approx 1/lambda ln tolerance delta 0 computability horizon)',
        'compounding remainder delta N delta 0 product local gain chaos iff lambda positive invariant set stretch fold reinject randomness endogenous loop stable regime logistic mu 1 3 attracting fixed multiplier 2 mu less 1 lambda negative reversers decaying regime single trajectory no exponent imported randomness external noise',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; chaos filters',
        'a chaotic-amplification result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Deterministic randomness originals (Blum Micali Shub 1986 1 over P generator completely predictable small segment infers seed P continues backwards forwards x squared mod N unpredictable only intractability assumption forward backward asymmetry factorization; Goldreich Levin 1989 hardcore predicate inner product mod 2 any one way function f x r security conditional OWF reduction not receipt; coupled map lattice 2018 phase space reconstruction attacks finite precision no truly nonperiodic; CSPRNG stretches available entropy next bit unpredictability relative efficient adversaries without seed; NIST SP 800 90A deterministic methods seed entropy secrecy; Pich Santhanam feasible anticheckers assumption conditional; ECCC TR17-144 open PV1 succinct lower bounds; CCC 2026 EF antichecker correctness conditional)',
        'iteration alone no unpredictability loop generates only relative bounded observer computational inaccessibility entropy stretch redistributes seed not creates reversers chaos PRNG predicted phase reconstruction hardness unproved seed already contains randomness ground receipt absent',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; BBS and OWF conditional',
        'a deterministic-randomness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Alternation and recursion originals (induction coinduction fixed points 1812.10026 coinduction P subset F P then P subset nu F recursive unique catamorphism corecursive unique anamorphism one generator two opposite fixed points duality real mu F not nu F; Gordon coinduction web article greatest premise vacuous L subset L bar assumed bisimulation relation pairs; mutual recursion planetmath equivalent primitive recursion two functions encoded one F prime power coding; L system a to a gives language a only a to ab b to ba Thue Morse parallel rewriting growth plus identity; PH 1976 quantifier alternation generator levels; collapse condition Sigma k equals Sigma k plus 1 collapses conditional; Pich Santhanam anticheckers assumption)',
        'two kind step generates magnitude changing chain residual neither alone when fixed points coincide corecursion recursion name collapse identity rule second idle mutual pair encodes one PH alternation flat collapse conditional reversers rules reduce one coinductive actually inductive quantifier alternation flat search',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; PH collapse conditional not receipt',
        'an alternation-recursion result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Coarse graining originals (Mori Zwanzig 2607.25855 generalized Langevin d dt U z U P L z G t Q L z plus memory integral eliminated Q returns noise and kernel infinite rank existence uniqueness open depends projection P; entropy production mutual information 2512.24877 effective statistical model not SDE coarse graining removes interaction channel irreversibility reversal artifact variables retained Gaussian noise effective; exact coarse graining 2003.08674 memory higher derivatives full entropy production preserved jump time matching reconstructs fine rates; irreversibility randomness 2026 Stosszahlansatz baked i i d prior erases past correlations fine map reverses; Boltzmann Grad 2608.25056 CLT coarse graining discards microscopic info recovery Landauer cost many to one; Wilson RG 1402.3437 eliminated short distance returns relevant irrelevant couplings singularities effective theories limit; EFT 2507.17573 cutoff scheme dependence smooth cutoffs minimize irrelevant operators universality approximate off criticality)',
        'crossing many to one P complement Q returns noise G t Q L z memory kernel non Markovian terms removed MI channels trip not reversible discarded correlations prior baked map noise artifact when projection cutoff dependent effective model finer map recovers detail not artifact when no finer map Landauer cost reversers noise as prior RG overreach recoverable loss',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; coarse graining filters only',
        'a coarse-graining result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'the frame transform needs a pose and cannot self-bootstrap, distinct from a between-scales change; conditional A only under NC1/feasible anticheckers'
new = 'the frame transform needs a pose and cannot self-bootstrap, distinct from a between-scales change; + chaotic-amplification/deterministic-randomness/alternation-recursion/coarse-graining: alternation plus re-entering remainder generates recursion and randomness, compounding needs stretch fold reinject, discarded detail returns as noise often encoding the chosen map; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 144: alternation as source of recursion and randomness (WATSON derived) (2026-11-29)
Fig 13 :28-39 mined: alternation generates recursion and randomness; a compounding remainder is chaos and
discarded detail reappears as noise. Four differing rooms all close negative.
 - Chaos: compounding needs positive Lyapunov exponent, folding and re-injection; the logistic map's stable
   regime is the decay branch; one irregular trajectory without an exponent is not a receipt.
 - Deterministic randomness: a loop generates unpredictability only relative to a bounded observer (BBS,
   Goldreich-Levin — conditional); chaos PRNGs are broken by phase reconstruction and finite precision.
 - Alternation/recursion: two kinds generate what neither alone can; collapses when rules reduce to one,
   mu F equals nu F, or quantifier alternation goes flat (PH collapse — conditional).
 - Coarse graining: eliminated degrees return as Mori-Zwanzig noise plus memory, but the noise often encodes
   the chosen projection or prior; exact coarse graining can preserve full entropy production.
Derived: recursion and randomness are the same alternation seen twice, and noise is not always irreducible.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 144 CLOSED with four WATSON-derived alternation rooms (chaotic amplification / deterministic randomness / alternation-recursion / coarse graining):
  - CHAOTIC AMPLIFICATION: delta_N = delta_0 times the product of local gains; chaos iff lambda > 0 on an invariant
    set with stretching, folding/confinement, and re-injection of the remainder into the expanding direction. Lorenz
    lambda_max approximately 0.905 with volume contraction; logistic map mu in (1,3) is the decaying branch. Reversers
    stable regime, single-trajectory chaos claim without an exponent, randomness imported from external noise.
  - DETERMINISTIC RANDOMNESS: Blum-Micali-Shub's 1/P generator is fully reconstructable from a short segment; x^2 mod N
    is unpredictable only under an intractability assumption. Goldreich-Levin hard-core predicates are computational and
    conditional on a one-way function. Chaos PRNGs are broken by phase-space reconstruction and finite-precision periodicity.
    A CSPRNG stretches seed entropy; it does not create it. Iteration generates unpredictability only relative to a bounded
    observer for whom the recycled residual is computationally inaccessible.
  - ALTERNATION/RECURSION: state yields structure yields state; neither kind generates alone, and the residual re-enters.
    L-systems need a second growth rule (identity a->a alone gives {a}); mutual recursion encodes two functions into one F;
    induction/coinduction collapse when mu F = nu F; quantifier alternation collapses when Sigma_k = Sigma_{k+1} — a
    conditional implication, not a receipt.
  - COARSE GRAINING: eliminating the Q sector returns it as Mori-Zwanzig noise G(t)QLz plus a memory kernel; exact decimation
    returns non-Markovian memory terms and preserves full entropy production. Noise is an artifact when it depends on the
    projection or cutoff scheme, the Gaussian channel is only an effective model, the i.i.d. prior already erased the
    correlations, or a finer map recovers the detail. Where no finer map exists, recovery carries a Landauer cost.
Derived: recursion and randomness are the same alternation seen twice; compounding needs stretch, fold and re-injection,
and reappearing noise is not always irreducible. No source constructs an explicit NP-verifiable antichecker set A over
SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle
unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
