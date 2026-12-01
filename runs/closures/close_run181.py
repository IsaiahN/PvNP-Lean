from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a certificate-wall result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    (
        'Structure leakage originals (Ben Sasson Wigderson STOC 1999 width size relations short proofs are narrow: '
        'a family refutable in width w is decidable in n O(w) time on the family so certificate-easy-in-width FORCES '
        'circuit-easy the same measure delivers both the lower bounds and the algorithm; Atserias Muller FOCS 2019 '
        'JACM 2022 automating resolution is NP-hard unless P NP so finding short certificates does not follow from '
        'existence the automatizability gap; Haken 1985 Tseitin exponential for resolution while the falsity is '
        'decided by the closed form parity charge invariant in polynomial time and the edge parity functions are NC1 '
        'so proof hardness does not lift to circuit hardness underivable is not unknowable; Schaefer 1978 dichotomy '
        'syntactic classes P decidable so circuit easy by construction but SYNTACTIC filter does not transfer to '
        'SEMANTIC families defined by having certificates Bodirsky Pinsker; Feige Kim Ofek FOCS 2006 random 3CNF '
        'above m = c n 1.4 poly size poly time CHECKABLE unsatisfiability witnesses findable only in 2 O(n 0.2 log n) '
        'existence and findability split exactly as Fig 9 predicts; Chvatal Reed 1992 and random k SAT near threshold '
        'resolution hard whp no invariant known SAT circuit complexity unknown the standing unresolved instance; '
        'Bhattacharya Chattopadhyay 2025 Tseitin lifted resists ever stronger weak systems while the invariant stays '
        'NC1 hardness for a proof system is a fact about the frame circuit easiness a fact about the ground)',
        'certificate-easiness does NOT unconditionally force circuit-easiness: the leakage is PROVABLE only for '
        'constructive certificates (the certificate is an algorithm run: width DP, propagation, syntactic classes) '
        'and FAILS to be provable for existential certificates - the automatizability gap is where the leak lives; '
        'the invariant phenomenon (Tseitin charge, PHP counting) shows proof-system hardness and circuit hardness '
        'are Anti-correlated in the known families but invariants are per-family knowledge with no uniform extraction; '
        'reversers findability read as existence, syntactic algorithm claimed for semantic family, invariant '
        'generalized to a meta-procedure',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; leakage filters',
        'a structure-leakage result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'NO selection naturality originals (Razborov Rudich largeness is a 2 -o(n) density floor over the FUNCTION '
        'cube about 1 over N k not a 1 o 1 fraction and the strengthened form blocks quasi polynomial constructivity '
        'at density 2 -o(n) so the only escape is dropping density below the floor which also sacrifices constructivity '
        'or usefulness; the plain NO selection does NOT fail largeness - the property the selected rows form an '
        'antichecker is EQUIVALENT to the function being hard for size s circuits which holds for a 1 o 1 fraction '
        'by Shannon counting so it fails CONSTRUCTIVITY MCSP grade 2 n k plus 1 brute force or NP oracle approximate '
        'counting; the antichecker row sparsity n O(k) among 2 n is INPUT cube density a different measure RR never '
        'takes citing it as largeness failure is a category error caught before integration; Chow almost natural '
        'FOCS 2008 density 2 quasi poly evades RR and explicit discrimination separates P poly from NP under the PRG '
        'assumption so usefulness conditional and pointing it at SAT reduces to circuit minimization; the greedy '
        'antichecker selection needs approximate counting an NP oracle per step Fig 9 :19 the witness is always '
        'imported; CJW20 sharp threshold prices poly time selection below n2 unconditional above equivalent to the E '
        'formula breakthrough; magnification a sparse NO set with only n 1 plus eps hardness magnifies to NP not '
        'Circuit n k for all k so a poly time SAT NO selection is breakthrough grade; AK10 amplification cannot carry '
        'SAT self reduction forces NC1; CIKK16 a NO selection dodging RR forfeits the algorithmic dividends the '
        'barrier is the algorithmic face of pseudorandomness)',
        'the cut premise corrected: NO selection is RR blocked through CONSTRUCTIVITY not largeness; the genuine '
        'largeness escape exists but its usefulness is PRG conditional and application to SAT reduces to MCSP; '
        'existence cheap construction is the explicit obstruction problem at the sharp threshold; reversers row '
        'sparsity as largeness failure, existence as construction, RR read as blocking non natural proofs',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; selection filters',
        'a no-selection-naturality result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Usefulness under restriction originals (Lipton Young STOC 1994 the antichecker IS a row strategy of the '
        'input versus circuit zero sum game rows all 2n inputs columns size s circuits payoff error indicator '
        'existence equivalent to worst case hardness via min max keyed to FULL space circuit complexity and the '
        'tradeoff near tight any fixed multiset classified by an O sn circuit so a SIZE FLOOR F at least s n not '
        'impossibility; restriction deletes rows a different smaller game min max holds on the subgame value can '
        'only drop; value forced to zero by lookup capture at small F, by UNIFORM decidability of the region a poly '
        'time decidable fragment admits a small circuit correct on ALL of it regardless of size, and by samplability '
        'in Heuristica efficiently samplable certificate easy families lose the average case value while the full '
        'game stays nonzero Impagliazzo; PER POINT short certificates are non uniform and leak NOTHING; Bogdanov '
        'Trevisan worst case to average case for NP open and technique blocked; KPS26 Condition 2 the closest living '
        'relative a poly size antichecker with a uniform amplification map circuit correct on A implies circuit '
        'correct everywhere its EF provability alone gives NP not SIZE n ell for all ell; Fortnow Klivans and KKO13 '
        'learnability yields lower bounds AGAINST the class the learning reverser inverts; Trevisan ECC every '
        'circuit errs on F is list decodability of the truth table code)',
        'the restricted NO design survives as OPEN: the leak requires findability or uniform decidability, neither '
        'forced by certificate existence; the question sits in the uncharted Heuristica versus Algorithmica gap with '
        'no zero forcing theorem and no positive certificate; the window for the construction is real; reversers '
        'average easiness as worst case, learner hypothesis as SAT circuit, near tightness as impossibility',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; restriction filters',
        'a usefulness-restriction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Interactive verification originals (Shamir 1992 IP = PSPACE so a is unsatisfiable coNP subset PSPACE has a '
        'poly communication interactive verification unconditionally; LFK N 1992 the mechanism arithmetize phi a and '
        'sum check the zero acceptance count poly time verifier unbounded exponential time honest prover; the witness '
        'CHANGES SPECIES from string to protocol Fig 9 :60 generalized the verdict witness may be a protocol; Babai '
        'Fortnow Lund 1991 MIP = NEXP coNP complete languages were SUSPECTED not to admit such systems the suspicion '
        'was static certificate intuition; PCP blocked Arora Safra and ALMSS PCP(log, O(1)) = NP a static locally '
        'checkable UNSAT label would give coNP subset NP locality is few READS not few BITS; composition with '
        'usefulness holds verification format orthogonal to which instances are labeled the set hardness is a set '
        'property undisturbed by the swap; Pich 2025 interactive error finding iff PAC learning both directions via '
        'Krajicek NW reconstruction the composition precedent; the NEW GATE: S1_2 PV proof of protocol soundness and '
        'completeness a meta level statement quantifying over prover strategies and random seeds by arithmetization '
        'NON RELATIVIZING coNP not IP relative to a random oracle so the bounded arithmetic rederivation must '
        'reproduce arithmetization; the delicate part approximate counting over 2 poly n seeds in bare S1_2; '
        'circularity hazard Kilian arguments leave static transcripts but their soundness ASSUMES circuit hardness '
        'gate on information theoretic IP soundness and pay the exponential prover; NOVELTY: no known source verifies '
        'hard instance or antichecker labels by IP or PCP the IP verified antichecker is this cut product)',
        'the run 180 interior dependency DISSOLVES under a verifier change of species: IP verified NO labels need no '
        'static UNSAT certificate so the partial p-bounded proof system inside the antichecker is a spec artifact; '
        'the O1 spec revises to IP verifiable with the new gate S1_2 provable protocol soundness - a different wall '
        'plausibly softer and uncut; reversers IP = PSPACE read as P = PSPACE, PCP locality as shortness, prover cost '
        'ignored, transcripts as static certificates',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; verifier-dimension filters',
        'an interactive-verification result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = ("+ vp-vnp artifact logged as an algebraic-frame import event, kernel pending, DEPRIORITIZED per user correction "
       "(different problem; no Boolean crossing claimed); conditional A only under NC1/feasible anticheckers")
new = ("+ vp-vnp artifact logged as an algebraic-frame import event, kernel pending, DEPRIORITIZED per user correction "
       "(different problem; no Boolean crossing claimed); + run 181 cutting O1 interior dependency: certificate-easiness "
       "leaks into circuit-easiness only for CONSTRUCTIVE certificates (automatizability gap otherwise; Tseitin "
       "anti-correlation: proof-hard circuit-easy), NO-selection is RR-blocked through constructivity not largeness "
       "(selection greedy needs an NP oracle per step - the witness is always imported), the restricted-NO design "
       "survives as open (leak only via uniform decidability of the region), and the verifier dimension is a new axis: "
       "an IP-verified antichecker (sum-check on the arithmetized formula) DISSOLVES the partial-p-bounded-system "
       "dependency - the new gate is S1_2-provable protocol soundness, a different wall plausibly softer and uncut, "
       "with no known source verifying antichecker labels interactively (this cut product); conditional A only under "
       "NC1/feasible anticheckers")
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 181: cutting O1's interior dependency (heartbeat, 30 Nov 2026)
 - Structure leakage: certificate-easiness forces circuit-easiness ONLY for constructive certificates
   (width DP, propagation, syntactic classes - Ben-Sasson-Wigderson/Schaefer); existential certificates
   sit in the automatizability gap (Atserias-Muller: automating resolution NP-hard unless P=NP); Tseitin
   shows proof-hardness and circuit-hardness are ANTI-correlated in known families (resolution-exponential,
   NC1-easy, invariant-checked in P) - but invariants are per-family, no uniform extraction.
 - NO-selection naturality: the plain selection fails CONSTRUCTIVITY, not largeness (it is equivalent to
   hardness - 1-o(1) of the function cube; row-sparsity is input-cube density, a category error caught
   pre-integration); the greedy needs an NP oracle per step; the Chow escape exists but is PRG-conditional.
 - Usefulness under restriction: the leak only fires via uniform decidability of the region; per-point
   certificates are non-uniform and leak nothing; the restricted-NO design survives as open.
 - Verifier dimension (the beat's product): an IP-verified antichecker (sum-check on the arithmetized
   formula) DISSOLVES run 180's interior dependency - no static UNSAT certificates needed; the new gate
   is S1_2-provable protocol soundness (non-relativizing, seed-counting delicate); no source verifies
   antichecker labels interactively - a novel framing, ours.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 181 CLOSED with four WATSON-derived rooms cutting O1's interior dependency (structure leakage / NO-selection
naturality / usefulness under restriction / interactive verification):
  - STRUCTURE LEAKAGE: certificate-easiness forces circuit-easiness ONLY for constructive certificates - a
    certificate that IS an algorithm run (width-bounded refutation: Ben-Sasson-Wigderson's width-size DP; propagation;
    Schaefer's syntactic classes) puts the family in P. Existential certificates sit in the AUTOMATIZABILITY gap
    (Atserias-Muller: finding poly resolution refutations is NP-hard unless P=NP; Feige-Kim-Ofek: poly-CHECKABLE
    witnesses for random 3CNF findable only in 2^{O(n^{0.2} log n)}). The INVARIANT PHENOMENON: Tseitin contradictions
    are resolution-exponential yet decided by a closed-form parity charge in P with NC1 functions - proof-system
    hardness and circuit hardness are ANTI-correlated in the known families; but invariants are per-family knowledge
    with no uniform extraction procedure, and random k-SAT near threshold is the standing unresolved instance
    (resolution-hard, no invariant, unknown circuit complexity).
  - NO-SELECTION NATURALITY: STAMP CORRECTED BEFORE INTEGRATION - the plain NO-selection does NOT fail largeness:
    the property "selected rows form an antichecker" is EQUIVALENT to hardness (1-o(1) of the function cube, Shannon);
    it fails CONSTRUCTIVITY (MCSP-grade). Row-sparsity (n^{O(k)} among 2^n) is input-cube density - citing it as
    largeness failure would be a category error; the room caught it. The greedy selection needs approximate counting -
    an NP oracle PER STEP (Fig 9 :19: the witness is always imported). The genuine largeness-failure escape exists
    (Chow: density 2^{-quasipoly}, explicit discrimination) but its usefulness is conditional on RR's own PRG assumption
    and pointing it at SAT reduces to circuit minimization. CJW sharp threshold + magnification price the poly-time
    selection at breakthrough grade.
  - USEFULNESS UNDER RESTRICTION: the antichecker IS a row strategy of the input-vs-circuit game (Fig 13 :91-110
    literally); restriction deletes rows = a different game, value can only drop. Value reaches zero only by: the
    lookup cap (a size FLOOR |F| >~ sn, not impossibility), UNIFORM decidability of the NO-region (a poly-time
    fragment admits a small circuit correct on all of it), or samplability (Heuristica). PER-POINT short certificates
    are non-uniform and leak NOTHING. The restricted-NO design survives as OPEN - the question sits in the
    Bogdanov-Trevisan gap with no zero-forcing theorem and no positive certificate. KPS26's Condition 2 (uniform
    amplification map) is the closest living relative.
  - INTERACTIVE VERIFICATION (the beat's product): the NO label can be IP-verified UNCONDITIONALLY - coNP subset
    PSPACE = IP (Shamir), concretely sum-check on the arithmetized formula (LFKN): poly communication, poly-time
    verifier, exponential honest prover (fine for a verifier claim). The witness CHANGES SPECIES: string -> protocol
    (Fig 9 :60 generalized). Composition with usefulness HOLDS (verification format orthogonal to labeling; Pich 2025:
    interactive error-finding iff PAC learning). PCP is NOT the door (PCP(log,O(1)) = NP: locality is few reads, not
    few bits). THE INTERIOR DEPENDENCY DISSOLVES: an IP-verified antichecker needs NO static UNSAT certificates - the
    partial p-bounded proof system inside O1 (run 180) is a SPEC ARTIFACT. The O1 spec revises to IP-verifiable; the
    new gate is S1_2/PV proof of protocol soundness and completeness - a meta-level, arithmetization-based,
    NON-RELATIVIZING obligation (coNP not IP relative to a random oracle), with the delicate part being approximate
    counting over 2^{poly(n)} seeds in bare S1_2. Circularity hazard: Kilian-style arguments assume circuit hardness -
    gate on information-theoretic soundness only. NOVELTY: no known source verifies antichecker labels interactively;
    this framing is the cut's product.
  - Toy complement recorded separately (TETHER_toy_complement.txt): complement DNF 10/21/44 vs 6/14/32 at n=8/10/12.
Derived: O1's shape is now finer by two design axes - the NO-point family (existential-certificate-easy, uniformly
  underivable - the window is open) and the verifier species (IP, not NP - the static-proof-system dependency was a
  spec artifact). The print chain's O2 gate correspondingly revises: the EF obligation attaches to protocol soundness
  formalization, not to a p-bounded proof system for UNSAT. No source constructs an explicit NP-verifiable (or
  IP-verifiable) antichecker set A over SAT truth tables for general circuits, realizes the ell-gap, or crosses
  Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four
  open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
