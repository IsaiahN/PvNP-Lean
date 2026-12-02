from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a bridging-partial-results result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Recursive sibling shapes originals (Williams JACM 2014 anchor NEXP not ACC0 faster ACC SAT via SYM+ evaluation easy witness diagonalization oracles A exist with NEXP A subset ACC A even algebrized per Aaronson so triple evasion certified by failing relative to some oracle; Williams TOC 2018 NEXP not quasi poly ACC o THR midpoint toward THR via #SAT acceptance counting; Vyas Williams STACS 2020 faster #SAT for C implies lower bounds f o C Quasi NP not EMAJ o ACC o THR class strength bought uniform class shrunk; Murray Williams STOC 2018 easy witness lemma for NP and NQP IKW Lemma only works at nondeterministic exponential time NQP not n log k n ACC o THR NP version conditional on 2 1-eps n Gap UNSAT; Chen ITCS 2023 NEXP not sub half exp ACC0 derandomization centric proof; Chen Williams CCC 2019 THR o THR circuit analysis equivalent to THR o MAJ and MAJ o MAJ whose exponential lower bounds are long known but nobody can mine them into a nontrivial CAPP algorithm so NEXP not THR o THR stays conditional; Chen Tell STOC 2019 bootstrapping quantified derandomization wire count n 1 c -d with c 30 known and c 1.61 to 2.41 needed one constant gap; Vyas Williams ITCS 2023 relativizing connections between circuit analysis algorithms and lower bounds do not exist CAPP in P A yet EXP NP A has poly size A circuits; Chen Tal Wang ECCC TR26-039 2026 ENP not n 2.5 eps size THR o THR via XOR CAPP partial superquadratic only; Williams TOC 2018 not completely settled whether NEXP not ACC is truly non naturalizing plausibly relies on ACC lacking PRFs; Chen Williams Yang ITCS 2023 black box constructive proofs unavoidable)',
        'realized hierarchy moves on two axes circuit class up to ACC o THR and uniform class down to NQP MA with the tradeoff line fixed never toward frontier; blockers SYM+ special to MOD m gates no THR analogue easy witness degenerates below NEXP CAPP at poly size unknown for TC0 THR o THR NEXP not THR o THR equivalent to mining known lower bounds into algorithms the TC0 gap is one constant no generic transference exists and the anchor non naturalization is partly presumed; reversers conditional as realized double evader as sibling class overreach',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hierarchy filters',
        'a sibling-shapes result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Log stack originals (space hierarchy theorem DSPACE log strictly less DSPACE log2 strictly log3 strictly polyL one strict rung per constructible k floors not doors; Savitch NL subset DSPACE log2 square does not absorb log log2 over log diverges relativizes unconditionally; Reingold 2004 USTCON in log space SL = L expander derandomization of reversible walks after the seal SL collapses into triviality every nontrivial L problem SL complete the signature of a realized collapse; Immerman Szelepcsenyi NL = coNL inductive counting fits the log budget no time analogue exists complement route closed; NL certificates poly witnesses read once under a log verifier read twice is NP; NL = ZPL randomness adds nothing at log unbounded time; Barrington width 5 poly length branching programs exactly NC1 constant width is a powerful currency any separation must survive the width latitude; Aehlig Cook Nguyen no faithful relativized NL preserving NC1 subset L subset NL subset AC1 existed so the oracle route is undefined not blocked; open same band edges L = NL NL vs DSPACE log2 NC1 vs L NL vs P hierarchy has no o gap to spend)',
        'three proved seals ladder strictness SL L NL coNL and four same band open edges; budget closed on all sides the open question is purely whether nondeterminism buys anything for the verdict on directed graphs reversibility absent; opposite complement answers on the two stacks space closes time conjecturally not so NL coNL filters against upward optimism; no constraint on the master seal in either direction',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; space-stack filters',
        'a log-stack result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Descriptive complexity originals (Chandra Harel 1982 raised FP vs PFP as a relational query problem; Immerman Vardi P = FO LFP ordered; Vardi 1982 PSPACE = FO PFP ordered the attribution sometimes mislabeled; Abiteboul Vianu 1991 relational machines FP = PFP over unordered iff over ordered iff P = PSPACE the route is P vs PSPACE in disguise; Kolaitis Vardi 1992 every PFP formula lives in k variable infinitary logic the game arena; BSL survey EF game inexpressibility proofs discard order so they cannot separate P from PSPACE on unordered structures EVEN separates P from FO LFP but EVEN is outside PFP too touching neither; Immerman chart FO t = CRAM t iteration depth LFP closes in n k stages PFP up to 2 exp VAR k+1 = DSPACE n k the only unconditional strictly increasing hierarchy; Dawar Gredel Kreutzer 2001 modal fixed point logics least vs partial DO separate but the translation does not lift to FO finite structures; AV proof via relational machines an oracle model so the equivalence inherits relativization fragility P vs PSPACE relativizes both ways BGS)',
        'route is the master cross state question restated in logic; every inexpressibility tool works order free where it never touches LFP vs PFP; on ordered structures no game reaches PFP; any attempt converts via the AV equivalence directly into a P vs PSPACE proof inheriting oracles; partial hierarchies iteration depth and variable count never reach the collapse; reversers iteration depth as separation unordered as ordered database result as complexity separation phantom attribution named and corrected',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; equivalence filters',
        'a descriptive-complexity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Tally oracle collapses originals (Long Selman JACM 1986 P = PSPACE iff for every tally T P T = PSPACE T and P = NP iff for every tally T P T = NP T mechanism enumerate the poly bounded tally prefix then discard the oracle for a finite table tally frames carry no more than the empty set; Balcazar Book Schoening JACM 1986 PH = PSPACE iff every sparse S collapses iff some sparse S collapses both directions sparse oracle independent; Hemachandra Rubinstein 1990 P A not subset PSPACE A yet P A xor T = PSPACE A xor T relativizing machinery cannot build the tally separator the characterization demands; Fenner Kurtz Royer P = PSPACE iff every poly time 1 degree collapses chain tails are PSPACE complete non constructive; Allender Rubinstein tally sets are the small generalized Kolmogorov complexity sets under p isomorphism; Allender ICALP 1990 upward separation limits oracle with EE = NEE yet extremely sparse sets in NP minus P; Fortnow 2021 open question 5.6 a tally oracle T with P T not NP T is equivalent to P not NP unrelativized still open; Egidy 2026 sparse relativization framework formalizes the characterization as a proof barrier)',
        'route 6 retired as diagnostic not lever a collapse proof must be tally relativizing a separation proof must be non relativizable but tally realizing and standard diagonalization provably cannot build it; the characterizations are filters on proof shapes never constructions; reversers one direction misread tally sparse confusion conditional as unconditional refuted promise class precedent',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; diagnostic filters',
        'a tally-oracle result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'template transfer blocked three ingredients; conditional A only under NC1/feasible anticheckers'
new = ('template transfer blocked three ingredients; + sibling-shapes/log-stack/descriptive-complexity/tally-oracle: '
       'realized triple-evading hierarchy never approaches the frontier (circuit-class gains bought with uniform-class '
       'losses, TC0 gap one constant, THR o THR stuck on mining lower bounds into algorithms), log stack has three proved '
       'seals and an undefined relativization route, the logic route is P-vs-PSPACE in disguise (Abiteboul-Vianu), tally '
       'characterizations are proof-shape filters not levers; run 175 mechanical checks certify NO SECOND LEVER exists '
       '(sensitivity sweep over 76 corrected worlds, A7 sole constructible lever) and the composition closure runs to '
       '6,046,614 at depth 8 with kinds six and zero collisions; conditional A only under NC1/feasible anticheckers')
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 175: recursive siblings + the five remaining checks (30 Nov 2026)
 - Sibling hierarchy: realized triple-evading separations move circuit class UP (ACC0 -> ACC0 o THR ->
   E^MAJ o ACC0 o THR) only by moving uniform class DOWN (NEXP -> NQP -> Quasi-NP); the trade-off line
   never approaches the frontier. Blocked steps: TC0 (one-constant gap), THR o THR (equivalent to mining
   known lower bounds into algorithms). No cheaper import below ACC0 is realized anywhere (as of 2026).
 - Log stack: three proved seals (ladder strictness, SL=L, NL=coNL), four same-band open edges
   (L=NL, NL vs DSPACE(log2), NC1 vs L, NL vs P); relativization route UNDEFINED, not blocked
   (no faithful relativized NL); no constraint on the master seal either way.
 - Descriptive complexity: the route is P-vs-PSPACE in disguise (Abiteboul-Vianu); all inexpressibility
   tools work order-free where they never touch LFP vs PFP; phantom attribution (Sazeed) caught and corrected.
 - Tally oracles: route 6 retired as diagnostic - collapse proofs must be tally-relativizing, separation
   proofs must be non-relativizable-but-tally-realizing, and standard diagonalization provably cannot
   build the separator (Hemachandra-Rubinstein).
 - Mechanical: closure to depth 8 (6,046,614, x6, zero collisions, kinds six); sensitivity sweep on the
   corrected 76-world space certifies NO SECOND LEVER (A7 sole constructible lever); ledger 15/5/6 with
   the ell-gap row role-upgraded. Two classifier bugs found and fixed (spurious a2=>a4; serialization).
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 175 CLOSED with four WATSON-derived rooms (recursive siblings / log stack / descriptive complexity / tally oracles),
plus the two mechanical checks and the ledger re-audit (recorded at mid-beat):
  - RECURSIVE SIBLINGS: the realized hierarchy of evading separations never approaches the frontier. Circuit-class
    gains are bought with uniform-class losses (NEXP->NQP->Quasi-NP as the class rises ACC0->ACC0 o THR->EMAJ o ACC0 o THR);
    the closest frontier graze is Chen-Tal-Wang 2026 (E^NP vs n^{2.5}-size THR o THR, superquadratic only). Each step down
    is blocked by the same missing import: the direction nobody can execute is lower-bound => faster-algorithm
    (Chen-Williams prove THR o THR analysis equivalent to MAJ o MAJ analysis, whose exponential lower bounds are decades
    old). Vyas-Williams: no relativizing transference theorem exists; oracles certify even the anchor fails relativized.
    The anchor's own non-naturalization is "not completely settled" - it plausibly relies on ACC lacking PRFs. So the
    triple-evader is only as deep as its bespoke import: Fig 13 :112 in world terms. No sibling closer to P/poly exists.
  - LOG STACK: three proved seals (ladder strictness log<log2<log3<polyL; SL=L Reingold - after which the class collapses
    into triviality, the signature of a realized collapse; NL=coNL), four same-band open edges (L=NL, NL vs DSPACE(log2),
    NC1 vs L, NL vs P). The relativization route is UNDEFINED, not blocked: Aehlig-Cook-Nguyen show no faithful
    relativized NL preserving NC1 subset L subset NL subset AC1, so oracle diagonalization cannot even be staged. The
    complement answers on the two stacks are OPPOSITE (space closes, time conjecturally not), so NL=coNL filters AGAINST
    upward optimism. The stack does not constrain the master seal in either direction. The open question is purely:
    does nondeterminism buy anything for the verdict on DIRECTED graphs (reversibility absent).
  - DESCRIPTIVE COMPLEXITY: the route is P-vs-PSPACE in disguise - Chandra-Harel raised FP vs PFP as a database question
    in 1982; Abiteboul-Vianu prove FP=PFP over unordered structures iff over ordered iff P=PSPACE. Every inexpressibility
    technique (EF games, 0-1 laws) works order-free, where it separates P from FO(LFP) (EVEN) but never LFP vs PFP
    (EVEN is outside PFP too); on ordered structures no game reaches PFP; and the AV equivalence converts any attempt
    directly into a P-vs-PSPACE proof, which inherits the relativization barrier (P vs PSPACE relativizes both ways).
    The only unconditional hierarchies (iteration depth; VAR[k+1]=DSPACE[n^k]) never reach the collapse; the modal
    fixed-point separation does not lift to FO finite structures. PHANTOM ATTRIBUTION CAUGHT AND CORRECTED: "Sazeed's
    theorem" does not exist - PSPACE=FO(PFP) is Vardi 1982 / Abiteboul-Vianu 1989 (the phantom originated in run 174's
    room prompt, i.e. mine; the correction propagates to the census and the arrangement-chain text if present).
  - TALLY ORACLES: Long-Selman: P=PSPACE iff for every tally T, P^T=PSPACE^T - and the same for P=NP. BBS: the PH-vs-PSPACE
    versions are sparse-oracle-independent in BOTH directions. Hemachandra-Rubinstein: the standard priority-diagonalization
    machinery provably cannot build the tally separator the characterization demands (P^A not PSPACE^A yet
    P^{A xor T}=PSPACE^{A xor T}). Fenner-Kurtz-Royer: P=PSPACE iff every poly-time 1-degree collapses - the witnessing
    computation is PSPACE-complete, so the characterization is non-constructive. Fortnow (2021, OQ 5.6): a tally oracle
    separating P from NP is "equivalent to P!=NP unrelativized. Still open." ROUTE 6 RETIRED AS A DIAGNOSTIC: a collapse
    proof must be tally-relativizing; a separation proof must be non-relativizable-but-tally-realizing - a proof-shape
    constraint (a filter), never a lever.
  - MECHANICAL CHECKS (at mid-beat): composition closure to depth 8 canonical - 6,046,614 distinct, x6 exact, zero
    collisions (unique root decomposition), kinds stay six; sensitivity sweep on the CORRECTED 76-world space (spurious
    a2=>a4 constraint dropped, its own comment disavowed it; 68 was contaminated) certifies NO SECOND LEVER exists -
    levers are A7=True (sole constructible route), A3=False (open seal, also forces NP!=PSPACE), A1=False (the
    separation's native form), A2=False (trivial); no pair or triple forms a lever beyond singles. Ledger re-audit:
    all 5 CONDITIONAL rows confirmed; counts 15/5/6 unchanged; ell-gap row role-upgraded to certified sole constructible
    lever. Two classifier bugs found and fixed across the artefact set (three total in the record's history).
Derived: the frontier's isolation is now surrounded on all sides - no cheaper sibling import exists below ACC0 (room 1);
  the log stack is sealed around its open edges and unconstraining (room 2); the logic route is the question restated
  (room 3); the oracle-characterization route is a filter on proof shapes (room 4); the lever uniqueness is certified
  (mechanical). Every line of work now terminates in a certified wall or an open premise. No source constructs an
  explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP.
  Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no
  receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
