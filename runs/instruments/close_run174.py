from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'an independence-minimality result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Explicit obstruction work originals (Chen Jin Williams STOC 2020 sharp threshold explicit obstruction n 2 minus eps unconditional anti-checker PARITY pseudorandom restriction generators every n 2 minus K loglog formula falsifies one obstruction n 2 plus alpha iff all polynomial iff E not 2 eps n formulas iff optimal PRGs NC1; Lipton Young 1994 origin anticheckers min max conditional SAT not P poly tradeoff near tight O s n circuit classifies; Muller Pich TR17-144 succinct lb_A exponentially shorter same meaning nonconstructive; Pich 2212.09285 antichecker fusion complete f not Circuit K s7 implies poly s antichecker set p time printing conditional OWF E hardness locality barrier; CJSW constructive separations any P NP proof yields refuter high K complexity cannot be constructive; Chen Li Yang CCC 2022 explicit obstruction poly n against 2n-2 B2 circuits additive threshold beta omega n loglog n implies DTIME 2n not SIZE 2 n 1/5 and P not SIZE n k critical path)',
        'frontier n 2 o 1 De Morgan formulas pseudorandom restriction generators budget explicit switching lemma n2 certified cliff not silence obstruction n 2 plus alpha equivalent all polynomial sizes E formulas optimal PRGs reversers subquadratic as incremental step conditional as unconditional class overreach',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional equivalences filters',
        'an explicit-obstruction-work result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Inductive counting originals (Immerman 1988 counting exact number reachable configurations NSPACE s n census counter c S n configurations written O s n space detection rejection once calculated; Krajicek notes A m less d S n takes S n space guess A m elements lexicographic verify path forced enumeration filter witnesses; Borodin Cook Dymond Ruzzo Tompa 1989 USTCON errorless probabilistic O log n LOGCFL closed complement space device not lifted to time; Gasarch LOGCFL inductive counting space device NP coNP aspiration open guessing rejecting path NP task no budget trick; Geffert 1993 below log not enough space count configurations Sigma2 space loglog n log n not closed complement alternation hierarchy infinite; Ranjan Chang Hartmanis 1989 Savitch and Immerman Szelepcsenyi fail lg lg n to lg n pebble model complement closure route separating L NL cannot work; Damm Holzer 1994 inductive counting below LOGSPACE width restricted branching programs; Szepietowski one way pebble log n plus O s n bits model weakened; OPS anti-checker Lemma NP subset Circuit poly implies circuits print S f approximate counting conditional hypothesis disproven locality barrier)',
        'census number up to d S n costs S n bits at log entire budget technique calibrated to it forced enumeration filter witnesses below log closure provably fails classical route separating L NL closed reversers NL coNL as NP coNP evidence compressed counting at log space time conflation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; space-device filters',
        'an inductive-counting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'P versus PSPACE routes originals (Stockmeyer Meyer 1973 TQBF PSPACE complete unbounded quantifier alternation SAT all existential TAUTOLOGY all universal; Shamir IP PSPACE arithmetization sum check verifier closure Boolean to polynomial field poly time verifiable unbounded prover randomness verification bound not decision bound; BGS oracle B PSPACE complete P B equals PSPACE B other oracles separate diagonalization dies at oracle frame; Aaronson Wigderson arithmetization frame permitted algebrizing cannot seal PSPACE not subset P; QIP PSPACE Jain Ji Upadhyay Watrous quantum interaction collapses PSPACE; Bernstein Vazirani BPP subset BQP subset P sharp P quantum oracle frame relative unrelativized needs breakthrough; Lin 2106.11886 NP not PSPACE diagonalization NTIME S n subset DSPACE S n relativizes unrefereed withdrawn versions; Aaronson survey P subset NP subset PH subset PSPACE none strict proved P PSPACE implies P NP converse not known; Gordeev Haeusler NP PSPACE dag proof compression unrefereed contested)',
        'cross-state seal least constrained row TQBF unbounded alternation no succinct solution known interaction moves verification bound not decision bound quantum stays under line no direct P to PSPACE bond all mediated conditional filters reversers IP PSPACE as evidence quantum as classical separation TQBF easiness assumed',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; one-way conditional filters',
        'a p-versus-pspace-routes result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Bridging partial results originals (Muller Pich APC1 parity AC0 mod q AC0 p k clique monotone constructive weak lower bounds nothing touches P poly or SAT; Williams JACM 2014 NEXP not ACC0 template faster algorithm easy witness lemma nondeterministic hierarchy contradiction NEXP scale; Arora Barak addendum template extension TC0 NC1 P poly open suspected PRFs natural proofs blocked; OPS hardness magnification N 1 plus eps Gap MCSP implies NP not P poly conditional small target not proved locality barrier small fan in oracle circuits; CJSW polylogtime uniform AC0 refuter MCSP would give P NP any P NP proof constructivizes some languages provably no constructive separation; GST per algorithm conditional not NP verifiable truth table sense uniform algorithms not circuit family; Vyas Williams ITCS 2023 relativizing connections between circuit analysis algorithms and lower bounds do not exist in general)',
        'template transfer blocked three ingredients unknown nontrivial general Circuit SAT degenerate easy witness at NP scale provably non relativizing connections magnification targets locality barrier reversers weak class constructive as P poly template magnification premises assumed ACC0 shape transfers directly',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; magnification conditionals filters',
        'a bridging-partial-results result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'hardness-randomness-route/mcsp-route/uniform-refuter/learning-route: four construction routes all hit one wall (Kabanets-Cai easy natural property breaks PRGs), imports import the wall itself for SAT, refuters are per-algorithm, learners overshoot NP, witness and separation are the same object at polynomial size; conditional A only under NC1/feasible anticheckers'
new = 'hardness-randomness-route/mcsp-route/uniform-refuter/learning-route: four construction routes all hit one wall (Kabanets-Cai easy natural property breaks PRGs), imports import the wall itself for SAT, refuters are per-algorithm, learners overshoot NP, witness and separation are the same object at polynomial size; + explicit-obstruction-work/inductive-counting/p-vs-pspace-routes/bridging-results: obstruction frontier n 2-o1 with n2 a certified cliff, inductive counting census costs exactly the space it counts at log, P vs PSPACE is the cross-state seal with no succinct QBF solution known, template transfer blocked three ingredients; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 174: the three remaining lines of work (30 Nov 2026)
 - Artefact line: explicit obstruction frontier is n^{2-o(1)}; n^2 is a certified cliff (equivalent to all
   polynomial sizes, E lower bounds and optimal PRGs) — a cliff-crossing, not an increment.
 - Quantitative line: inductive counting's census costs exactly the space it counts; at log, technique and
   bound coincide; below log closure provably fails; the classical route to separating L from NL is closed.
 - Cross-state line: P vs PSPACE is least constrained; the one frame whose closure differs (arithmetization)
   algebrizes and moved only a verification bound; QBF has no known succinct solution, so the existential
   shell SAT's antichecker needs is missing.
 - Bridging: the ACC0 template's three ingredients are unknown, degenerate at NP, or provably non-relativizing.
Derived: each line's wall is now certified — cliff, calibration identity, missing shell, blocked transfer.
Reversers named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 174 CLOSED with four WATSON-derived rooms covering the three remaining lines (explicit obstruction work / inductive counting / P-vs-PSPACE routes / bridging partial results):
  - ARTEFACT LINE: the explicit-obstruction frontier is n^{2-o(1)} for De Morgan formulas (CJW20: an unconditional
    anti-checker for PARITY built from pseudorandom restriction generators — the budget-explicit switching lemma).
    n^2 is a CERTIFIED CLIFF, not silence: an obstruction against n^{2+alpha} is equivalent to obstructions against
    n^k for all k, to E not having 2^{eps n}-size formulas, and to optimal PRGs for NC^1 (full derandomization).
    For B2-formulas and branching programs the cliff fires earlier (n^{1+alpha}). CCC22 extends to linear-size B2
    circuits (2n-2) with an additive threshold; class overreach is a reverser. The ell-gap remains: Lipton-Young
    non-constructive; Muller-Pich generate SAT anticheckers only under OWF + E-hardness.
  - QUANTITATIVE LINE: the inductive-counting census is a number up to d^{S(n)}, so holding it costs S(n) bits —
    at the log bound that IS the budget, and the technique is precisely calibrated to it (Immerman; Krajicek's
    forced-enumeration notes: counter = filter, guessed paths = witnesses). Below log the closure PROVABLY fails
    (Geffert 1993: Sigma_2-space in [log log n, log n] not closed under complement; Ranjan-Chang-Hartmanis: Savitch
    and Immerman-Szelepcsenyi fail in that range for the pebble model). Every known compression changes the model
    (tally versions, one-way pebble log n + O(s(n)) bits, width-restricted branching programs) — never the census
    itself. The classical route to separating L from NL via complement-closure failure is CLOSED (the theorem is
    true), so tightness needs diagonalization-style means — still open. Reversers NL=coNL as evidence for NP=coNP
    (guessing a rejecting NP path is itself an NP task; no budget trick), compressed counting at log (would be
    exactly the explicit antichecker set, nonexistent), space/time conflation.
  - CROSS-STATE LINE: P vs PSPACE is the least constrained row. Seven routes exist and none has worked:
    (1) TQBF separation (PSPACE-complete, unbounded alternation; "no known way to specify a solution succinctly" —
    the existential shell SAT's antichecker needs is MISSING for QBF); (2) circuit complexity (explicit Boolean lower
    bounds ~5n-o(n), nowhere near polynomial); (3) interaction (IP=PSPACE moved a VERIFICATION bound, not a decision
    bound — unbounded prover, randomness); (4) quantum (BPP subset BQP subset P^#P subset PSPACE; QIP=PSPACE — every
    verification variant stays under the line); (5) intermediate rows (NP vs PSPACE, PH vs PSPACE — attempted via
    diagonalization that relativizes, or dag proof compression, all unrefereed); (6) collapse characterization
    (P=PSPACE iff tally-oracle collapses); (7) descriptive complexity (FO+LFP vs FO+PFP). Why none worked: every
    relativizing technique is a same-closure frame (BGS oracle B: P^B = PSPACE^B via Savitch), and the one frame whose
    closure provably differs — arithmetization — ALGEBRIZES, so it cannot yield PSPACE not subset P. The conditional
    lattice: P=PSPACE => P=NP (the cross-state row dominates the Boolean row in the = direction), but P!=NP does not
    give P!=PSPACE, and NP=PSPACE is open both ways. Reversers IP=PSPACE as evidence for P=PSPACE, quantum results as
    classical separations, TQBF easiness assumed.
  - BRIDGING: the ACC0 template's three ingredients do not transfer down: (a) no nontrivial general Circuit-SAT
    algorithm is known (the strongest connection, 2^n/poly(n), yields NEXP not P/poly, not NP vs P/poly);
    (b) the easy-witness lemma degenerates at NP scale (it closes the loop only at NEXP, IKW); (c) Vyas-Williams:
    "relativizing connections between circuit-analysis algorithms and circuit lower bounds do not exist in general" —
    no generic transfer theorem. Magnification says what small targets would give (N^{1+eps} for Gap-MCSP => NP not
    P/poly) but the small-target lower bounds are unproved and the targets admit small-fan-in oracle circuits that
    known proofs extend through (locality barrier). Muller-Pich's APC_1 constructions are frame-specific
    (switching lemma, Razborov-Smolensky polynomials) and PV_1 is not even known to prove LB_tt[SAT].
    Reversers weak-class constructive proof as P/poly template, magnification premises assumed, ACC0 shape transfers.
Derived: each of the three lines' wall is now CERTIFIED — a cliff (artefact), a calibration identity (quantitative),
  a missing existential shell (cross-state), and blocked template transfer (bridging). No source constructs an explicit
  NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP. Reversers
  named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
  No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
