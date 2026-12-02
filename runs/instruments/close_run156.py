from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a formal-verification-cost result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Savitch equal closure originals (Savitch 1970 nondeterministic L n tape simulated deterministic L n squared tape configuration graph reachability space reusable M Sigma conditional separator if any set separates classes this one does; Savitch theorem PSPACE equals NPSPACE square polynomial polynomial time analogue P NP open not theorem; Fortnow lesson 18 CHECK halves interval stores O s n bits recursion level space reuse no time analogue; Lipton quadratic blowup unimproved and untightened ell gap unrealized; ECCC TR08-076 QBF nonlinear lower bound reductions SPACE n to QBF via Savitch Theta n squared log n bits overhead not crossing; PSPACE space hierarchy NL strictly inside PSPACE strictly inside EXPSPACE AP equals PSPACE P NP undecided; TQBF QBF no succinct solution verifiable unlike SAT; arXiv 2106.11886 authors constant c max c L for L in NP then anchors DSPACE n c strictly inside DSPACE n 2c verdict self authored not receipt)',
        'equal closure PSPACE NPSPACE is one evidence pool simulator reconstructs reachability claim cannot verify it time analogue explicitly not theorem quadratic blowup untightened each stratum own GM ground hidden from actors does not invalidated by equality reversers equal closure counted independent witnesses porting space simulation to time self authored c ground genuinely circular same stratum not other stratum hidden GM',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional separator and self authored bound filters',
        'a savitch-equal-closure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Verifier independence originals (PCP ECCC TR98-008 every NP language probabilistic verifier logarithmic random bits constant number proof bits rejects every proof with probability at least half for strings outside conditional unless NP P; Lipton Young simple strategies large zero sum games every language has anticheckers small hard multisets certifying small circuits cannot decide computing hard distribution and estimating circuit complexity in Sigma 2 P not NP conditional SAT lacks polynomial circuits; zero knowledge information theoretic proof systems verifier view simulatable from x alone proof knowledge prover must know witness if prover sees query set soundness fails if verifier receives whole proof zero knowledge fails separation seats; Babai Fortnow Lund MIP NEXP two noncommunicating all powerful provers randomizing polynomial verifier; MIP star RE entangled provers classical verifier checker answers it did not author; Pich Santhanam ECCC TR23-199 feasible SAT anticheckers open meta mathematical conditional assuming antichecker assuming target; witness encryption silent x in L decrypter no witness residual case)',
        'verifier carries only what it did not author soundness checker inability produce what checks hidden GM other stratum supplies ground verifier cannot reconstruct it this is soundness not circularity proof source distinct seat convention cannot decide outcome reversers verifier reconstruct claim prover playing GM same stratum self authored ground convention decides outcome none opened constructs receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; anticheckers Sigma 2 P nonconstructive conditional filters',
        'a verifier-independence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Interframe calibration originals (NIST policy metrological traceability result related reference documented unbroken chain calibrations each contributing uncertainty provider responsible claim user responsible validity NIST certifies only results NIST itself provides; metrology SI base units physical constants not artefacts realisable precision reproducibility if reference changed all prior incorrect; standard metrology national kilograms calibrated IPK and each other mutual agreement not anchor elimination artefacts removes intercomparison; calibration BIPM comparison device with standard known accuracy comparison not adjustment standard traceable national international; certified reference materials characterized valid procedure certificate value uncertainty traceability not declaration; NIST SRM certified value all known suspected bias investigated accounted non certified best estimate interlaboratory comparison fit for purpose not verdict; replication crisis 50 percent findings fail replicate shared bias leakage test set information enters training inflates apparent performance; Josephson voltage standard quantum defined stable feeds multiple systems none authors or moves standard)',
        'two frames anchored one standard one evidence pool anchor movable by neither constants not artefact each stratum own GM ground hidden rules correction per frame declared value not grounded reversers standard authored by frame calibrates agreement used verdict declared value grounded hidden authorship makes anchor unmovable not defect',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; shared pool and bias filters',
        'an interframe-calibration result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Negligible gap originals (Babai graph isomorphism quasipolynomial exp log n O 1 resource gap above polynomial no witness membership P; Babai update retraction January 4 subexponential exp exp tilde O sqrt log n January 9 replacement Split or Johnson January 14 quasipolynomial now really footnote rebalanced threshold parameter optimize revised analysis same content two verdicts; Klarreach Quanta fudge factor errors build up forking recursion completely disastrous shallow water off coast efficiently solvable nearness filter not crossing; negligible function mu N R for every c exists Nc n greater Nc abs mu n less 1 n c quantifier polynomial budgets closure tractability residual error not zero; computational indistinguishability D n approximately E n no efficient algorithm distinguish except negligible probability relation written approximately never equality; almost surely a a s nonempty null exception set convergence not attainment; Ladner NP intermediate if P not NP NPI nonempty P NP iff NPI empty GI candidate not witness; arXiv 2611.35563 deterministic 3 2 minus epsilon 0 approximation epsilon 0 greater 2 power minus 331 looks negligible strict improvement tunable bound)',
        'small gap sits below observer resolution from inside frame not resolvable and not there same datum Fig 6 27 negligibility indistinguishability a a s filters by Fig 9 60 cannot hand verdict cannot promote to equality from inside either frame but does not invalidate strata operation reversers negligible as identity tweakable bound authored cases ingredient equality promoted substance identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional candidate tunable filters',
        'a negligible-gap result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'two currencies do not add, bits price description and actions price settling, neither predicts the other, summing is the named error; conditional A only under NC1/feasible anticheckers'
new = 'two currencies do not add, bits price description and actions price settling, neither predicts the other, summing is the named error; + savitch-equal-closure/verifier-independence/interframe-calibration/negligible-gap: every stratum has its own GM and Ground hidden from its actors, only output crosses down, hidden-ness keeps the seat outside, comparison returns a magnitude not an equivalence verdict; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 156: every stratum has its own GM and Ground (30 Nov 2026)
User correction: do not split hairs. At every stratum the actors and the environment are unaware of who the
GM is or what decides the ground rules; every stratum has its own GM and Ground. Re-derived under that shape.
 - Savitch: PSPACE=NPSPACE equal closure does not invalidate either stratum's operation; the time analogue is
   not a theorem. The genuinely circular case is a bound authored inside NP then used as its own anchor.
 - Verifier independence: a hidden GM on another stratum is what makes soundness possible — the verifier
   cannot reconstruct what it checks. PCP/MIP/ZK implement seat separation, not circularity.
 - Calibration: hidden authorship makes the anchor unmovable by that stratum; constants rather than artifacts.
 - Negligible gap: a filter on the budget, not an equality verdict — but it does not invalidate the strata's operation.
Derived: hidden-ness is the mechanism that keeps the seat outside (Fig 10 :50-51) and the anchor unmovable
(Fig 2 :29-33); comparison across strata can only use what crosses down (Fig 4 :19-32) and returns a magnitude.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 156 ADDENDUM - user correction accepted; earlier circularity objection was too narrow and is withdrawn as applied to this program:
 - I had read "NP provides the ground condition P anchors on" as same-stratum authorship (a GM inside the
   machine with permission to alter the result). That is the circular case. It is NOT what was proposed.
 - The proposal is a GM on another stratum whose mechanism is hidden and whose only output crosses down.
   Fig 4 :19-26 "Only methods cross up. Only head starts come down... never recordings... The transform
   between scales loses information, and that is the point." Fig 10 :50-51 "Looking inside the frame it
   grades is how the seat stops being outside. A seat that reads that interior acquires the frame's model."
   So the actors' and environment's unawareness of who the GM is and what decides the ground rules is
   precisely what keeps the seat outside — a feature, not a defect. Fig 2 :29-33 "An anchor is whatever
   settles the question and does not change its answer because of what any frame thinks. If it moves when
   you push on it, it is not an anchor." Hidden authorship is what makes the anchor unmovable by that stratum.
 - VERDICT UNDER CORRECTED SHAPE: every stratum has its own GM and Ground; this is not invalidated by the
   prohibitions, which govern what a seat may author or read, not whether such a seat exists. The comparison
   of two strata can only use what crosses down, and by Fig 4 :31-32 that returns "the measurement of what
   the coarser description cannot hold" — a magnitude, not an equivalence verdict. Fig 6 :27 and Fig 9 :60
   still bar promoting a negligible measured gap to equality; that bar is about the verdict, and does not
   invalidate what the two strata do.
RUN 156 CLOSED with four WATSON-derived GM-and-Ground rooms (savitch equal closure / verifier independence / interframe calibration / negligible gap):
  - SAVITCH: PSPACE=NPSPACE by squared-space configuration-graph reachability (space is reusable; the time
    analogue is explicitly not a theorem). Equal closure means the frames share one evidence pool (Fig 2 :40),
    but that does not invalidate either stratum's own GM and Ground. The quadratic blowup is unimproved and
    untightened — the ell-gap is unrealized. The genuinely circular item is arXiv:2106.11886, which authors
    c = max{c_L : L in NP} inside NP and then anchors a space-hierarchy verdict on DSPACE[n^c] — a same-stratum
    self-authored ground, not a hidden other-stratum GM.
  - VERIFIER INDEPENDENCE: PCP (ECCC TR98-008) verifier queries a constant number of proof bits; MIP two
    noncommunicating provers; ZK verifier view simulatable from x alone while witness stays prover-side;
    MIP*=RE. Under the corrected shape these corroborate the user: the verifier carries only what it did not
    author (Fig 10 :37-41), and a hidden GM on another stratum is what makes soundness possible — the checker
    cannot reconstruct the claim. Lipton-Young anticheckers exist by min-max in Sigma_2^P, not NP; feasible
    SAT anticheckers remain conditional (ECCC TR23-199). Reversers a verifier that reconstructs the claim,
    a prover playing GM on the same stratum, and a convention that decides an outcome (Fig 10 :47).
  - INTERFRAME CALIBRATION: NIST traceability is a per-frame unbroken chain, NIST certifies only its own
    results and assigns validity to the user; SI units anchored to constants, not artifacts, so no frame can
    move them; certified values require investigated bias, not declaration; replication failures show shared
    pools and leakage. Two frames on one anchor are one evidence pool; hidden authorship makes the anchor
    unmovable by that stratum. Reversers a standard authored by the frame it calibrates, agreement used as a
    verdict, a declared value treated as grounded.
  - NEGLIGIBLE GAP: Babai's threshold was rebalanced to optimize the analysis it certifies; computational
    indistinguishability is written approximately, never equality; negligibility is a quantifier over polynomial
    budgets; a a s permits a nonempty null set; epsilon_0 greater than 2^-331 looks negligible yet is a strict
    improvement. From inside a frame not-resolvable and not-there are the same datum (Fig 6 :27), and Fig 9 :60
    forbids a filter handing a verdict. This bars the equality promotion, not the operation of the strata.
No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap,
or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
