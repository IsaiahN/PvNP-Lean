from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a corrected-model result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    (
        'Proof system equivalence originals (Cook Reckhow 1979 JSL a proof system is a p-time computable surjection '
        'onto the target language; Theorem a p-bounded system exists iff TAUT in NP iff NP = coNP both directions '
        'definitional the equivalence is exact because the definition leaves no loophole system uncounted; Krajicek '
        '2019 restatement five unexcluded scenarios including that no p-bounded p-optimal or optimal system exists '
        'and most likely none exists but cannot be ruled out that Frege itself is p-bounded; the Cook Reckhow '
        'programme separate NP from coNP by superpoly lower bounds for ALL systems; frontier proved not p-bounded '
        'resolution Haken 1985 2 omega n PHP, AC0 Frege every fixed depth Ajtai 1988 superpoly then exponential '
        'BIKPPW 1992 PBI 1993, Res(k), polynomial calculus Razborov 1998, cutting planes Cook Haken Coullard 1987 '
        'Pudlak 1997 via monotone real circuits so CP is not a surviving candidate; Frege only quadratic bounds '
        'Krajicek 2012 and Filmus Pitassi Santhanam exponential AC0 Frege bounds would imply superpoly Frege bounds '
        'the frontier presses the wall; EF no nontrivial lower bound in any measure and EF lower bounds unprovable '
        'in PV Krajicek 1995)',
        'the equivalence is definitional both directions carry no arithmetic content; the content is the collective '
        'statement: beat ALL systems simultaneously; no known system is plausibly p-bounded; the certified floor '
        'sits strictly under the equivalence threshold so no contrapositive path from known lower bounds reaches '
        'NP not coNP; reversers resolution or AC0 Frege bounds claimed for EF, weak systems existence confused with '
        'p-boundedness, candidate assumed p-bounded',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; one-way filters',
        'a proof-system-equivalence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'Census enumeration barrier originals (Immerman 1988 NSPACE s closed under complement for s at least log n; '
        'the IS census counter costs O(s) space while the enumeration pass over 2 to the O(s) configurations costs '
        'exponential TIME which space machines hold for free; Sipser 1980 halting space computations single reverse '
        'search from accepting configuration the normalization the census builds on; the time-axis charge: an NTIME t '
        'machine has 2 to the poly t configurations and the same census pass costs 2 to the poly t TIME the bounded '
        'resource itself; standard statement no similar result is known for the time complexity classes and indeed '
        'NP is conjectured not equal coNP; Jones Selman 1974 the spectrum problem yes iff NTIME 2 O(n) equals '
        'coNTIME 2 O(n) open; Williams 2019 estimated likelihoods the census lifts to time only where exponential '
        'time is held for free coNEXP subset NEXP with advice per Buhrman Fortnow Santhanam and even a 2 O(n9) time '
        'complement of 2 n time problems is open; Fortnow Santhanam 2010 census compression exists ONLY for hierarchy '
        'separation where the outer machine is granted more time never for complement where the same bound must be '
        'met; Sipser 1992 Lebesgue analytic set complement failure as the infinite analog whose proof is '
        'diagonalization not likely to finiteize and Haken resolution bound a special case of the NP not coNP '
        'conjecture; coNTIME t containment tradeoffs NSPACE t poly and DTIME 2 poly t blowups never NTIME near t)',
        'the census charges two currencies the counter in space and the enumeration pass in time; complement closure '
        'holds exactly when the pass lands on the FREE resource; for time machines the pass is charged to the bounded '
        'currency so the wall is STRUCTURAL not quantitative; compression exists only where extra resource is '
        'granted; reversers NSPACE results quoted for NTIME, complement with tradeoff quoted as closure, enumeration '
        'cost hidden in reformulation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; dual-currency filters',
        'a census-barrier result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'NP coNP conditional lattice originals (Stockmeyer 1976 the polynomial hierarchy NP = coNP collapses PH to '
        'level 1 one way a collapse at level k never descends below k; P = NP implies NP = coNP one way P is closed '
        'under complement the reverse not known Aaronson 2016 NP = coNP with P not NP is a coherent world short '
        'UNSAT proofs exist but are intractable to FIND the ell gap between certificate existence and certificate '
        'finding; Cook Reckhow equivalences TAUT in NP iff NP = coNP iff some p-bounded system exists; Krajicek '
        'Zoo NP not coNP implies P not NP no converse; NP subset P poly does NOT give NP = coNP it gives coNP '
        'subset NP/poly advice and a Karp Lipton PH collapse to Sigma2 sharpened to O2 P with oracle barrier at '
        'Delta2; EXP = NEXP carries NO arrow to NP = coNP DeKhtsar 1976 oracle world EXP = NEXP with P not NP; '
        'Kannan 1982 for every k either Sigma2 cap Pi2 escapes SIZE n k or PH collapses NP = coNP sits inside the '
        'collapse branch relocating Kannan hard languages into NP without resolving the tradeoff; Aaronson '
        'Proposition 9 any NP cap coNP language NP-complete implies NP = coNP so FACTORING cannot be NP-complete '
        'unless NP = coNP and NP = coNP makes factoring no easier it collapses its class; P = NP cap coNP strictly '
        'weaker compatible with NP not coNP)',
        'equivalence-grade arrows TAUT in NP iff NP = coNP iff p-bounded system, and P = NP iff P = coNP; one-way '
        'arrows P = NP down, PH collapse down, NP not coNP up to P not NP and to EF not p-bounded; the cheapest '
        'true directions are zero-cost contrapositives and all are filters; the ell gap between having and finding '
        'certificates is the NP = coNP but P not NP world; reversers EXP = NEXP read as NP = coNP, NP subset P poly '
        'read as equality, collapse direction misread, factoring made easy',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; lattice filters',
        'a conditional-lattice result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ),
    (
        'UNSAT certificate walls originals (Haken 1985 Tseitin PHP resolution refutations 2 omega n the founding '
        'complement certificate wall; Urquhart 1987 expander Tseitin exponential for resolution with short '
        'refutations in a standard axiomatic formulation so the wall is SYSTEM RELATIVE never a wall about SAT '
        'itself; per system walls Res(k) polynomial calculus cutting planes bounded depth Frege Hastad FOCS 2017 '
        'Tseitin grids all proved each its own theorem; Frege EF NOTHING Razborov 2023 survey Bonet Buss Pitassi '
        'conclusion no particularly good or convincing examples known hard for F versus EF so the top rung cannot '
        'even be posed with a candidate; Cook Reckhow 1979 the smallest upper bound known is exponential NO MATTER '
        'WHAT THE SYSTEM and they could not answer whether some system is p-bounded open since 1979; Czerner et al '
        'LMCS 2026 the fundamental asymmetry stated verbatim SAT certificates check in polynomial even linear time '
        'UNSAT certificates exponential worst case unless NP = coNP and at SAT competitions the largest UNSAT '
        'certificates reach TERABYTE size; Lammich verified DRAT checkers fast checking linear per clause while '
        'length is worst case exponential speed of checking mistaken for length of witness; Buss Nordstrom handbook '
        'the SAT UNSAT asymmetry the YES side trivially witnessed the NO side is where all proof complexity lives; '
        'toy complement this record n 8 10 12 complement DNF 10 21 44 versus 6 14 32 the complement is LARGER even '
        'at toy scale a lookup below the gap a proof above it)',
        'the NO label has no witness at scale the certificate wall ladder rises per system and stops one rung below '
        'the top; NP = coNP IS the top rung; the verification asymmetry is INSIDE the antichecker object the NO '
        'points need short UNSAT certificates so an NP-verifiable antichecker contains a PARTIAL p-bounded proof '
        'system as its certificate payload; three honest designs restricted NO capped by system wall, asymmetric not '
        'NP-verifiable, full gated on NP = coNP; reversers fast checking as short certificates, resolution bounds at '
        'higher systems, NO-label asymmetry ignored',
        'no explicit NP-verifiable A over SAT truth tables for general circuits; no ell-gap; no Boolean crossing; '
        'certificate filters',
        'a certificate-wall result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
       "(different problem; no Boolean crossing claimed); + run 180 the complement seal on the time axis: the census "
       "charges two currencies and complement closure holds exactly when the enumeration pass lands on the free one, "
       "so the time-axis wall is STRUCTURAL; the certificate-wall ladder stops one rung below the top (Frege/EF nothing, "
       "not even a candidate family) and NP = coNP IS the top rung; the NO label has no witness at scale so an "
       "NP-verifiable antichecker contains a partial p-bounded proof system inside its own point set; the lattice: "
       "NP = coNP with P not NP is the certificate-existence-vs-finding ell-gap, EXP = NEXP pays nothing at level 1 "
       "(DeKhtsar), NP subset P/poly carries only advice and a Sigma2 collapse; conditional A only under NC1/feasible anticheckers")
assert old in v, 'svg footer tail not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 180: the complement seal on the time axis (heartbeat, 30 Nov 2026)
 - The census charges two currencies: the counter in space, the enumeration pass in time; complement closure
   holds exactly when the pass lands on the FREE resource - so the time-axis wall is structural, not quantitative.
 - The certificate-wall ladder stops one rung below the top: resolution/Res(k)/PC/CP/AC0-Frege proved exponential;
   Frege quadratic only; EF nothing - and not even a candidate family is known (Razborov 2023). NP = coNP IS the
   top rung (Cook-Reckhow).
 - The NO label has no witness at scale: an NP-verifiable antichecker contains a partial p-bounded proof system
   inside its own point set (Czerner et al.'s asymmetry, verbatim).
 - Lattice: NP = coNP with P != NP is the certificate-existence-vs-finding ell-gap; EXP = NEXP pays nothing at
   level 1 (DeKhtsar oracle); NP subseteq P/poly carries only advice and a Sigma2 collapse; FACTORING is relocated,
   not solved.
 - Toy: complement DNF 10/21/44 vs 6/14/32 at n=8/10/12 - the complement is larger even where held.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """

RUN 180 CLOSED with four WATSON-derived rooms on the complement-seal edge (proof-system equivalence / census
enumeration barrier / NP=coNP conditional lattice / UNSAT certificate walls) plus the toy complement (held):
  - DERIVED SHAPE CONFIRMED: the census charges two currencies - the counter O(s)/O(t) space, the enumeration pass
    2^{O(s)}/2^{poly(t)} TIME. Complement closure holds exactly when the pass lands on the FREE resource (space
    machines hold time for free, via Sipser's halting normalization + reverse traversal). For NTIME the pass is
    charged to the bounded currency itself: the time-axis complement wall is STRUCTURAL, not quantitative. Compression
    exists only for hierarchy separation (Fortnow-Santhanam), where the outer machine is granted MORE time - never
    for complement, where the same bound must be met. The spectrum equivalence (Jones-Selman 1974): NTIME[2^{O(n)}]
    = coNTIME[2^{O(n)}] iff the spectrum problem has a yes answer - open; even a 2^{O(n^9)}-time complement for
    O(2^n)-time problems is open (Williams 2019, whose advice result borrows the free exponential time).
  - PROOF-SYSTEM EQUIVALENCE: Cook-Reckhow's three-way equivalence (p-bounded system iff TAUT in NP iff NP=coNP) is
    definitional in BOTH directions; the content is the collective statement - beat ALL systems simultaneously. The
    floor: resolution (Haken), AC0-Frege (Ajtai/PBI), Res(k), PC (Razborov 1998), CP (Pudlak via monotone real
    circuits) all proved not p-bounded; Frege quadratic only (Filmus-Pitassi-Santhanam: exponential AC0-Frege bounds
    would already imply superpoly Frege bounds - the frontier presses the wall); EF: nothing, unprovable in PV.
    Krajicek's five unexcluded scenarios; no plausibly p-bounded candidate known.
  - THE NO LABEL HAS NO WITNESS AT SCALE: the certificate-wall ladder is per-system (Urquhart: the SAME formulas
    exponential for resolution have short refutations in a standard axiomatic calculus - the wall is about the line
    format, never about SAT itself) and stops one rung below the top - Razborov 2023: no convincing candidate family
    hard for F vs EF is even known, so the top rung cannot be posed. NP=coNP IS the top rung. The verification
    asymmetry is INSIDE the antichecker object: YES points carry their witness (a satisfying assignment); NO points
    carry nothing - verifying 'unsatisfiable' is coNP - unless they ship UNSAT certificates. So an NP-verifiable
    antichecker presupposes short UNSAT certificates for its chosen NO points: a PARTIAL p-bounded proof system as
    the certificate payload of the contact object itself (Czerner et al. state the asymmetry verbatim; production
    DRAT certificates reach terabyte size - fast CHECKING is not short LENGTH, the standing reverser).
    Three honest O1 designs: restricted-NO (capped by the chosen system's wall), asymmetric (NOT NP-verifiable),
    full (gated on NP=coNP).
  - THE CONDITIONAL LATTICE: equivalences: TAUT in NP iff NP=coNP iff some p-bounded system; P=NP iff P=coNP.
    One-way: P=NP => NP=coNP; NP=coNP => PH=NP (collapse to level 1, never descends); NP!=coNP => P!=NP;
    NP!=coNP => EF not p-bounded; any NP cap coNP language NP-complete => NP=coNP (Aaronson Prop 9 - FACTORING
    cannot be NP-complete unless NP=coNP, and NP=coNP does not make factoring easy). NOT arrows: NP subset P/poly
    gives only coNP subset NP/poly + a KL82 collapse to Sigma2 (sharpened O2P, oracle-barred at Delta2); EXP=NEXP
    gives NOTHING at level 1 (DeKhtsar 1976 oracle: EXP=NEXP with P!=NP). The NP=coNP-with-P!=NP world is the
    ell-gap between certificate EXISTENCE and certificate FINDING (short UNSAT proofs, intractable to find -
    Aaronson 2016).
  - TOY COMPLEMENT (held): at n=8/10/12 the complement DNF costs 10/21/44 terms against SAT's 6/14/32 - the
    complement is LARGER even at toy scale; a lookup below the gap, a proof above it.
Derived: the cheapest edge into the print chain (NP!=coNP => EF not p-bounded) is itself behind a STRUCTURAL wall
  (the census-currency argument) - no discounted premises, now confirmed at every cut depth. The contact object's
  NP-verifiability is a function of its NO-point set, and that function's scale behavior is Cook-Reckhow's problem
  specialized. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables for general
  circuits, realizes the ell-gap, or crosses Boolean P vs NP. Reversers named; none fired as receipts.
  Circle unchanged: one composition, eight inclusion rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
