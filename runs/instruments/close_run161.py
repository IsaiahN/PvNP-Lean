from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a proof-of-absence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Padding scale transfer originals (padding argument if P NP then EXP NEXP padded language x 1 2 x c L prime in NP by assumption in P decide L deterministic exponential time; time hierarchy arbitrarily large exponents no collapse fixed k DTIME n a proper iff a less b; Berman Hartmanis paddable f x y polynomial inverse membership preserved all paddable NP complete p isomorphic; Ladner NP intermediate P not NP NPI nonempty SAT star padded H log log iterations; Mahaney sparse NP hard implies P NP bounded truth table oracle; GCT 1611.00827 padding multiplying permanent high power linear form homogenization removes padding radically changes representation no orbit obstructions superlinear; padded transformers 2505.18948 polynomial padding FO uniform TC0 looping TC d unless NC P)',
        'seal transferred another bound opaque membership predicate re spent new length growth rate consumed scaling bound alone transfer nothing reversers collapse by scaling language changing padding method one scale recording',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional implications P NP EXP NEXP filters',
        'a padding-scale-transfer result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Bounded arithmetic towers originals (reflection principles Krajicek 2007.14835 Rfn P forall x y Prf P x y Taut y weak system strongest provable soundness strong system T proofs tautologies strong T weak T Con T; Resolution cannot prove own reflection exponential lower bound; induction rules 1809.10718 Buss S i 2 T i 2 parameter free conservation witnessing reflection quantified calculi; Pich Santhanam feasible anticheckers S1 2 proves p time generator EF not p bounded Corollary 1 NP not SIZE n ell conditional; first order semi algebraic 2105.07531 reflection converse capturing SoS; ECCC TR23-022 strong separations Pi i SIZE poly versus Sigma i SIZE 2 n Omega 1 cannot proved T i PV APC 1 cannot prove PH3 separation; interactive protocols 2405.02232 iEF derandomization premise yields #P not FP poly conditional; learning automatability 2111.10626 equivalence of provabilities not world facts; compositional truth 1712.00470 nonconservative global reflection authors own reflection)',
        'theory tower inside run provability persists across boundary settled proof atom next theory reflection packages soundness head start proof record does not cross boundary reversers provability as world fact reflection authors what reflects conditional implication premise dropped',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional provability filters',
        'a bounded-arithmetic-towers result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Fixed point closure towers originals (Tarski Curi 1301.2793 least fixed point meet x f x le x impredicative p appears own construction Kleene sup ascending chain; Cousot 1977 abstract interpretation extreme fixpoints consistent abstract interpretations lattice Kleene finite sequences summary simple inaccurate; nLab closure operator monad poset fixed elements closed full subcategory closed objects; nLab Galois connection correspondence f A g B fixed points where adjoint equivalence; Giacobazzi uco C lattice abstract domains compressor identity rho X rho S X basis re refined decomposition; Monniaux 0909.4013 nested fixed points replace inner by abstraction normal form minimal abstract element same concrete set extra precision precondition worse invariant; Aceto nested fixed points nu D n i constant level above recompute nu V n each level; D Silva POPL14 abstract satisfaction SAT SMT truth tables resolution BCP greatest fixed points solver portfolios no set A)',
        'settled fixed point relative lattice transformer closed normal form atom next level settling trace iteration cost representatives discarded next level re derives own fixed point reversers world absolute fixed point non settling domain no atom shared evidence pool agreement tautological',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT as fixed point filter no set A',
        'a fixed-point-closure-towers result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Scale separation effective theories originals (Georgi 0908.1964 at 2 pi F pi degrees freedom pion nucleon become quark gluon gravity high Lambda strings Wilson integrating out short distances variable ultraviolet cutoff cutoff independent; Georgi hep th 0701053 many scales composition relevant scales decoupling M to infinity vanishing beta; Manohar 1804.05863 SM Fermi HQET tower every theory EFT quantum theory own right full might itself EFT; Donoghue gr qc 9512024 new degrees freedom high energy couplings parameterize ignorance must emerge ultimate or measured nonanalytic re derived; Skiba 1006.2142 matching compare different field contents same renormalization scale mass heavy integrated out step wise beta change; Cohen 1903.03622 sealed insensitive IR inherits coefficients just below M different phi field match mu M minimize logs; TASI hep ph 0308266 universality class look same IR mock up IR not UV)',
        'sealed EFT quantum theory own right seal calculational closure not ultimacy compressed local residue heavy fields vanish virtual effects local operators carried symmetry light content matched coefficients re derived degrees freedom power counting beta running nonanalytic observables lossy universality class reversers EFT fundamental truth matching authored from scale it matches tower bottomed world given atom',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; EFT analogies filters',
        'a scale-separation-effective-theories result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'logical-negation-price/detection-limits/refusal-seats/proof-of-absence: negation is refusal of a claim with open operand price, a nondetect is silence indexed to instrument resolution, a veto blocks rather than authors, budget silence is never a witness of absence; at stratum C instruments are too weak to detect continued recursion; conditional A only under NC1/feasible anticheckers'
new = 'logical-negation-price/detection-limits/refusal-seats/proof-of-absence: negation is refusal of a claim with open operand price, a nondetect is silence indexed to instrument resolution, a veto blocks rather than authors, budget silence is never a witness of absence; at stratum C instruments are too weak to detect continued recursion; + padding/bounded-arithmetic/fixed-point-towers/effective-theories: a seal generates the next stratum by handing down its method as a head start re-derived at a new bound, growth rate is the loss, scaling alone transfers nothing, no top; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 161: how a sealed stratum generates the next (30 Nov 2026)
User question: EXPSPACE=NEXPSPACE with NEXP, EXP generates PSPACE=NPSPACE with NP, P and the log stack — why?
 - Padding: a seal transfers to another bound only as an opaque membership predicate re-spent at the new length;
   the growth rate is consumed; reversers collapse-by-scaling, language-changing padding, method-as-one-recording.
 - Bounded arithmetic: reflection packages a lower theory's soundness as a head start; the proof record does not
   cross the boundary; provability is not the fact.
 - Fixed-point towers: a fixed point settles relative to its lattice; its closed normal form becomes the next
   level's constant, which re-derives its own fixed point.
 - Effective theories: a sealed EFT is calculational closure, not ultimacy; matching is authored at the threshold;
   every level remakes its own fields; no top.
Derived: a seal generates the next stratum by handing down its method as a head start, re-derived at a new bound,
with the growth rate as loss. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 161 CLOSED with four WATSON-derived generation rooms (padding / bounded arithmetic / fixed-point towers / effective theories):
  - PADDING: a result sealed at bound B is re-used at B' only as an opaque membership predicate (L' = {x 1^{2^{|x|^c}} | x in L});
    the old verifier is re-spent at the new length. Only membership crosses, not internal structure — the lossy transform.
    The solver at B' is uniform and re-derived (format check, strip, fresh clock), not a copy; the exponent is consumed.
    Reversers collapse-by-scaling, language-changing padding, method-as-one-scale-recording. P=NP implies EXP=NEXP
    only conditionally.
  - BOUNDED ARITHMETIC: inside a theory provability persists; across S^i_2 to T^i_2 to iEF the settled proof becomes an
    atom (witnessing sentence, reflection instance) consumed by the next level. Reflection Rfn_P packages soundness as
    a head start but the lower-bound record does not cross (Resolution cannot prove its own reflection). Provability
    is not the world fact; Pich-Santhanam feasibility remains conditional on EF not p-bounded.
  - FIXED-POINT TOWERS: a fixed point settles only relative to (L,f) — lfp = meet{x | f(x) le x}, closed by idempotence.
    Monniaux: "replace the inner fixed point by its abstraction"; Aceto: nu D_n(i) becomes a constant of the language
    above but is recomputed there. The normal form discards the settling trace and the cost; the next level re-derives.
    Reversers world-absolute fixed point, non-settling domain (no atom), shared evidence pool (tautological agreement).
  - EFFECTIVE THEORIES: at threshold M the EFT is sealed — "a quantum theory in its own right" — but the seal is
    calculational closure, not ultimacy (Manohar: full theory "might itself be an EFT"). Carried: symmetry content,
    operator basis, matched coefficients at mu approx M. Re-derived: degrees of freedom, power counting, beta running,
    nonanalytic observables. The transfer is a universality-class image (lossy); the field is remade. No top.
    Reversers EFT as fundamental truth, matching authored from the scale matched, tower bottomed in a world-given atom.
USER PROPOSAL DOWNGRADED this run: "space changes between NP and P prevent equivalence — that would be the proof" was
  rejected as a filter per Fig 12 :125-130 (two currencies held apart), Fig 9 :60 (filter not verdict), Savitch
  relativizes, oracles exist both ways, and a space separation would itself be the conclusion not a route to it.
Derived: a seal generates the next stratum by handing down its method as a head start re-derived at a new bound, with
the growth rate as loss and no top. No source constructs an explicit NP-verifiable antichecker set A over SAT truth
tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
