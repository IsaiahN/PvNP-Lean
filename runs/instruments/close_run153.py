from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a large-compressible-gap result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Abstract interpretation originals (Cousot Pouset 1977 POPL unified lattice model summary simple to obtain but inaccurate tolerate imprecise answer without full execution detail; 1979 POPL approximation operator upper closure operator Moore family complete lattice isotone adjoined functions Galois connection best predicate transformer maximum information; 1979 PORTM complete lattices of retractions preclosure quasiclosure closure operators; 1992 JLC soundness correctness relation concrete abstract semantics not magnitude widenings narrowings relaxation; 1992 PLILP finite chain domains widening buy convergence reuse retaining more detail lose tractability; 2014 POPL Galois connection calculus typed composable language independent connectors; 1511.06965 constructive Galois alpha best abstraction gamma alpha N expansive alpha gamma P reductive optimal lose no more than necessary precise lose no information soundness derived; 2011 FoSSaCS reduced product iterated reduction satisfiability SMT only decision procedure no completeness claim)',
        'T A alpha throws distinctions concrete x coarser vocabulary holds T E gamma spreads abstract result every compatible situation R T gap x gamma alpha x upper closure operator expansive surplus concretized abstraction over original detail discarded gamma cannot tell apart measures abstract domain representational capacity what coarser cannot hold not truth reusability alpha x equals alpha x prime portable to class summary not fingerprint optimal versus precise reversers lossless identity alpha copy no gap no reuse gamma authored gamma alpha x equals x zeros instrument gap magnitude as truth verdict',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SMT decision procedure only filters',
        'an abstract-interpretation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Rate distortion originals (Shannon 1948 source transmitter channel receiver destination round trip entropy redundancy no fidelity criterion; Shannon 1959 fidelity criterion origin; rate distortion theory encoder f n sequence X decoder g n reconstruction Xhat minimize distortion R D non increasing in D; Blau Michaeli 1901.07821 rate distortion perception tradeoff p Xhat X full reference distortion Delta x xhat zero iff equal R D min I X Xhat subject E Delta D decoder disregard input sample p X perfect perceptual quality very poor distortion; quantization classification forward stage reconstruction inverse stage x minus Q x quantization error noise distortion many to few irreversible core lossy compression; lossy compression inexact approximations partial data discarding transform coding targeted discard lower bandwidth; transform coding change basis lossless reversible on its own quantization coarsening creates gap lower quality copy)',
        'T A encoder transform then quantization throws detail maps continuous input countable coarser code reusable T E decoder xhat gap E Delta X Xhat reconstruction distortion what coarser code cannot hold quantization many to few irreversible discarded detail is compression R D monotone non increasing D zero distortion Xhat X R at least H X no compression reversers lossless discards nothing cannot compress decoder tuned inputs perceptually faithful poor distortion full reference measure as truth perception at odds',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; compression perception gaps model internal at best conditional filters',
        'a rate-distortion result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Lossless join originals (lossless join decomposition relation r schema R onto R1 R2 iff pi R1 r natural join pi R2 r equals r gap empty criterion intersection arrow difference in F plus; chase algorithm distinguished variables tuple original must hold subscripted variables what coarser cannot hold row chased all distinguished certifies gap empty stalled row spurious tuple witness Aho Beeri Ullman Maier Mendelzon Sagiv 1979; join dependency times R1 Rn iff natural join projections r trivial if one Ri R no coarsening no sound complete axiomatization implication decidable; Zaiane 1998 spurious tuples absent join attributes candidate key one side; data e education iff R1 intersection R2 determines R1 minus R2 in F plus intersection determines one side; 2602.21213 topological relational theory for every instance r satisfying F universal quantifier blocks sample specific and clean sample reversers dependency preservation union Fi plus equals F plus nerve H1 computable obstruction not replace chase; 2609.11141 LLMs normalize databases recurring failures dependency inference decomposition inter table constraints evidence extraction violation diagnosis decomposition planning separate generation verification; Fagin 1981 DK NF domain key constraint characterized intrinsically not observed tuples bounded domain combinatorial consequences)',
        'x relation r T A project coarser schemas throws attributes T E natural join projections surplus spurious tuples combinations coarser schemas cannot exclude discriminating attribute discarded lossless condition intersection keys one piece no new combination gap empty dependency preservation constraints survive going up chase gap certificate distinguished versus subscripted reversers keep all attributes trivial join dependency vacuously lossless gap zero by construction author join from tuples tested reverse direction of fit well behaved join sample read as proof confuse superset equality',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; join dependency implication decidable stays database theory filters',
        'a lossless-join result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Coarse graining originals (0910.2097 information loss single Wilson RG step conditional entropy fast variables integrated out slow held fixed positivity decrease informational entropy does not necessarily imply irreversibility entropy depends shrinking degrees of freedom; 1710.05787 geometric information loss relevant directions distances maintained under flow irrelevant directions distances contract RG exponents universality information theoretic justification flow model manifold coarse graining; quant ph 0405168 Kadanoff block spin construction spins lattice Wilson White reconstruct quantum phase transitions first principles; 0704.2945 fidelity versus entanglement von Neumann entropy bipartite often fails intrinsic irreversibility information loss choose fidelity measure not verdict; cond mat 0610375 c theorem entanglement entropy Lorentz strong subadditivity monotonic c function; hep th 9805015 c function trace energy momentum decreases monotonic decoupling positive norm massive modes flow many to one noninvertible; 2104.04482 inverse RG image super resolution deep conv nets renormalized configuration reproduces original at all temperatures approximate temperature rescaling fit not recovery erased detail; hep th 0102199 CTP coarse grained effective action integrates fluctuations discarded detail returns backreaction noise stochastic expected exact versus approximate RG)',
        'discarded microscopic detail irrelevant directions distinguishability contracts under flow microscopically distinct collapse one coarse description reusability universality T E learned prior not inverse of T A inverse RG fitted very configuration reproduces it approximate rescaling not recovery flow many to one erased detail no preimage round trip gap contraction lost entropy backreaction noise reversers inverse fitted configuration coarse grained gap zero by construction detail preserving coarse graining injective no reuse lost entropy as verdict blocked Apenko Zhou',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; RG information measures filters',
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
old = 'drive manufactures a gradient seeking a large compressible gap but its own output is not success, the third guard checks newness against ground; conditional A only under NC1/feasible anticheckers'
new = 'drive manufactures a gradient seeking a large compressible gap but its own output is not success, the third guard checks newness against ground; + abstract-interpretation/rate-distortion/lossless-join/coarse-graining: round trip gamma-after-alpha gap measures what the coarser description cannot hold, not truth, zero only by no coarsening or fitted reconstruction; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 153: the round trip measures what the coarser description cannot hold (30 Nov 2026)
Fig 1 :68-78 mined: going up (alpha) throws away detail for reusability; coming back (gamma) puts the abstract
result into a situation; the round-trip gap gamma-after-alpha measures what the coarser description cannot hold.
Four differing rooms all close negative.
 - Abstract interpretation: gamma-after-alpha is the upper closure operator; optimal vs precise; the gap is
   lost representational capacity, not truth.
 - Rate-distortion: the encoder/decoder distortion is the gap, zero only when nothing is compressed; a decoder
   tuned to its inputs can look faithful with poor distortion.
 - Lossless join: project to coarser schemas and join back; spurious tuples are the gap, empty iff retained
   intersection keys a piece; vacuous losslessness by keeping all attributes.
 - Coarse-graining: contraction of irrelevant directions is the gap and universality is reusability; an inverse
   fitted to the configuration it coarse-grained zeros the gap without recovery.
Derived: the round-trip gap is a measure of lost representational capacity, never a truth verdict, and is hidden
only by no coarsening or a reconstruction fitted to its input. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 153 CLOSED with four WATSON-derived round-trip rooms (abstract interpretation / rate-distortion / lossless join / coarse-graining):
  - ABSTRACT INTERPRETATION: T_A = alpha (throw away distinctions for a reusable summary), T_E = gamma (spread the
    result over compatible situations), R_T = gamma(alpha(x)) is exactly the upper closure operator (N subset of
    gamma(alpha(N)) expansive; alpha(gamma(P)) subset of P best-abstraction/reductive, Cousot 1977/79/92). It measures
    the abstract domain's representational capacity — what the coarser description cannot hold — not truth. Optimal =
    lose no more than necessary; precise = lose nothing at all; soundness is derived from abstraction, not designed.
    Reversers lossless identity alpha (a copy, no reuse), gamma authored so gamma(alpha(x))=x (zeros the instrument),
    gap magnitude read as a verdict.
  - RATE-DISTORTION: encoder/decoder round trip, R_T = E[Delta(X,Xhat)] reconstruction distortion; R(D) monotone
    non-increasing, at D=0 Xhat=X and R>=H(X) (no compression). Quantization is many-to-few and irreversible, and the
    discarded detail IS the compression. Reversers a lossless scheme discarding nothing (cannot compress), a decoder
    tuned to its inputs (Blau-Michaeli: perfect perceptual quality with very poor distortion), distortion as a truth verdict.
  - LOSSLESS JOIN: r decomposed onto coarser schemas R1..Rk; project then natural join gives a superset, and the
    surplus spurious tuples are exactly what the coarser schema cannot hold. Lossless iff the retained intersection
    keys one side ((R1 intersect R2) arrow R1\R2 in F+), dependency preservation keeps constraints through going up,
    chase distinguished vs subscripted variables certify the gap. Reversers keep all attributes (trivial join dependency,
    gap zero by construction), author the join from the tuples tested, read a clean sample join as proof of identity.
  - COARSE-GRAINING: a Wilson/block-spin step integrates out fast variables; the discarded detail is the irrelevant
    directions whose distinguishability contracts under the flow — universality is reusability gained by erasure (RG
    information loss and geometry). Coming back is a learned/fitted inverse, not recovery of erased detail (inverse-RG
    super-resolution). Reversers an inverse fitted to the very configuration it coarse-grained (gap zero by construction),
    a detail-preserving coarse-graining with no reuse, and reading lost entropy as a verdict (Apenko, Zhou block this).
Derived: the round-trip gap is a measure of lost representational capacity, never a truth verdict, and is hidden only
by no coarsening or a reconstruction fitted to its input. No source constructs an explicit NP-verifiable antichecker
set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
