from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a forensic-accounting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Binary decision diagrams / ordered decision diagrams originals (Bryant 1986 IEEE Trans Computers C-35(8) Reduce to canonical form O(|G| log |G|) Apply O(|G1||G2|) computed table memoization entries (v1,v2,op)->u; Shannon cofactoring f|xi=0 and f|xi=1 merge isomorphic subgraphs eliminate nodes with identical children; ROBDD canonical unique up to isomorphism for a fixed variable order; Bollig and Wegener 1996 improving variable ordering NP-complete; ECCC TR14-167 minimization and width NP-hard; ECCC TR99-048 synthesis size increase after optimal reordering; external memory Arge Adiar sort(N) I/O and N log N time unique-node table failure breaks canonicity; Wikipedia multiplication function exponential in every ordering BDD construction solves NP-complete SAT and coNP-complete tautology)',
        'the proposed enumerate/sort/collapse/memoize/log algorithm maps to Shannon cofactoring and n! ordering search (the hard step), imposing a fixed variable order (canonicality), ROBDD reduction (genuine collapse relative to a fixed order), Apply computed table (memoization), and an O(|G| log |G|) or sort(N) log factor in TIME not in representation size; cause and effect are reversed because collapse and memoization are consequences of a fixed order, not a method to find it',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP-hard ordering and exponential-in-every-order functions block the universal claim',
        'a BDD result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Metamaterials originals (transmission studies of left-handed materials arXiv cond-mat/0105618 transfer-matrix EM simulation checked against measurement for split-ring resonators and negative index; Pendry transformation optics Science 2006 electromagnetic fields redirected at will and cloaking prescription; microwave cloak demonstration Science 2006; ultrasonic metamaterials with negative modulus Nature Materials 2006 homogenized theory agrees with experiment near 30 kHz; homogenization by dual interpolation coarse-grained fields satisfy Maxwell equations and boundary conditions exactly; microwave photonic crystal negative index band structure versus wedge measurement no fit parameters; oligomodal mechanical metamaterials negative or positive Poisson ratio by compression rate; microacoustic metagratings FEM with linearized Navier-Stokes and measurement at 1.8-2.2 MHz)',
        'verification here means electromagnetic acoustic or mechanical simulation checked against experimental characterization against effective-medium predictions; losses and fabrication constraints are design limits, not complexity boundaries',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; effective-medium prediction is physical',
        'a metamaterials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Topology optimization originals (SIMP 99-line Matlab code 2001 compliance minimization density penalization optimality criteria mesh-independency filter; stiffness design geometrically nonlinear adjoint sensitivities and method of moving asymptotes filtering continuation; eigenvalue maximization localized eigenmode removal; topAC99 Allen-Cahn filter-free phase field 60x40 to 300x200 meshes 121002 degrees of freedom 0.7 to 1.2 percent overhead 78-92 iterations; Allen-Cahn residual-constrained augmented Lagrangian mesh-independent interface bandwidth 1.4 to 12.3 percent compliance elevation binarization equal or superior in 45 of 48 cases; volume-controlled level-set quantitative regularized-volume drift estimate; open source Python 3D single precision GPU adjoint agreed with finite differences to 1.7e-6 and Ansys to 4.1e-10 at 33.5 million elements; Stokes-Darcy level-set existence of minimizers continuous Frechet differentiability)',
        'verification here is engineering verification: convergence iteration counts mesh independence under refinement sensitivity checks against finite differences volume preservation and binarization audits; existence of minimizers is analysis inside the design frame',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; mesh independence is numerical',
        'a topology-optimization result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Nanophotonics originals (single photon emitter deterministically coupled to topological corner state Nature 2024 Purcell factor 3.7 g2(0)=0.024 measured resonance 898 nm versus FDTD simulation fabrication mismatch; photonic-plasmonic nanoantennas second harmonic excitation spectroscopy; Purcell enhancement hBN emitter arXiv 2108.05268 factor about 15 theoretical maximum about 190 not achieved; 1550 nm telecom QD cavity FDTD Q about 8000 experimental Q about 2000 fivefold lifetime reduction g2(0)=0.10; deterministic NV GaP S1 cavity measured Purcell 25 calculated 100; metasurface generalized laws of reflection and refraction with vortex beam; coherent control plasmonic nanoantennas optical eigenmodes crosstalk reduction 70 and 55 percent; generalized Snell law all-dielectric metasurfaces section 3.2 Verification analytical formulas checked by FDTD deflection 30.3 versus theoretical 31.3 degrees)',
        'verification here means optical measurement checked against theory or FDTD simulation; section 3.2 Verification is an optics section, not a complexity section',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; measurement versus simulation is physical',
        'a nanophotonics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'stego undetectability distributional not NP; conditional A only under NC1/feasible anticheckers;'
new = 'stego undetectability distributional not NP; + bdd/metamaterials/topology/nanophotonics; BDD log factor is time not size, ordering NP-hard; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 104: BDD derivation of the proposed algorithm plus three physical closures (2026-11-29)

 - Binary decision diagrams: the user's enumerate/sort/collapse/memoize/log algorithm was derived
   against primary sources. Shannon cofactoring gives 2^n leaves and n! order search (the hard step);
   imposing a fixed variable order makes the representation canonical; ROBDD reduction merges
   isomorphic subgraphs; Apply's computed table memoizes; Reduce is O(|G| log |G|) and external-memory
   sort(N) gives a log factor in time and I/O, NOT in representation size. Finding an optimal ordering
   is NP-complete (Bollig and Wegener 1996); even constant-factor approximation is NP-hard unless
   P=NP; multiplication needs exponential nodes in every ordering; BDD construction can be exponential
   even when the final BDD is small. Cause and effect reversed: collapse and memoization are
   consequences of a fixed order, not a method to find one. No A, no crossing.
 - Metamaterials: effective-medium simulation versus characterization. No A.
 - Topology optimization: mesh independence, adjoint checks, binarization audits; existence of
   minimizers is in-frame analysis. No A.
 - Nanophotonics: optical measurement versus FDTD; section 3.2 Verification is optics. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 104 CLOSED with four differing imports (BDD / metamaterials / topology optimization / nanophotonics):
  - BDD: derived the user's proposed algorithm against primary sources. Bryant 1986: Reduce O(|G| log|G|),
    Apply O(|G1||G2|), computed table (v1,v2,op)->u is his own memoization. Canonical form requires a
    FIXED variable order plus reduction. Bollig and Wegener 1996: improving variable ordering is
    NP-complete; ECCC TR14-167: minimization and width NP-hard; constant-factor approximation NP-hard
    unless P=NP. Multiplication and its middle bit need exponential nodes in EVERY ordering. BDD
    construction can take exponential time even when the final BDD is small (it solves SAT/TAUT).
    External-memory sort(N) gives a log factor in TIME/I/O, not a logarithmic-size representation.
    Reversal: enumerate/sort/collapse/memoize are consequences of a fixed order, not a way to find it.
    No A, no ell-gap, no crossing.
  - METAMATERIALS: transformation optics, negative index, effective-medium checks. No A.
  - TOPOLOGY OPTIMIZATION: adjoint sensitivities, mesh independence, binarization audits. No A.
  - NANOPHOTONICS: Purcell factors, FDTD versus optical measurement. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Integrated into L2 import ledger and static SVG footer. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
