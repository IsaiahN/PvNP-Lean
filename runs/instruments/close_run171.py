from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a one-occasion-fit result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Interactive proof wall crossing originals (Shamir IP PSPACE JACM 1992 poly time verifier exactly poly space proofs randomization interaction; Babai Fortnow Lund MIP NEXP two all powerful noncommunicating provers randomizing poly time verifier multilinearity Schwartz Zippel; MIP star RE Ji Natarajan Vidick Wright Yuen classical verifier entangled provers C qa strictly included C qc; Chou MIP NEXP both inclusions separate frame translations oracle guessed arithmetize; Kalai evolution of proofs prover exponential verifier poly is proving harder than computing interactive proofs information theoretic versus arguments computationally bounded; Pich Santhanam anticheckers conditional proof complexity frame)',
        'bound moves on contact with frame whose closure differs two states never bond directly prover space configuration history never handed only field evaluation samples cross verifier re derives acceptance plus degree discipline soundness is the gap reversers fuse time space verifier author interactive proof as P NP receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; IP contains PH says nothing NP vs P filters',
        'an interactive-proof-wall-crossing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Derandomization seal originals (Impagliazzo Wigderson STOC 97 P BPP unless E has subexponential circuits hard function 2 Omega n PRG working hypothesis not proved BPP not NE unknown certify random Boolean functions open; Nisan Wigderson 1994 equivalence lower bound and pseudorandom sequences NW design weak premise subexp strong BPP P; Kabanets CCC 2000 easiness assumptions hardness tests trade time zero error easy Boolean function truth tables failure certifies hardness test RP subexp ZPP not P; IKW02 easy witness NEXP hard function necessary derandomization MA EXP BPP iff EE BPE; five worlds Algorithmica NP BPP oracle relative; Kabanets Cai MCSP NP natural reduction SAT MCSP would yield hard functions in E cannot construct; ICM survey derandomization basically equivalent circuit lower bounds algebraic Boolean)',
        'BPP P suspected seal randomness axis premise conclusion equivalent difficulty contact with hardness frame reversers derandomization proved hardness assumed conditional as receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Kabanets Cai hinge unconstructed filters',
        'a derandomization-seal result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Average case ell gap originals (ECCC TR26-052 sharp Pessiland NP hard average iff MINLT agnostic learning hard approximate ell 1 o 1 no OWF iff easy O ell Pessiland ruled out iff gap closed revision 1 Lemma 5.10 flaw large constant; Impagliazzo five worlds standard oracle existence Pessiland hard average no OWF need average case lower bound; Bogdanov Trevisan TR06-073 major open whether hard average NP from P not NP negative results techniques; Livne TR09-143 generic sampler modification cannot succeed; Hirahara FOCS 2022 NP hardness learning partial MCSP CMMSA Delta log n; TR26-253 PH average worst case equivalence meta computational relativization barrier oracle Gap MINpKT prBPP but Mild not; Brzuska Couteau fine grained OWF oracle exponential secure average hard but O 1 invert no black box N 1 eps)',
        'ell gap conditionally characterized seal average case axis iff characterization not closure NP hard side proved inapproximability O ell side coAM protocol same problem two closures nothing moved premise would collapse NP coAM reversers characterized gap realized crossing average case hardness established five worlds map of proved',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional iff filters',
        'an average-case-ell-gap result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Oracle differing closures originals (Baker Gill Solovay 1975 recursive A PSPACE complete P A NP A staged diagonal B one string per length block where P i fails query L B in NP B not P B disqualifies uniform diagonalization and uniform simulation; Aaronson Wigderson algebrization low degree extension A tilde all arithmetization based results algebrize NP A not P A tilde oracles both directions non algebrizing needed; Fortnow 1994 role relativization barrier meta theorem technique insensitive evidence pool; Kolokolova barriers as independence RCT models FP A FP B nonstandard models same axioms different verdicts relativized Savitch collapse chain; oracle machine random oracle probability 1 P A not NP A weak evidence; Chang 1994 random oracle hypothesis false IP A not PSPACE A but IP PSPACE; Hartmanis Hopcroft self referential oracle recursion theorem ZF independent)',
        'oracle worlds frames closures differ by construction relativized separation certifies barrier not verdict technique insensitive evidence pool disqualified algebrization finer contact same structure higher resolution reversers relativized separation P not NP oracle world inhabit relativizing technique receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frame relative meta level filters',
        'an oracle-differing-closures result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'conjunctive-gates/mdl-model-selection/absence-of-output/one-occasion-fit: guards multiply so silence not malfunction, acceptance is a strict cost bargain both vacuous and single-occasion terms fail, a term must drop its occasion index to be reusable; conditional A only under NC1/feasible anticheckers'
new = 'conjunctive-gates/mdl-model-selection/absence-of-output/one-occasion-fit: guards multiply so silence not malfunction, acceptance is a strict cost bargain both vacuous and single-occasion terms fail, a term must drop its occasion index to be reusable; + interactive-proofs/derandomization-seal/average-case-ell-gap/oracle-differing-closures: a seal is certified by contact with a frame whose closure differs, IP=PSPACE and MIP=NEXP are structures relating two frame closures, BPP=P and the ell-gap are suspected seals on other axes, oracles are constructed differing closures that certify barriers not verdicts; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 171: what certifies a seal — contact with a frame whose closure differs (30 Nov 2026)
 - Interactive proofs: IP=PSPACE and MIP=NEXP are structures relating two frame closures; only samples cross;
   soundness is the gap; the verifier gains access, no atom moves.
 - Derandomization: BPP=P is a suspected randomness-axis seal; premise and conclusion are equivalent in difficulty;
   the explicit hard witness is unexhibited (Kabanets-Cai hinge).
 - Average case: the ell-gap is a conditionally characterized seal, open in both directions; Pessiland is a world,
   not a verdict.
 - Oracles: constructed differing closures certify barriers on techniques, not world verdicts; algebrization is the
   same structure at finer resolution; oracle-ensemble agreement is refuted by the Boolean frame.
Derived: a seal moves only on contact with a frame whose closure differs, ranged against an anchor neither frame moves.
Reversers named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 171 CLOSED with four WATSON-derived seal-certification rooms (interactive proofs / derandomization seal / average-case ell-gap / oracle differing closures):
  - INTERACTIVE PROOFS: Fig 6 :23-25 "the bound moves only on contact with a frame whose closure differs"; Fig 13
    :74-76 a structure sits between the two states. IP=PSPACE (Shamir) and MIP=NEXP (Babai-Fortnow-Lund) are frame
    closures related through a protocol: the prover's polynomial-space configuration history is never handed over —
    only field-evaluation samples cross, and the verifier re-derives the acceptance value under a degree discipline.
    Soundness IS the gap (completeness 1 vs soundness 1/2). MIP*=RE pushes the same shape to the limit (classical
    poly-time verifier vs entangled provers reaching RE, C_qa strictly inside C_qc). Reversers fuse time and space,
    verifier as author, interactive proof as P-vs-NP receipt (IP contains PH but says nothing about NP vs P).
  - DERANDOMIZATION: BPP=P is a suspected seal on the randomness axis. The premise (a hard function in E with circuit
    complexity 2^{Omega(n)}, Impagliazzo-Wigderson) and the conclusion are equivalent in difficulty: Nisan-Wigderman
    show quick PRG iff hard function; IKW02 shows even nondeterministic derandomization of promise-BPP yields an NEXP
    lower bound, and EXP=BPP iff EE=BPE. The premise is a "working hypothesis"; no explicit hard function in any small
    class is exhibited anywhere. Kabanets-Cai is the hinge: a natural SAT-to-MCSP reduction over truth tables would
    yield explicit hard functions in E, and its authors state they cannot construct it. Reversers derandomization as
    proved, hardness assumed established, conditional derandomization as a BPP=P receipt.
  - AVERAGE-CASE ELL-GAP: ECCC TR26-052 gives an iff-characterization on the advice-of-sampling parameter — NP hard
    on average iff MINLT hard at ell^{1-o(1)}; no OWF iff easy at O(ell). The NP-hard side is a proved
    inapproximability (optimal up to polylog unless NP subset coAM); the O(ell) side sits in a coAM protocol. The gap
    is open in both directions (revision 1 retracts the small-superconstant regime). Impagliazzo's five worlds are
    oracle-relative conditionals; Bogdanov-Trevisan place average-case hardness of NP as open with technique barriers;
    TR26-253 shows the worst-case-sibling gap reduction fails on an oracle. Reversers characterized gap as realized
    crossing, average-case hardness as established, five worlds as a map of proved facts.
  - ORACLE DIFFERING CLOSURES: BGS construct two recursive sets with opposite verdicts by design — oracle A
    (PSPACE-complete) closes P^A=NP^A via relativized Savitch; oracle B is a staged diagonal antichecker (one string
    per length block, placed where P_i fails to query). A relativized separation certifies a barrier on techniques,
    not a world verdict. Algebrization (Aaronson-Wigderson) is the same structure at finer resolution: arithmetization
    itself algebrizes, and oracles (A, A-tilde) exist for both directions. Chang et al. 1994: IP^A != PSPACE^A with
    probability 1 over oracles, yet IP=PSPACE — oracle-ensemble agreement is worthless as world evidence.
    Hartmanis-Hopcroft: the relativized question can be ZF-independent. Reversers relativized separation as P not NP,
    oracle as a world we inhabit, relativizing technique claimed as receipt.
Derived: a seal is certified only by contact with a frame whose closure differs, ranged against an anchor neither
  frame can move. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes
  the ell-gap, or crosses Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
  eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
