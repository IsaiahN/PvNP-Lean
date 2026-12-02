from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'an oracle-differing-closures result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Antichecker construction problem originals (Lipton Young STOC 1994 zero sum games Newman min max every language small hard multisets if SAT no poly circuits n O c formulas no circuit n c classifies more than two thirds counting not generator; Pich Santhanam ECCC TR23-199 witnessing formulas w n k f forall Pi b 1 feasibly constructible anticheckers open; constructive separations Chen Jin Santhanam Williams refuter counterexample per C algorithm constructiveness opposite of complexity barrier Kolmogorov detection cannot be constructive; Muller Pich TR17-144 anticheckers make lower bound short n O 1 formula versus 2 O n truth table constructive only weak closures parity AC0 k clique monotone in APC1 approximate counting import; Kabanets Cai MCSP natural property easy test breaks PRG generator inside natural proofs wall; Gutfreund Shaltiel Ta-Shma CCC 2005 per algorithm refuter three formulas non black box uses code conditional on algorithm erring; Pich Santhanam Simons open problems witnessing function exists under OWF plus E hard subexp construct without assuming more than assumption witnessed open)',
        'non uniform existence min max counting certifies budget poly s suffices never touches generator explicit p time generator Open Problem 1 reversers counting presented as construction witness from stronger hardness per algorithm refuter non uniform set as artefact',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional witnessing filters',
        'an antichecker-construction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'EF provability originals (Pich Santhanam 2312.08163 Condition 1 feasible anticheckers S1 2 proves p time function generates anticheckers SAT Condition 2 witnessing NP not P poly Theorem 1 item 1 mere truth needs EF plus w k f item 2 S1 2 provability lands conclusion on EF S1 2 EF correspondence p size EF proofs; efficient MinMax exponential precision APC1 feasible version missing anticheckers in APC1 translate EF plus dWPHP PV one notch too strong; Khaniki Pich Sokolov CCC 2026 EF strong enough prove anticheckers assumption; Arteche Khaniki Pich Santhanam ICALP 2024 unconditional crossing would already imply NP not SIZE n k every k; Oliveira TR25-041 EF not p bounded major open Cook 1975 derives P not NP from it premise never established; Pich Santhanam FOCS 2019 lose lose EF either no efficient proofs of lower bound tautologies or hard tautologies whose hardness EF cannot establish; Pich APAL 2015 PV true universal theory cannot prove SAT not in circuits n k unless subexponential formula approximation; Pitassi Tzameret zero superpolynomial lower bounds even Frege believed harder than circuit lower bounds)',
        'premise pair EF not p bounded plus S1 2 provability load bearing provability upgrades declared truth to EF verifiable grounding only route keeping conclusion at EF not EF plus axioms S1 2 provability not automatic reversers EF assumed super polynomial provability automatic conditional as unconditional',
        'crosses_to_P_vs_NP=true returned by room but DOWNGRADED TO FILTER per Fig 9 :60 and reverser_flag_notice: the crossing is double-conditional (feasible-antichecker provability AND EF not p-bounded), gives only SAT_n outside Circuit[n^{epsilon k}] for infinitely many n with exponent slack epsilon less than 1, and Arteche et al. show an unconditional version would already BE the separation - so no receipt; no P!=NP claim',
        'an ef-provability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Natural proofs circumvention originals (Razborov Rudich natural proofs property constructive Gamma weak poly 2 n large 2 2 n delta useful excludes SIZE s superpolynomial conditional PRG 2 n eps unconditional only discrete log exponential; Rudich super bits naturale conjectures NP constructive APC1 cannot prove injective super bits conjectures not theorems; Kabanets Cai MCSP natural reduction SAT MCSP size preserving Karp would yield E superpolynomial all known NP completeness proofs natural; Saks Santhanam natural reduction Turing reductions Murray Williams not locally reducible unless P NP; Chow almost natural quasi polynomial density discrimination separates NP P poly only where hard PRGs exist self defeating; Williams 1212.1891 constructivity unavoidable NEXP not C iff polytime useful property no P natural properties iff derandomization largeness inherent in techniques; Carmosino natural properties imply learning compression witness doubles as distinguisher)',
        'barrier blocks constructive plus large plus useful truth table property NP checkable antichecker small circuits Williams constructivity unavoidable equivalence filter both sides reversers natural claimed non natural largeness hidden in construction barrier conditional read unconditional',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; pseudorandomness conditional filters',
        'a natural-proofs-circumvention result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Nonrelativizing techniques originals (Aaronson Wigderson algebrization relativize to A and low degree extension A tilde all arithmetization based nonrelativizing results algebrize IP PSPACE MIP NEXP MA EXP not P poly any resolution needs non algebrizing nearly precise limit new methods; Shamir IP PSPACE arithmetizes QBF sum check fails relativize algebrizes; Babai Fortnow Lund MIP NEXP multilinearity low degree testing against oracle held function; Razborov Rudich filter class cheap eliminations; Williams JACM 2014 NEXP not ACC0 circumvents natural proofs via diagonalization SUCCINCT 3SAT completeness non relativizing non algebrizing oracles NEXP A subset ACC A slightly faster SAT algorithms read structure black boxes destroy first witnessed separation all three filters fail class far above frontier; Williams 1212.1891 Theorem 1.2 NEXP not C iff polytime algorithm useful against C at P poly needs largeness RR blocks modulo PRG shape necessary not sufficient)',
        'one realized crossing NEXP not ACC0 uniform SAT algorithm reads structure oracle access destroys plus diagonalization non relativizing non algebrizing non natural simultaneously class far above frontier at P poly needed property is what RR block shape necessary not sufficient reversers arithmetization only expands closure Williams as P NP route renaming does not change closure',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional route filters',
        'a nonrelativizing-techniques result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'interactive-proofs/derandomization-seal/average-case-ell-gap/oracle-differing-closures: a seal is certified by contact with a frame whose closure differs, IP=PSPACE and MIP=NEXP are structures relating two frame closures, BPP=P and the ell-gap are suspected seals on other axes, oracles are constructed differing closures that certify barriers not verdicts; conditional A only under NC1/feasible anticheckers'
new = 'interactive-proofs/derandomization-seal/average-case-ell-gap/oracle-differing-closures: a seal is certified by contact with a frame whose closure differs, IP=PSPACE and MIP=NEXP are structures relating two frame closures, BPP=P and the ell-gap are suspected seals on other axes, oracles are constructed differing closures that certify barriers not verdicts; + antichecker-construction/ef-provability/natural-proofs-circumvention/nonrelativizing-techniques: the proof obligations are constructible, EF-provable, barrier-evading, non-uniform existence vs explicit generator is the gap, one real crossing exists (NEXP not ACC0, class far above frontier), EF room flag downgraded to filter (double-conditional); conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 172: the proof obligations for the open seals (30 Nov 2026)
 - Antichecker construction: non-uniform existence (min-max/counting, certifies only the poly(s) budget) vs
   explicit p-time generator (Open Problem 1). Reversers counting as construction, witness from stronger hardness.
 - EF provability: the premise pair (EF not p-bounded + S1_2 provability) is load-bearing; provability upgrades
   declared truth to EF-verifiable grounding and is the only route keeping the conclusion at EF. Room returned
   crosses_to_P_vs_NP=true - DOWNGRADED TO FILTER: double-conditional, exponent slack, and an unconditional
   version would already BE the separation.
 - Natural proofs: blocks constructive+large+useful truth-table properties; Williams shows constructivity
   unavoidable; Chow's discrimination is almost-natural, PRG-conditional - the canonical false circumvention.
 - Non-relativizing: one real crossing exists (NEXP not ACC0, uniform SAT algorithm reading structure oracles
   destroy, plus diagonalization) - but the class is far above the frontier, and at P/poly the needed property
   is what Razborov-Rudich block: shape necessary, not sufficient.
Derived: proof = import, constructible + EF-provable + barrier-evading. Reversers named; EF flag downgraded.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 172 CLOSED with four WATSON-derived proof-obligation rooms (antichecker construction / EF provability / natural proofs circumvention / non-relativizing techniques):
  - ANTICHECKER CONSTRUCTION: the gap is non-uniform existence vs an explicit polynomial-time generator. Lipton-Young
    give, per n and size s=n^c, a multiset A of size n^{O(c)} via Newman/min-max on the input-vs-circuit zero-sum game -
    the counting certifies the BUDGET (poly(s) points suffice) and never touches the generator. Pich-Santhanam list the
    witnessing function as Open Problem 1; the known construction runs through OWF + subexponential E-hardness (an import
    strictly stronger than the assumption witnessed); GST's refuter fires per-algorithm, only on known failure.
    Muller-Pich: the antichecker is what makes a lower bound a short n^{O(1)} propositional formula instead of a
    2^{O(n)} truth-table formula - constructed only for weak closures (parity vs AC^0, k-clique vs monotone, in APC_1).
    Reversers counting presented as construction, witness from stronger hardness, non-uniform set as artefact.
  - EF PROVABILITY: the premise pair is load-bearing (Theorem 1: mere truth needs EF+w^k(f); S^1_2 provability lands the
    conclusion on EF via the correspondence). What is missing: an APC_1-feasible MinMax (exponential-precision counting
    is what exists), and even that lands in EF+dWPHP(PV) - one notch too strong. Oliveira: EF not p-bounded is a major
    open problem (Cook 1975 derives P!=NP from it; the premise never established). Pich-Santhanam FOCS 2019: lose-lose -
    either EF has no efficient lower-bound-tautology proofs, or hard tautologies exist whose hardness EF cannot feasibly
    establish. Pich APAL 2015: PV cannot even prove SAT not in circuits n^k. Arteche et al.: an unconditional crossing
    would already imply NP not in SIZE[n^k] for every k.
    *** FLAG DOWNGRADED ***: the room returned crosses_to_P_vs_NP=true. Per Fig 9 :60 and reverser_flag_notice.md the
    flag is DOWNGRADED TO FILTER: the crossing is double-conditional (feasible-antichecker provability AND EF not
    p-bounded), the conclusion is only SAT_n outside Circuit[n^{epsilon k}] for infinitely many n with epsilon < 1, and
    an unconditional version would itself be the separation - so it is conditional, not a receipt. No P!=NP claim.
  - NATURAL PROOFS: the barrier blocks exactly a truth-table property that is constructive (poly(2^n), weak Gamma),
    large (density 2^{-poly(n)}), and useful (excludes SIZE(s)) simultaneously - i.e. an NP-checkable antichecker for
    small circuits, which doubles as a PRG distinguisher. Conditional on 2^{n^eps}-hard PRGs; unconditionally it bars only
    discrete-log exponential bounds. Rudich's super-bits push to NP-constructivity but are conjectures (APC_1 cannot prove
    injective super-bits exist). Williams: constructivity is UNAVOIDABLE (NEXP not in C iff a poly-time useful property
    exists), and "no P-natural properties" is itself equivalent to derandomization. Chow's discrimination is the canonical
    false circumvention: almost-natural (quasi-polynomial density), useful only where hard PRGs exist. Reversers natural
    claimed non-natural, largeness hidden inside a construction (Razborov's f xor SAT_n trick), barrier conditional read
    as unconditional.
  - NON-RELATIVIZING TECHNIQUES: Aaronson-Wigderson define the finer closure (A, A-tilde) and show ALL arithmetization-based
    non-relativizing results algebrize (IP=PSPACE, MIP=NEXP, MA_EXP not P/poly) - escaping relativization by arithmetic
    simulation only EXPANDS the oracle frame, it does not differ from it. One real crossing exists: Williams' NEXP not ACC^0 -
    simultaneously non-relativizing, non-algebrizing and non-natural, via a uniform ACC-SAT algorithm that beats brute force
    by reading structure oracle access destroys ("significant improvements over exhaustive search necessarily exploit structure
    in instances that black-box methods cannot see"), plus diagonalization over SUCCINCT 3SAT. But ACC^0 is far above the open
    frontier, and at C = P/poly the needed constructive+useful+large property is exactly what Razborov-Rudich block modulo
    PRGs - the shape is NECESSARY, not sufficient. Reversers claimed-non-relativizing that actually relativizes, Williams as
    a P-vs-NP route, algebrization evaded by renaming (a renamer must exhibit a concrete inclusion false under some (A, A-tilde)).
Derived: the proof is an import - constructible, EF-provable, barrier-evading. The EF room's crossing flag was downgraded
  to a filter (double-conditional). No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
  realizes the ell-gap, or crosses Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
  eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
