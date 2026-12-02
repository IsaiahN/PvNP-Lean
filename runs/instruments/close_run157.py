from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a savitch-equal-closure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Formal systems pair originals (SEP classical logic soundness derivable only if valid completeness converse valid only if derivable together deducible iff valid go back forth model theoretic proof theoretic transferring properties; SEP model theory completeness first order T entails phi iff proof T proves phi entails and proves express exactly same relation model theorists avoid double use; SEP proof theory Bernays 1927 as few rules rather put much into axioms Gentzen introduction elimination rules every connective Hilbert Gentzen equivalent deduction theorem change role; SEP proof theoretic semantics rules come pairs I E not deducible literal only justified general proof theory intensional epistemological model theory extensional metaphysical term coined not leave semantics denotationalism alone internal semantics; SEP formalism Curry Howard correspondence provable formulae type ascriptions terms proofs proposition type of proofs computational takes term primary applicability metatheory objections; Arazim place of model theory core proof derivative or on a par rank question; meta logical framework 2025 equivalence syntactic semantic via Galois connection institution collapse risk when equivalence one fact)',
        'syntax and semantics lockstep neither built other soundness completeness converse directions one bridge I E justified not derived Curry Howard role crossing not rise reversers rank model theory core proof derivative reduction rules more fundamental axioms shared fact collapse entails proves same relation agreement no information',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Galois equivalence meta level filter collapse risk',
        'a formal-systems-pair result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Duality adjunction originals (nLab adjunction pair 1 morphisms dual to each other Lambek 1982 unit counit left inverse from below right inverse from above equivalence special case invert; nLab Galois connection order reversing f g a less g f a b less f g b correspondence restriction fixed points inequalities equalities both maps one relation polarity same evidence flag; nLab duality Lawvere Rosebrugh space quantity theory example correspondence not reduction adjunction more general than perfect duality hierarchy reading filtered; SEP category theory adjoint functors conceptual inverses unique iso equivalence special case adjointness no rating forgetful free senior; nLab Stone duality category Stone spaces dual Boolean algebras dualizing object 2 Loc Frm op not very deep same evidence empty crossing; nLab dual adjunction preserve symmetry contravariant Galois posetal case; nLab Isbell duality O adjoint Spec presheaves spaces copresheaves quantities algebras self dual fixed points)',
        'adjunction rank free role exchange unit counit opposite directions conceptual inverses Galois correspondence fixed point restriction not promotion Stone Isbell coequal algebra geometry reversers hierarchy reduction framing one side foundational syntax primary semantics derivative same evidence pair crossing no information',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P versus NP unsolved belief not proof filter',
        'a duality-adjunction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Biology two kind originals (SEP genotype phenotype map many many any genotype many phenotypes different genotypes same phenotype phenotype historically manifestation of genotype rank smuggle; Genes without prominence 2014 no contiguous information flow genotype phenotype peptide folding insurmountable barrier upward flow then invert rank attractor more fundamental downward causation mirror reverser; developmental plasticity 2017 norm reaction not determinate property genotype conditioned inherited environmental information genotype repertoire crossing norms no consistent ordering; Why central dogma 2015 irreversibility translation digital nucleic acids to analog proteins exclusion principle not rank; generalising central dogma 2508.04085 division labour transmission expression transmitter expressor spontaneous symmetry breaking queen worker germline soma micronucleus macronucleus no senior; EMBO complementarity 2010 unifactorialism DNA only causal agent DNA proteins mechanically related complementarity mutually exclusive equally necessary structure function irreducible; NHGRI dogma information flows only one direction DNA RNA protein popular rank smuggle Crick negative silent machinery control)',
        'genotype phenotype many many lockstep neither individuates other norm repertoire crossing reaction norms central dogma division labour transmitter expressor role not hierarchy rank smuggled directional arrow mutual information symmetric extra semantic posit reversers reduce phenotype genotype blueprint invert rank one kind senior shared fact agreement tautology',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ECCC TR23-199 conditional filters',
        'a biology-two-kind result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Role swap originals (Sacks 1974 turn taking rule set reapplies next transition relevance place recursively until transfer effected speakership slot passes minimized gap overlap no senior arbiter; REST Fielding 2000 intermediary both client server forward translation component includes both connectors dynamic proxy tunnel client server roles not levels; P2P reference architecture 2006 servent both client server all peers equivalent functionality consumer provider permanent provider violates architecture; reciprocal altruism 2016 reversal roles sometimes gives sometimes receives symmetrical exchanges roughly equal experiences fixed donor converts hierarchy; Trivers 1971 survival chances exactly reversed each traded one half for one tenth cheater keeps donated role; commons design 2010 contingent self commitments mutual monitoring reinforce monitor monitored exchangeable equals permanent senior monitor breaks principle; Holmstrom 1979 moral hazard asymmetry information actions unobservable payoff alone cannot distinguish action luck two roles same evidence agreement meaningless; Pich Santhanam antichecker SAT conditional case split A not NP verifiable)',
        'role slot defined relative counterpart exchange permutation rank invariant recursion rule reentry randomness unresolved gap overlap promotion reading reifies slot label rung swap retold ascent reversers role swap as promotion permanent senior member two roles same evidence agreement meaningless reciprocity cheater',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; antichecker conditional nonconstructive filters',
        'a role-swap-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'every stratum has its own GM and Ground hidden from its actors, only output crosses down, hidden-ness keeps the seat outside, comparison returns a magnitude not an equivalence verdict; conditional A only under NC1/feasible anticheckers'
new = 'every stratum has its own GM and Ground hidden from its actors, only output crosses down, hidden-ness keeps the seat outside, comparison returns a magnitude not an equivalence verdict; + formal-systems-pair/duality-adjunction/biology-two-kind/role-swap-systems: two kinds in lockstep, no rank, crossing is a change of role not a step upward, neither generates the other, same-evidence pairs carry no information; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 157: lockstep pairs, no rank, crossing as change of role (30 Nov 2026)
Fig 13 :3-5/:33/:35-39 mined: no member of the pair is senior, crossing is a change of role not a step
upward, and neither kind generates anything alone. Four differing rooms all close negative.
 - Formal systems: soundness/completeness are converse directions of one bridge; I/E rules are justified,
   not deduced; reversers rank (model theory core), reduction (rules over axioms), shared-fact collapse.
 - Duality/adjunction: adjoints are conceptual inverses with opposite unit/counit; Galois correspondence is
   a fixed-point restriction, not a promotion; reversers hierarchy, one-side-foundational, same-evidence pair.
 - Biology: genotype/phenotype is a many-many lockstep pair; the central dogma is a division of labour;
   reversers one-way rank, its mirror inversion, and collapse to one shared fact.
 - Role swap: a role is a slot relative to its counterpart, so exchange is a rank-invariant permutation;
   reversers promotion reading, permanent senior member, and same-evidence agreement.
Derived: lockstep pairs are rank-free; crossing changes role, not rung, and shared evidence makes agreement
information-free. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 157 CLOSED with four WATSON-derived lockstep rooms (formal systems / duality-adjunction / biology two-kind / role-swap systems):
  - FORMAL SYSTEMS: soundness (derivable only if valid) and completeness (valid only if derivable) are explicitly
    converse directions of one bridge, with no senior side. Gentzen introduction/elimination rules come in pairs;
    the E-rules are justified by, not deducible from, the I-rules. Curry-Howard is a role crossing (proof/term,
    formula/type), not a rise. Reversers model theory as "core" with proof theory derivative; rules more fundamental
    than axioms; the shared-fact collapse where "entails" and "proves express exactly the same relation," so the
    pair's agreement carries no information (Fig 13 :37).
  - DUALITY/ADJUNCTION: an adjunction is a pair "dual to each other" with unit and counit pointing in opposite
    directions; SEP calls adjoints "conceptual inverses," and equivalence is only the special case where they invert.
    A Galois connection is paired order-reversing maps with mutual inequalities; "correspondence" is the restriction
    to fixed points, not a promotion. Stone and Isbell duality swap algebra/geometry and space/quantity as co-equal
    roles. Reversers hierarchy/reduction framing, one-side-foundational framing, same-evidence pairs with an empty
    crossing (nLab: Loc := Frm^op "not very deep at all").
  - BIOLOGY: the genotype/phenotype map is many-many, the norm of reaction is conditioned by inherited environment,
    and crossing reaction norms remove any consistent ordering — neither kind generates or individuates the other.
    The central dogma is a division of labour (transmitter/expressor, germline/soma) arising by symmetry breaking,
    not seniority; Crick's claim was negative and silent on machinery. Reversers the blueprint/determinism reduction,
    the mirror-image inversion ("attractor more fundamental"), one-way rank smuggling, and collapse to one shared fact.
  - ROLE SWAP: a role is a slot defined only relative to its counterpart, so exchange is a permutation with rank
    invariant; recursion is the rule's re-entry at the next crossing (Sacks turn-taking), randomness the unresolved
    gap/overlap. REST intermediaries and P2P peers occupy both client and server roles without seniority; reciprocity
    reverses donor/recipient. Reversers the promotion reading (slot reified as rung), a permanent senior member, and
    two roles certifying each other from one signal (Holmstrom payoff-alone case).
Derived: lockstep pairs are rank-free; a crossing changes role, not rung, and a pair drawn from one evidence has an
information-free crossing. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
