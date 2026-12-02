from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an assurance-case result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Logical pluralism originals (SEP logical pluralism 2023 Quine neither party knows what talking about cease talk negation core properties questioned Hjortland A variance B variance rival logics no disagreement verbal Varzi Tarski vary set expressions treat logical constants question set contains not behavior; SEP disjunction 2024 Gricean argument excludes English or ambiguous inclusive exclusive pragmatics scalar implicature closed iterated Hungarian vagy vagy French soit soit open supervaluational disjunction supertrue no disjunct supertrue D operator; SEP vagueness 2022 supervaluationism converge classical only uniformly interpreted mixed permissible for genuine ambiguity Fine Lewis hyperambiguity reject contraposition conditional proof reductio; ECCC TR23-199 conditional; default meanings Lobina 2022 inclusive TTTF exclusive FTTF same vocabulary inclusive default defeasible cancellability negation data earned not fiat; SEP logical constants logical status not settled functions independently how specified McCarthy wombat McGee mixed; Caret Kouri Kissel 2020 meaning variance worry classical trumps monism Golan neutral metalanguage changes meanings Stei pluralities meanings different vocabulary or different meanings shared meta contextualism open)',
        'genuine open item four conditions both senses live non fiat dispute set membership specification not behavior uniform one sense per argument plurality indexed per inference reversers fiat canonicalization silent switching equivocation B variance unindexed pluralism verbal dispute collapses classical trumps',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ECCC conditional filter',
        'a logical-pluralism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Contested scientific definitions originals (SEP operationalism 2019 Bridgman more than one set operations more than one concept separate name convergence practical justification retaining same name firm definitions constrain uses only definition is measurement tautologically valid retreat going too far Gillies; IAU 2006 resolution votes planet orbit sun hydrostatic equilibrium cleared neighbourhood 5A passed 6A 237 157 17 6B failed 183 186 new class nameless boundary process; Nature Pluto dwarf stars stars dwarves people still planet confusion scope; Nature IAU fight dynamicists leading objects structuralists roundness astrophysicists physical definition bound fail; NASA Joyce 2013 cannot rigorously define life popular term working definition nothing official nobody voted capable threshold 40 minutes 40 million years life chemistry history withheld; Portin Wilkins 2017 gene no simple definition operational formal experimental computational gene P gene D instrumental nominal postgenomic; SEP Wittgenstein no final essential definition game travel uses overlapping crisscrossing similarities; SEP natural kinds cluster homeostatic vague revisable boundaries essentialism via question begging Salmon)',
        'community keeps two senses recording term disagreement checking convergence overlap working definition non binding revisable cluster family resemblance boundaries vague committee fix loses overlap validity second sense set membership revisability boundary cases delegated process cannot decide meaning reversers voted definition silent operational switch working definition cited theorem',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; definition disputes filters',
        'a contested-definition result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Standards terminology originals (NIST CSRC glossary 2026 each term definition understood context source many terms multiple varying definitions cite source publication not website documents published withdrawn terminology changes capability term four senses controls NISTIR 8228 feature function IR 8355 person potential; W3C SKOS reference concept unit thought subjective suggestive not restrictive four mapping links one prefLabel per language not formal knowledge representation structures cannot reliably interpreted facts world; SKOS primer merging concepts other information causes acquire new meanings closeMatch non transitive historyNote significant changes meaning changeNote maintenance; SKOS design paper closeMatch interchangeable given context not transitive avoid uncontrolled propagation exactMatch transitive postpone subproperty decision leaving open future revision; ISO 704 terminology work one concept many terms one concept intensional non circular definitions 1987 2000 2024 version change; ISO 25964 thesauri USE UF exact close broad narrow related match homograph false friend; Legg Hutter 2007 collection definitions intelligence no standard 70 definitions side by side Intelligence A B C no objective correct definition)',
        'official vocabulary carries senses visible by source attribution graded non transitive equivalence history note change note competing definitions published reversers authority fixes sense thesaurus merges senses low term agreement 0.20 version change redefines undisclosed open item cost hidden branch point every downstream inference agreement metrics cannot locate error',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; standards filters only',
        'a standards-terminology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Contractual ambiguity originals (SEP legal interpretation 2021 uncertainty how provision contributes content not indeterminacy construction original meaning runs out silently author sense; SEP contract law 2021 PER forbids extrinsic evidence introduce ambiguity into clear writing reasonable person addressee authorized sense; SEP ambiguity 2021 Frege multiplicities sense perfect language genuine multiple sense versus generality vagueness context sensitivity contents question; Yale Law Journal 2013 interpretation construction distinction easier avoid outcome characterizing text unclear interpreting congenially than openly overriding intentional double meaning kick can down road courts narrow examiner broad competitors real irreducible; Cornell latent ambiguity matter of law court threshold finding keeps visible or authors plain sense parol evidence confirm only; contra proferentem 2025 ambiguous term construed against drafter tie break closes without removing senses; ECCC TR19-127 IOP witness length no A; arXiv 2312.08163 feasible anticheckers conditional)',
        'two sensed clause visible while disagreement what set contains both senses reasonable neither authorized closed when recast behavior construction selects sense uncertainty not indeterminacy intentional double meaning real irreducible reversers fiat resolution while practice keeps senses sense switch contract dispute extrinsic evidence confirm only',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; IOP and antichecker conditionals filters',
        'a contractual-ambiguity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'vocabulary without negation can only accumulate, absence is not refusal, scale type licenses operations, operators table open item on parallel-bar and identity stays open; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'vocabulary without negation can only accumulate, absence is not refusal, scale type licenses operations, operators table open item on parallel-bar and identity stays open; + logical-pluralism/contested-definitions/standards-terminology/contractual-ambiguity: a two-sensed term is a visible open item about set membership, not behavior; fiat closure or sense-switching hides it; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 136: the open item — disagreement about what an operator means (WATSON derived) (2026-11-29)
Operators :79-82 governs: two bonds carry a second sense the corpus and code disagree on; an unresolved
disagreement is a visible open item, about what the set contains not how members behave. Four differing
rooms all close negative.
 - Logical pluralism: genuine open item needs both senses live, set-membership dispute, uniform sense per
   argument and indexed inference; reversers fiat canonicalization, silent switching, unindexed pluralism.
 - Contested definitions: IAU voted "planet" while practice kept two senses; NASA working definition refuses
   theorem status; gene carries operational/molecular senses; committee fix loses validity and revisability.
 - Standards terminology: NIST carries several senses with source attribution; SKOS keeps equivalence graded
   and non-transitive; authority-fixed sense or thesaurus merge hides the open item.
 - Contractual ambiguity: intentional double meaning is real and irreducible; plain-meaning rules and contra
   proferentem close the item without removing the senses.
Derived: openness is a property of the record, not the consensus. Reversers named; none fired as receipts.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 136 CLOSED with four WATSON-derived open-item rooms (logical pluralism / contested definitions / standards terminology / contractual ambiguity):
  - LOGICAL PLURALISM: a two-sensed connective is a genuine open item iff both senses live non-fiat, the
    dispute is about set membership/specification not behavior ("logical status is not settled by the
    functions it introduces, independently of how these functions are specified"), each argument holds one
    uniformly interpreted sense, and the plurality is indexed per inference. Reversers fiat canonicalization,
    silent switching (B-variance/equivocation), unindexed pluralism (verbal dispute or classical-trumps).
  - CONTESTED DEFINITIONS: IAU 2006 voted "planet" into existence (6B failed 183-186, new class nameless)
    while dynamicist and structuralist senses persisted. NASA's Joyce: "just a working definition... nobody
    voted on it," with "capable" left open. Bridgman: more than one set of operations = more than one concept.
    "Gene" carries operational/molecular/complex senses; cluster kinds keep vague, revisable boundaries.
    A committee fix loses the overlap test and the validity question.
  - STANDARDS TERMINOLOGY: NIST CSRC knowingly carries multiple senses with source attribution; SKOS makes
    closeMatch non-transitive, uses historyNote/changeNote, and postponed subproperty decisions; Legg & Hutter
    publish ~70 definitions of intelligence side by side. Reversers authority-fixed sense, thesaurus merge
    (USE/UF, exactMatch, term agreement <0.20), undisclosed version redefinition.
  - CONTRACTUAL AMBIGUITY: intentional double meaning is "real and irreducible"; uncertainty about a
    provision's contribution is not indeterminacy. Plain-meaning rules bar evidence that would introduce an
    ambiguity; contra proferentem construes against the drafter — a tie-break closing the item without
    removing either sense. Sense switching and confirm-only extrinsic evidence are reversers.
Derived: openness is a property of the record, not of consensus; a set-membership question must stay visible.
No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap,
or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
