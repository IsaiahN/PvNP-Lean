from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a failure-detector result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Functional completeness of logical connectives originals (SEP propositional logic 2023 pair OR NOT truth functionally complete A or B abbreviates not not A and not B conjunction NOT complete Sheffer Peirce single operator span entire space bivalent truth functions section 2.1.6 SAT NP complete SAT in NP unknown whether SAT in P Cook corollary if SAT in P then NP P; Wikipedia functional completeness NAND and NOR singleton complete AND OR incomplete inability express NOT Post five maximal clones Tarski biconditional claim needs second order quantification over propositions; Sheffer stroke notation Sheffer vertical bar NOR rejection Russell Whitehead Nicod NAND parallel vertical bar disjunction completeness needs not A equals A stroke A; IEP inconsistency bibliography not both non truth functional cannot modeled Sheffer stroke defines not p p bar p functional completeness distinct proof theoretic completeness; Post lattice complete iff not subset monotone affine self dual truth preserving false preserving Lewis B SAT dichotomy NP complete iff not arrow generable else polynomial; Rosenberg 2024 criterion five functions escaping clones complete; arXiv 1007.2924 connective restricted SAT classifications logspace filters no A no crossing)',
        'connective basis can express refusal iff NOT lies clone generated monotone AND OR accumulation closure formal image a basis complete for positive fragment still cannot mark wrong expressing NOT weaker than full completeness hidden by abbreviation not A A stroke A disputed operator open item parallel bar and identity corroborated Sheffer NOR versus Russell NAND stays open',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Cook corollary conditional non receipt',
        'a functional-completeness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Measurement scales originals (SEP measurement science 2020 Celsius Fahrenheit interval arbitrary zero equality intervals not ratios scale fixed permissible transformation group RTM homomorphisms; arXiv 2101.02668 IR evaluation interval scale order differences but not ratios addition subtraction acceptable multiplication division not operation ladder nominal equality mode ordinal greater less median interval differences mean ratio ratios CV meaningfulness invariance; Wikipedia level measurement ordinal greater less without how much greater IQ lacks true zero; arXiv 2507.05587 measurement practice determines AI claims Stevens types permissible transforms arbitrary anointing capability class; arXiv 2304.00615 ratio needs additional concatenation operator not present retrieval measure ordinal pseudometric interval metric; NIST nominal ordinal nonparametric counting ranks only no mean variance how far; PSYCTC 20 C not twice hot as 10 C arbitrary zero interval permits differences ratio unsayable ratio Kelvin length kg grounded; arXiv 2010.04788 scale choice changes opinion clusters mean plus minus 100 percent and transforms one model into another)',
        'scale type licenses operations nominal equality ordinal order goal statable no subtraction interval subtraction how far ratio division grounded zero unit without subtraction progress gap distance target mean improvement not invariant monotone relabeling brut 12 minus 6 flips under phi squared country codes 4 3 equals Spain 13 minus negative 10 equals Italy without order no goal collapsed pseudometric reversers ordinal as ratio MAP GMAP averaging scale authored no comparison zero authored rather grounded',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; scale complexity analogies filters',
        'a measurement-scale result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Programming language error expression originals (Java JLS 2011 chapter 11 throw statements alternative old fashioned error by funny values integer minus 1 negative not expected too often ignored not checked programs not robust checked exceptions contract catch clause convert normal return; exception handling Goodenough 1975 Liskov Snyder 1979 Cristian 1980 semipredicate distinguishes normal erroneous C errno IEEE 754 presubstitution special ZERO DIVIDE circumvent need exceptions; QuickCheck 2000 properties Haskell functions random input custom generators counterexample falsifiable negative testing; design by contract Meyer 1992 Hoare triple invariant precondition postcondition replies error message false postcondition negation subtraction only vocabulary cannot formulate; Hoare 1969 Q choose false express nontermination predicate language negation false needed; ALP 2017 negation as failure derive not A if A not provable unsound Horn theories do not entail negative literals sound only complete knowledge; F# types illegal states unrepresentable fourth case not allowed refusal outsourced type checker; Cook 1971 P versus NP unsolved NP positive existential certificate no complementary NP verifiable antichecker set)',
        'to say this is wrong need genuine refutation operator Hoare Q false violated contract thrown exception failed property counterexample subtraction absence only says X missing compatible repairs accumulate errors encoded data sentinel errno null NAF absence read assent reversers absence as refusal exception caught normal return type encodes wanted conclusion testing only positive examples',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP positive existential certificate verification',
        'a language-error result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Safety and assurance cases originals (SRI CSL 2024 01 arXiv 2405.15800 exact defeaters special case purpose introduce negation into assurance case X versus not X eliminative unsafe to not unsafe double negation; confidence 2409.10665 exact defeater points node claim or defeater lacking subcase own claim negation of one pointed only negation permits refusal not affirmative evidence; practitioners 2411.03657 peer review dialectic defeaters checklists not accumulation; developing safety cases 2502.00911 counter argument counter evidence challenges first class independent review finds overlooked ways system may not safe; DeepMind external review 2604.21964 searched direct rebutting counterexamples different assumptions confirmation bias conflicted incentives author accumulation insufficient; defeater cards 2606.11462 Rushby challenge without defined scope not falsifiable provenance scope assumptions resolution so negation survives audit not reclassified gap; Rushby assurance cases CAE NLD leaves evidence evaluated epistemology interior reasoning logic indefeasibility no outstanding defeater; GSN canonical goals strategies solutions assumptions justifications structure alone no negation)',
        'affirmative only case cannot refuse unsupported not false exact defeater negation flips assessment claim whose negation cannot written pre claim by seven tests reviewer shared assumptions self confirms defeat logged gap leaves top unclosed refutation unconsumed; reversers supporting evidence only non negatable pre claim shared assumptions defeat as gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Horn ASP propagation analogies filters',
        'an assurance-case result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'ground does not decay, channel does, lost touch is not a verdict; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'ground does not decay, channel does, lost touch is not a verdict; + functional-completeness/measurement-scales/language-error/assurance-case: vocabulary without negation can only accumulate, absence is not refusal, scale type licenses operations, operators table open item on parallel-bar and identity stays open; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 135: what an operator vocabulary can say (WATSON derived) (2026-11-29)
Operators Table mined (last canonical material): a refutation is a negation, so a vocabulary without
it can only accumulate; subtraction gives "how far," comparison gives a goal. Four differing rooms all
close negative.
 - Functional completeness: monotone AND/OR is the accumulation closure; refusal needs an operator
   escaping it; the figure's open item on ∥ and ≡ is corroborated (Sheffer NOR vs Russell NAND).
 - Measurement scales: Stevens' ladder licenses operations — without subtraction no progress, without
   order no goal; ordinal-as-ratio and authored-zero are reversers.
 - Language error expression: absence-as-refusal (sentinel, errno, null, negation-as-failure) is the
   primary reverser; saying "wrong" needs an explicit falsification operator.
 - Assurance cases: "unsupported is not false"; only an exact defeater whose claim is the negation
   introduces refusal; a defeat logged as a gap leaves the refutation unconsumed.
Derived: the operator vocabulary limits what can be concluded; absence is not refusal. Reversers named;
none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 135 CLOSED with four WATSON-derived operator-vocabulary rooms (functional completeness / measurement scales / language error / assurance cases):
  - FUNCTIONAL COMPLETENESS: {AND,OR} is the monotone accumulation closure — it cannot mark an arrangement
    wrong. Refusal requires escaping the monotone and 0/1-preserving clones (Post); expressing NOT is weaker
    than full completeness and can be hidden by abbreviation (not A := A NAND A) — Bernays' 1926 objection.
    The figure's open item is corroborated: Sheffer's vertical bar was NOR/'rejection', Russell-Whitehead's
    and Nicod's NAND, and the glyph also means disjunction. It stays open, not a closing note.
  - MEASUREMENT SCALES: nominal equality; ordinal order (a goal is statable) but no subtraction; interval
    subtraction ("how far") with conventional zero; ratio division with grounded zero and unit. Without
    subtraction, progress/gap/distance-to-target are not invariant under monotone relabeling (brut 12 minus
    extra brut 6 flips under phi'=phi^2). Reversers ordinal-as-ratio (MAP/GMAP of AP), scale authored so no
    comparison can be stated, zero authored rather than grounded (Celsius 0 as absence of heat).
  - LANGUAGE ERROR: absence-as-refusal is primary — sentinel -1, errno, null/None, negation-as-failure emit a
    hole where a refutation is required, so absence is read as assent. "This is wrong" needs a genuine
    falsification operator (Hoare Q=false, violated contract, thrown exception, property counterexample).
    Companion reversers exception-to-normal-return, type encoding the wanted conclusion, positive-only testing.
  - ASSURANCE CASES: "unsupported is not false." Only an exact defeater whose claim is the negation of the
    targeted one introduces refusal; indefeasibility requires no outstanding defeater. A claim whose negation
    cannot be written is a pre-claim (the figure's seven tests), a reviewer sharing assumptions self-confirms,
    and a defeat logged as a gap leaves the refutation unconsumed.
Derived: the operator vocabulary limits what can be concluded; absence is not refusal. This is the figure's
account of why an accumulating lineage cannot issue a verdict. No source constructs an explicit NP-verifiable
antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named;
none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
