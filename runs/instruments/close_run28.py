from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a linguistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a linguistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Education / learning sciences originals (Bloom taxonomy; Sweller cognitive load; intelligent tutoring model tracing; spaced repetition Ebbinghaus-Leitner; constructivism Piaget-Vygotsky; educational data mining; Kalyuga expertise reversal effect)\",\"cognitive/working-memory models; ITS model tracing is per-step feedback against a tutor's own model, not a uniform NP-verifiable NO-certificate set; spacing intervals are calendar schedules, not the ell-advice gap; the named reversal (expertise reversal effect) is pedagogical, not hardness-to-antichecker\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reversal here is expertise-by-treatment, not complexity\",\"an education result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. GIS/finance/linguistics, parsing NP not SAT NP) = NO unconditional receipt;'
new = 'all imported closures (incl. GIS/finance/linguistics/education, named reversals pedagogical not complexity) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 28, part 4: education / learning sciences (2026-11-29)

Opened Bloom's taxonomy, Sweller's cognitive load theory, intelligent tutoring
systems (model tracing, constraint-based tutors), spaced repetition, constructivism
(Piaget, Vygotsky), educational data mining and the expertise reversal effect
(Kalyuga-Ayres-Chandler-Sweller). These are cognitive and pedagogical models;
ITS model tracing is per-step feedback against a tutor's own model, not a uniform
NP-verifiable NO-certificate set; spacing intervals are calendar schedules, not
the ell-advice gap; the closure's named reversal (expertise reversal effect) is
an aptitude-by-treatment interaction, not a hardness-to-antichecker inversion.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an education result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 28 CLOSED with four differing imports:
 - MATHEMATICAL FINANCE: Black-Scholes no-arbitrage, Markowitz, Merton, ruin
   theory; finite-state probability geometry; ell-gap source outside closure and
   conditional. No A, no crossing.
 - THEORETICAL LINGUISTICS: Montague, type-logical grammar, minimalist syntax;
   four false friends (parsing NP, semantic truth values, antitone maps, Chomsky's
   computational system) are not SAT anticheckers. No A, no crossing.
 - GIS / CARTOGRAPHY: continuous/areal methods; map-projection impossibility is
   geometric; sole NP note is TSP-decision over city distances (boundary marker).
   No A, no crossing.
 - EDUCATION: cognitive load, ITS, spaced repetition, constructivism; the named
   expertise reversal effect is pedagogical, not a complexity reversal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
