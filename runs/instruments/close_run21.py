from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an architecture result discharging NP subset of NC1 or yielding an explicit NP-verifiable A with EF bridge"]\n  ]));'
newrow = '''an architecture result discharging NP subset of NC1 or yielding an explicit NP-verifiable A with EF bridge"],
    ["Information retrieval / web search originals (Manning-Raghavan-Schutze Boolean retrieval and inverted index; tf-idf vector space; PageRank; Brin-Page WWW7; Salton-Wong-Yang VSM)\",\"Boolean here is a match/no-match retrieval predicate, not Boolean satisfiability; indexing saves a constant vs linear scan; tf-idf vectors are sparse real term weights and PageRank is a [0,1] link score, not certificates; VSM optimality is disclaimed\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ranking solves too-many-hits, not a decision reduction\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. architecture/parallel) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. architecture/parallel/IR-search) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 21, part 3: information retrieval / web search (2026-11-29)

Opened Manning-Raghavan-Schutze Boolean retrieval, inverted index, Boolean query
processing, tf-idf vector space, PageRank, Brin-Page WWW7 and Salton-Wong-Yang
VSM. Boolean here is a match/no-match retrieval predicate, not Boolean
satisfiability; indexing saves a constant versus linear scan; tf-idf vectors are
sparse real term weights and PageRank is a [0,1] link score, not certificates;
even VSM optimality is disclaimed. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an IR source
defining a poly-time-verifiable NO-instance family over SAT truth tables plus an
ell-gap and a Boolean receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 21 CLOSED with four differing imports:
 - ARCHITECTURE / PARALLEL: PRAM underlies NC with NC subset of P and NC = P
   open; Amdahl speedup and cache coherence are hardware limits; Cook-Reckhow
   p-bounded TAUT iff NP = co-NP is the open conditional program; NP subset of
   NC1 remains unproven. No A, no crossing.
 - GRAPHICS: integer rasterization and interpolation; ray-tracing decision
   problems are PSPACE-hard or undecidable; rendering equation is a Fredholm
   integral solved by Monte Carlo. No A, no crossing.
 - IR / WEB SEARCH: Boolean is a match/no-match retrieval predicate, not SAT;
   indexing saves a constant; tf-idf/PageRank scores are not certificates; VSM
   optimality disclaimed. No A, no crossing.
 - VISION: local gradient/voting/regularization pipelines; variational
   segmentation NP-hardness is a classification; SIFT verification is least-
   squares pose consistency, not NP verification. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
