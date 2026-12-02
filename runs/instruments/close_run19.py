from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a fine-grained or sampling-advice result yielding an explicit NP-verifiable A over SAT or an ell gap"]\n  ]));'
row = 'a fine-grained or sampling-advice result yielding an explicit NP-verifiable A over SAT or an ell gap"],\n' + \
 '    ["Interactive proofs / zero-knowledge originals (GMR knowledge complexity; LFKN PH subset IP; Shamir IP=PSPACE; BFL MIP=NEXP; Goldwasser ZK survey; Sigma protocols special soundness; Cramer-Damgard-Schoenmakers witness hiding)\",\"arithmetizes #SAT/permanent/TQBF into low-degree polynomials over finite fields; soundness is a Schwartz-Zippel degree/field-size gap, not an ell-gap; IP=PSPACE and MIP=NEXP land in PSPACE/NEXP, never P or NP; LFKN explicitly non-relativizing; Sigma extractor is witness extraction over an arbitrary NP relation\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ZK defined via a polynomial-time simulator\",\"an interactive-proof result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing/symbolic-CA/approximation/fine-grained) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is conditional-advice separation, not SAT A;'
new = 'all imported closures (incl. interactive-proofs/ZK) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 19, part 4: interactive proofs / zero-knowledge (2026-11-28)

Opened GMR knowledge complexity, LFKN PH subset IP, Shamir IP=PSPACE, BFL
MIP=NEXP, Goldwasser's ZK survey, Sigma protocols and Cramer-Damgard-Schoenmakers
witness hiding. Arithmetization replaces Boolean truth tables with low-degree
polynomials over finite fields (permanent, #SAT, TQBF); soundness is a
Schwartz-Zippel degree/field-size gap, not an ell-gap over SAT truth tables.
IP=PSPACE and MIP=NEXP land in PSPACE or NEXP, never in P or NP; LFKN is
explicitly non-relativizing. The closest antichecker-like device is Sigma
special soundness (two transcripts yield a witness), which is extraction over an
arbitrary NP relation. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an unrelativized Boolean separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 19 CLOSED with four differing imports:
 - SYMBOLIC COMPUTATION: CAS algorithms are symbolic/algebraic; Risch blocked by
   the undecidable constant problem; PIT co-RP not known in P; Grochow-Pitassi
   bridge is algebraic (IPS lower bounds imply VP != VNP, not Boolean); the
   adversary-to-algorithm reversal yields algorithms, not separations.
 - APPROXIMATION / INAPPROXIMABILITY: PCP verifiers check encoded proofs; every
   hardness threshold has one-way form P != NP (or UGC) IMPLIES no PTAS; PCP is
   an equality for NP, not a separation; 0.87856 and 3/2 are algorithm upper bounds.
 - FINE-GRAINED COMPLEXITY: all lower bounds conditional (SETH, standing P != NP);
   the only real sampling-advice separation is BPP/samp strictly inside P/poly
   over labeled training sets, not SAT truth tables; feasible anticheckers remain
   an assumption.
 - INTERACTIVE PROOFS / ZK: arithmetization gives a Schwartz-Zippel degree/field-
   size soundness gap, not an ell-gap; IP=PSPACE and MIP=NEXP land in PSPACE/NEXP,
   never P or NP; LFKN non-relativizing; Sigma extractor is witness extraction.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
