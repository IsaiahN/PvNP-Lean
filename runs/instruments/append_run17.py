from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
block = """
RUN 17 CLOSED with four imports:
 - OBFUSCATION: iO candidates rest on LWE/bilinear maps/circular security/
   falsifiable assumptions; ObliVM is secure computation; the only SAT-A sources
   are proof-complexity and conditional/nonuniform. No A, no crossing.
 - QUANTUM ERROR CORRECTION: threshold theorem, surface codes and decoders
   establish reliable BQP simulation below threshold; Aaronson explicitly does
   not believe physical proposals solve NP-complete problems efficiently. No A.
 - PROGRAM SYNTHESIS: Sigma^0_3/EXPTIME/NEXPTIME classifications and CEGIS
   heuristics; MCSP not known NP-hard; the NP-verifiable A lives in proof
   complexity and implies lower bounds only conditionally. No crossing.
 - DATABASE THEORY: NP/AC0/P/EXPTIME classifications; CSP dichotomy presupposes
   P != NP for intermediate cases; ell_1-to-ell_infinity join gap is an input-
   statistic runtime parameter, not the sampling ell-gap. No A, no crossing.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered; L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
p.write_text(s + block, encoding='utf-8')
print('appended')
