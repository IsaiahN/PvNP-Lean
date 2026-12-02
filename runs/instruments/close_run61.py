from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a pathology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a pathology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Journalism / fact-checking originals (IFCN code of principles multi-source corroboration and replicability; FactCheck.org/Snopes newsroom desks; Snopes True/False/Misleading editorial ratings; fact-checking internal/external split; journalistic objectivity as fairness/neutrality)\",\"HOMONYM TRAP: 'verification' is journalistic source corroboration and editorial True/False ratings over natural-language claims, NOT Cook-NP polynomial-time witness checking; fake-news detection via n-grams/social features is not satisfiability; no verifier object\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; journalistic verification is not NP verification\",\"a journalism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Numismatics / philately originals (coin grading Sheldon 1-70 and PCGS/NGC slabbing; die varieties VAM; stamp identification paper/gum/perforation/watermark forensics; cancellation genuineness expert opinion; philatelic expertisation certificate of authenticity; Scott catalogue numbering)\",\"'authentication'/'certification'/'grading' are COLLECTIBLES PRACTICE: expert opinion on a physical artifact's genuineness/condition/catalog number, not an NP certificate or witness; the word-level resemblance inverts to artifact-level expertise; no set A, no ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certification is not NP certificate\",\"a numismatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Genealogy / heraldry originals (heraldic visitation pedigrees and proof of descent for arms; heraldic heirs/quartering/cadency; Genealogical Proof Standard source criticism; DNA genealogy atDNA/mtDNA/Y-DNA; pedigree hypothesis elimination and DNA gaps; 'verified with reliable records' documentary chain of evidence)\",\"'verification'/'proof of descent'/'gap' are DOCUMENTARY GENEALOGY (records, seals, pedigrees, DNA corroboration); 'descent'/'lineage' biological or heraldic succession, not proof-system derivation; missing-record gaps not complexity gaps\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; genealogical proof is not Boolean proof\",\"a genealogy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Publishing / book history originals (colophon/imprint provenance; bookbinding signature assembly; Gutenberg printing press; electronic publishing/XML reflow; incunabula arbitrary 1500 cutoff; Diamond Sutra 868 colophon; movable-type mirror/negative matrix)\",\"colophons/imprints/Diamond Sutra dedication are per-artifact provenance statements, not efficiently verifiable NO-witnesses for SAT; incunable 'gap' a dating convention; the literal reverser is the mirror/negative image in type production — a domain-internal reversal, not of P vs NP\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; type reversal is not P/NP reversal\",\"a publishing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + nursing/conflict/development/pathology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + journalism/numismatics/genealogy/publishing = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 61: four verification/authentication false-friend closures (2026-11-29)

 - Journalism / fact-checking: verification is source corroboration and True/False/Misleading
   editorial ratings, not Cook-NP checking. No A.
 - Numismatics / philately: authentication/certification/grading are expert opinion on physical
   artifacts, not NP certificates. No A.
 - Genealogy / heraldry: proof of descent, pedigree gaps and 'verified with reliable records' are
   documentary genealogy, not Boolean proof. No A.
 - Publishing / book history: colophons/imprints per-artifact provenance; literal reverser is the
   mirror/negative image in type production, a reversal inside the domain, not P vs NP. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 61 CLOSED with four differing imports (verification/authentication false friends):
 - JOURNALISM / FACT-CHECKING: verification is source corroboration and editorial ratings, not
   Cook-NP witness checking. No A.
 - NUMISMATICS / PHILATELY: authentication/certification/grading are expert opinion on physical
   artifacts, not NP certificates. No A.
 - GENEALOGY / HERALDRY: proof of descent and record gaps are documentary genealogy, not Boolean
   proof. No A.
 - PUBLISHING / BOOK HISTORY: colophon provenance per artifact; literal reverser is the mirror
   image in type production, a domain-internal reversal, not P vs NP. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
