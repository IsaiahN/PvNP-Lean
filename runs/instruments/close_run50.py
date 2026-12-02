from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a bioethics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a bioethics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Forensic science / identification originals (Galton/Henry fingerprint classification and individualization; firearm/toolmark comparison microscope; STR/CODIS DNA profiling; questioned-document ACE-V principle of identification; NAS 2009 forensic reform; plus frontier Pich-Santhanam/Ben Daniel/Hung-Lin returned)\",\"forensic 'verification/individualization/matching' is expert feature-comparison and probabilistic match estimation (STR CODIS), explicitly domain-internal; the frontier antichecker A^{SAT_n,s}_n is nonuniform Lipton-Young and 'feasible anticheckers' an assumption, advice gaps are n^2/4 vs n or O(sqrt(log m/m)), not ell^{1-o(1)} vs O(ell)\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frontier sources conditional\",\"a forensic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + crystallography/sleep/bioethics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + forensic-identification = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 50, part 1: forensic science / identification (2026-11-29)

Opened Galton/Henry fingerprint classification and individualization, firearm/toolmark
comparison-microscope identification, STR/CODIS DNA profiling, questioned-document ACE-V,
the NAS 2009 forensic reform report, plus frontier sources (Pich-Santhanam, Ben Daniel,
Hung-Lin) returned by the agent. Forensic "verification/individualization/matching" is
expert feature-comparison and probabilistic match estimation, explicitly domain-internal;
the frontier antichecker A^{SAT_n,s}_n is nonuniform Lipton-Young with feasible
anticheckers an assumption, and advice gaps are n^2/4 vs n or O(sqrt(log m/m)), not
ell^{1-o(1)} vs O(ell). No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: forensic matching is not
NP verification; frontier crossings conditional. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 50 CLOSED with four differing imports:
 - FORENSIC IDENTIFICATION: fingerprint/ballistic/DNA 'individualization' domain-internal
   expert/probabilistic matching; frontier antichecker A nonuniform and conditional. No A.
 - CRYSTALLOGRAPHY: phase problem an ill-posed inverse problem with physical constraints;
   targeted NP-hard query returned nothing. No A.
 - SLEEP / CIRCADIAN: 24-hour oscillators, SCN, REM, Process C/S biological models;
   chronobiology 'formalization' means entrainment models. No A.
 - BIOETHICS: Hippocratic oath, four principles, consent, justice normative ethics; no
   formal verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
