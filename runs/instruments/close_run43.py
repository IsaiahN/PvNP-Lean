from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a botany result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a botany result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Pharmacology / drug discovery closure (agent returned mixed frontier sources: Pich-Santhanam TR23-199; TR26-052 Pessiland gap; AASC P=NP Lean archive UNVETTED; plus pharmacokinetics ADME, pharmacodynamics receptor Kd, dose-response Hill equation, high-throughput screening Z-factor)\",\"PK/PD/dose-response/HTS are concentration-time/binding/statistical models; hit selection is statistical, not NP verification; the AASC self-published Lean archive asserts CnfSATInPolyTime but is an UNVETTED author audit with no independent receipt — no verified crossing credited; ell-gap TR26-052 Pessiland-scoped and open\",\"no explicit NP-verifiable A; ell-gap Pessiland-scoped; no receipted Boolean crossing; P=NP archive claim unverified\",\"a pharmacology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + botany(frontier sources) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + pharmacology(AASC P=NP archive UNVETTED) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 43, part 3: pharmacology / drug discovery (2026-11-29)

The research agent returned mixed frontier sources alongside pharmacokinetics,
pharmacodynamics, dose-response and high-throughput screening. PK/PD/dose-response/
HTS are concentration-time, receptor-binding (Kd) and statistical models; hit
selection is statistical, not NP verification. A self-published AASC P=NP Lean archive
asserts CnfSATInPolyTime but is an UNVETTED author audit with no independent receipt,
so no verified crossing is credited; the ell-gap (TR26-052) is Pessiland-scoped and
open. No explicit NP-verifiable A, no receipted Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; the P=NP archive
claim lacks an independent receipt. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 43 CLOSED with four differing imports:
 - ANTHROPOLOGY: Geertz webs/Levi-Strauss structures interpretive, not verifier
   circuits; Boas four-field, ethnography qualitative. No A, no crossing.
 - NON-CLASSICAL LOGICS: many-valued/paraconsistent/fuzzy/relevant/intuitionistic truth
   tables are matrices over non-Boolean values; validity coNP/Sigma_2 domain-internal.
   No A, no crossing.
 - BOTANY: agent returned FRONTIER sources, recorded honestly; A nonconstructive,
   ell-gap conditional from provably constructive anticheckers. No receipt.
 - PHARMACOLOGY: agent returned MIXED frontier sources; PK/PD/HTS statistical/binding;
   AASC P=NP Lean archive UNVETTED (no independent receipt), recorded as non-receipt.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
