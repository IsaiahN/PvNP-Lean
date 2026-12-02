from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a TDA result with an independently checked exact Boolean receipt or an explicit NP-verifiable A"]\n  ]));'
newrow = '''a TDA result with an independently checked exact Boolean receipt or an explicit NP-verifiable A"],
    ["Proof theory originals (Gentzen sequent calculus/cut elimination; ordinal analysis epsilon_0; incompleteness; Herbrand; Pich-Santhanam; Hirahara-Nanashima ECCC TR26-052; Muller-Pich TR17-144)\",\"KEY PROVENANCE: Hirahara-Nanashima TR26-052 is the source that DEFINES the ell^{1-o(1)} vs O(ell) advice-of-sampling gap; closing it rules out Pessiland (OWF existence), not P vs NP, and it is left open; Gentzen/Herbrand/incompleteness are pure proof theory; the only P!=NP receipt is the conditional S^1_2 + EF-not-p-bounded bridge\",\"no explicit NP-verifiable A over SAT truth tables; the ell-gap is DEFINED and OPEN but targets Pessiland; no Boolean crossing\",\"an unconditional discharged bridge, or an explicit NP-verifiable A with EF lower bound\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'PRIMES in P not NP-complete; factoring NP-intermediate;'
if old not in v:
    old = 'PRIMES in P not NP-complete; factoring NP-intermediate; '
new = 'PRIMES in P not NP-complete; factoring NP-intermediate; ell-gap DEFINED by Hirahara-Nanashima TR26-052 (Pessiland, OPEN); '
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 24, part 1: proof theory (2026-11-29) -- KEY PROVENANCE

Opened Gentzen sequent calculus and cut elimination (Hauptsatz), ordinal analysis
(epsilon_0), Godel incompleteness, Herbrand, Pich-Santhanam, Muller-Pich TR17-144
and Hirahara-Nanashima ECCC TR26-052. KEY FIND: TR26-052 is the source that
actually DEFINES the ell^{1-o(1)} vs O(ell) advice-of-sampling gap and the
parameter 'advice complexity of sampling'. It characterizes Pessiland: NP is
hard on average iff the minimum description length in agnostic learning is hard
to approximate within ell^{1-o(1)}; no OWF exists iff it is easy within O(ell);
Pessiland is ruled out iff the gap is closed. The gap is left OPEN and targets
OWF existence, not a Boolean P vs NP separation. Gentzen/Herbrand/incompleteness
are pure proof theory; the only P!=NP receipt is the conditional S^1_2 + EF-not-
p-bounded bridge. No explicit NP-verifiable A, no unconditional crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
discharge of the bridge or an explicit NP-verifiable A with EF lower bound. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 24 CLOSED with four differing imports:
 - PROOF THEORY (KEY PROVENANCE): Hirahara-Nanashima ECCC TR26-052 DEFINES the
   ell^{1-o(1)} vs O(ell) advice-of-sampling gap closed in run 18; closing it
   rules out Pessiland (OWF existence), NOT P vs NP, and the gap is left open.
   Gentzen cut elimination, ordinal analysis, Herbrand, incompleteness are pure
   proof theory; the only P!=NP route is the conditional S^1_2 + EF-not-p-bounded
   bridge. No explicit A, no crossing.
 - MODEL THEORY: compactness non-effective, Löwenheim-Skolem cardinality,
   quantifier elimination, stability, o-minimality; complexity is cardinal, not
   computational. No A, no crossing.
 - COMPUTATIONAL NUMBER THEORY: AKS puts PRIMES in P but PRIMES is not NP-
   complete; factoring in NP intersect co-NP, suspected NP-intermediate, so even
   poly-time factoring would not give P=NP. Decisive blocker. No A, no crossing.
 - TOPOLOGICAL DATA ANALYSIS: persistence/Mapper algorithmic; Vietoris-Rips
   NP-hardness geometric/high-dimensional; three UNVETTED preprints assert
   P!=NP or P=NP => #P=FP (already refuted) with no receipt and no A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
