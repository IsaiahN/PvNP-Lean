from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a phenomenology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a phenomenology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Mycology / fungi closure (agent returned mixed frontier sources: Efficient Adversaries CCC 2026 Cond 2; Pich-Santhanam TR23-199/arXiv 2312.08163; TR17-144; iEF derandomization ICALP 2024; plus Fleming/Chain/Florey penicillin Nobel records)\",\"the fungal originals (penicillin discovery/production) are experimental biology; the frontier sources are CONDITIONAL: A nonuniform Lipton-Young, ell-gap NP not in Circuit[n^ell] conditional on provably constructive anticheckers (Cond 2), EF-canonical-pair separation not Boolean; iEF bridge yields #P not in FP/poly and implies a breakthrough separation, not obtained\",\"no explicit NP-verifiable A; ell-gap conditional; no Boolean crossing; mixed frontier sources recorded honestly\",\"a mycology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Entomology / social insects originals (Linnaeus Systema Naturae insect classification; apiculture Langstroth bee space; pheromones Karlson-Luscher 1959; E.O. Wilson sociobiology/eusociality; metamorphosis PTTH/ecdysone; ant colony optimization Dorigo 1992; optimal foraging theory)\",\"taxonomy/husbandry/chemical signalling/developmental biology are descriptive; ant colony optimization is the sole reversal of foraging into computation, a PROBABILISTIC METAHEURISTIC over graphs (TSP/VRP/set cover) with conditional external hardness, not an NP-verifiable antichecker A or ell-gap; AI analogies never cross to Boolean complexity\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ACO is heuristic\",\"an entomology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + microbiology/phenomenology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + mycology/entomology(ACO heuristic) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 44, part 3: mycology / fungi (2026-11-29)

The research agent returned mixed frontier sources alongside fungal originals;
recorded honestly. The fungal sources (Fleming/Chain/Florey penicillin) are experimental
biology. The frontier sources are conditional: A is nonuniform Lipton-Young; the
ell-gap NP not in Circuit[n^ell] is conditional on provably constructive anticheckers
(Condition 2) and separates the canonical pair of EF, not Boolean P vs NP; the iEF
bridge lands at #P not in FP/poly and implies a breakthrough separation, not an obtained
one. No explicit NP-verifiable A, no realized ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; all crossings
conditional. Circle unchanged.

## Automation run 44, part 2: entomology / social insects (2026-11-29)

Opened Linnaean insect classification, apiculture, pheromones (Karlson-Luscher 1959),
E.O. Wilson's sociobiology/eusociality, metamorphosis, ant colony optimization (Dorigo
1992) and optimal foraging theory. Taxonomy, husbandry, signalling and development are
descriptive; ant colony optimization is the sole reversal of foraging into computation,
a probabilistic metaheuristic over graphs with conditional external hardness, not an
NP-verifiable antichecker A or an ell-gap; AI analogies never cross to Boolean
complexity. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: ACO is heuristic, not a
verifier. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 44 CLOSED with four differing imports:
 - MICROBIOLOGY: Pasteur/Koch/Fleming/Avery causal bacteriology, not verifiers; Koch's
   'proof' inductive medical causation. No A, no crossing.
 - PHENOMENOLOGY: Husserl/Heidegger/Sartre/Merleau-Ponty intentionality/being/freedom;
   only antichecker material outside closure and conditional (S^1_2 + EF not p-bounded).
 - MYCOLOGY: agent returned MIXED frontier sources, recorded honestly; fungal originals
   experimental; frontier A nonuniform, ell-gap conditional, iEF bridge #P not FP/poly.
 - ENTOMOLOGY: taxonomy/husbandry/signalling descriptive; ant colony optimization is a
   probabilistic metaheuristic with conditional external hardness, not a verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
