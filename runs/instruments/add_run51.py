from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a forensic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a forensic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Oceanography / marine science originals (thermohaline circulation AMOC conveyor belt; Ekman transport 1902 wind-driven 90-degree flow/coriolis; tides harmonic prediction/Laplace tidal equations; ocean surface waves stochastic sea states; marine ecosystems/food webs; ocean acidification carbonate chemistry)\",\"density/wind-driven circulation, tidal harmonic prediction and stochastic wave spectra are physical/statistical; 'Complexity of research findings' means ecological response complexity, not computational complexity; no SAT truth tables, verifier/antichecker or advice-sampling\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physical oceanography\",\"an oceanography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Auction theory / market design originals (Vickrey second-price truthfulness 1961; revenue equivalence; Myerson optimal auction virtual valuations/ironing 1981; Gale-Shapley stable matching deferred acceptance 1962; spectrum auctions; mechanism design/revelation principle/VCG; 'reverse game theory' design metaphor)\",\"mechanisms are incentive-compatibility constructions with expected-revenue proofs over known distributions; the only 'reverse' language is mechanism design as reverse game theory (backwards design), a METAPHOR not a complexity reversal; matching hardness (couples NP-complete, counting #P-complete, popular matching NP-hard) is conditional/intra-domain\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reverse game theory is a design metaphor\",\"an auction/market-design result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + forensic-identification = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + oceanography/auction-theory = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 51, part 1: oceanography / marine science (2026-11-29)

Opened thermohaline circulation, Ekman transport (1902), tides/harmonic prediction,
stochastic ocean surface waves, marine ecosystems and ocean acidification. Density/wind-
driven circulation, tidal harmonic prediction and stochastic wave spectra are physical/
statistical; "Complexity of research findings" means ecological response complexity, not
computational complexity. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: physical complexity is not
computational complexity. Circle unchanged.

## Automation run 51, part 2: auction theory / market design (2026-11-29)

Opened Vickrey's second-price auction (1961), revenue equivalence, Myerson's optimal
auction (1981), Gale-Shapley stable matching (1962), spectrum auctions, mechanism design
and the "reverse game theory" description. Mechanisms are incentive-compatibility
constructions with expected-revenue proofs over known distributions; the only "reverse"
language is mechanism design as reverse game theory (backwards design), a metaphor, not a
complexity reversal; matching hardness (couples NP-complete, counting #P-complete, popular
matching NP-hard) is conditional and intra-domain. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: reverse game theory is a
design metaphor, not a complexity reversal. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
