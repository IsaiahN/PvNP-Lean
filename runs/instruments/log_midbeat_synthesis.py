from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

RUN 173 MID-BEAT SYNTHESIS (3 of 4 rooms in): the construction routes converge on one wall.
 - MCSP route: the witness format is real (Hirahara's MCSP* - partial truth tables with don't-care stars,
   NP-verifiable, NP-hard under randomized reductions), but the import it demands is the hard function itself.
   Murray-Williams: SAT not reducible to MCSP under n^{1/2-eps}-time projections; Mazor-Pass: GapMCSP not
   Levin-NP-complete in Obfustopia; Hirahara-Ilango FOCS'25 NP-hardness conditional on three heavy assumptions.
 - Uniform refuter route: per-algorithm refuters (GST) are conditional on the solver's known failure; the
   algorithm-independent object (explicit obstruction / antichecker set) IS the separation - Chen-Jin-Williams
   sharp threshold: unconditional witnesses exist only below n^2-size formulas; at polynomial size they are
   EQUIVALENT to a breakthrough lower bound (EXP not in 2^{o(n)}-size formulas).
 - Learning route: the altitude brake - every transference lands the hard function ABOVE the learner
   (EXP^NP, DTIME(n^{omega(1)}), ZPEXP, BPE), never in NP. The witness brake - an efficient learner for a
   strong class contains, as its compression step, exactly a Razborov-Rudich truth-table distinguisher:
   the learner is the natural proof in a different coat (OS17 dichotomy makes the identity literal).
 - CONVERGENCE: three routes, one wall. The wall is the Kabanets-Cai object: an efficient test that finds or
   certifies hardness is an easy natural property and breaks strong PRGs. Every route either (a) imports
   hardness stronger than what it witnesses (MCSP conditional, hardness-randomness), (b) overshoots NP
   (learning's altitude), or (c) is per-algorithm and conditional (refuters). The sharp-threshold theorem
   (CJW20) says this is not an accident: below n^2 formulas, witnesses are unconditional; at polynomial size,
   witness and separation are the same object.
 - Fig 9 :60 holds: every route returns filters (existence characterizations, conditional equivalences,
   per-algorithm certificates). The witness - the explicit NP-verifiable antichecker set A over SAT truth
   tables - is the separation in artefact form, and nothing in any frame manufactures it from inside.
 - No P=NP or P!=NP claim. No ground-certified receipt.
"""
p.write_text(s, encoding='utf-8')
print('synthesis recorded')
