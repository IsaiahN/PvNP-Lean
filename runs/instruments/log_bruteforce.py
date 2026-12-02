from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

BRUTE-FORCE COMPOSITION ENUMERATION (user request, 30 Nov 2026): artefact TETHER_composition_closure.txt.
 - User: "brute force all possible compositions from the origin point so we can work the math out on why the next
   stratas exist in the state they do"; and "we can prove it is the origin if it cannot be reduced further."
 - CORRECTION HONOURED: 1c "WORKING ASSUMPTION: at C the instruments are too weak" was REMOVED (it was my
   assumption, not a figure claim) and replaced with: "ORIGIN OF THE MAP: DSPACE(log n)/NSPACE(log n) is the floor
   because it is IRREDUCIBLE — no arrangement of the other terms yields it" with Fig 13 :41-44. Origin is proven by
   irreducibility (removal test), not by measurement limits.
 - USER QUESTION "does space->spectrum lead to time?": NO. Fig 13 :45-46 "An ordering varying across space gives
   a distribution, and a distribution is a fact that stays put"; :42 "Ordering does not produce adjacency."
   Spectrum bonded to space yields a distribution, not time; time is a separate irreducible state.
 - ENUMERATION: from the irreducible six under Fig 13 :74-76 (cross kinds only, two states never bond directly),
   :91-109 (every pairing available, each composition an operand). 18 depth-1 cells; depth 2..5 reach
   126 / 774 / 4662 / 27990 compositions — unbounded array — while KINDS stay six, no seventh (:113-118).
   Strata differ by WHICH structure bonded to WHICH state (:76 gradient over space != over time), not by new members.
 - BOUNDARY: this enumerates the FIGURE's composition algebra over its six terms. It does NOT derive
   PSPACE=NPSPACE or any complexity fact (Savitch is a world result corroborated by the figure, Fig 9 :60).
   No P=NP or P!=NP claim. No ground-certified receipt.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
