from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

USER QUESTIONS (30 Nov 2026): what settles each open row? Do any settle P=NP? Do the brute-forced
configurations involve solving the open items?
 - WHAT SETTLES EACH:
   * NP=coNP? - a complement seal on the time axis (Immerman-Szelepcsenyi-type technique); or a language in
     NP\\coNP. ASYMMETRY: certifying NP!=coNP gives P!=NP immediately; certifying NP=coNP settles nothing about P.
   * NP=PSPACE? - a bridge between time state and space state at poly bound (collapse or TQBF separation).
     ASYMMETRY: certifying P=PSPACE gives P=NP immediately (P subset NP subset PSPACE); NP!=PSPACE settles nothing.
   * BPP=P? - certifying a hard function in E (Impagliazzo-Wigderson), with premise and conclusion equivalent in
     difficulty. Settles nothing on P vs NP either way.
   * P subseteq NP strict? - IS P!=NP; settled by any of the four open premises.
 - DO ANY SETTLE P=NP: the two high-value contacts are NP!=coNP (=> P!=NP) and P=PSPACE (=> P=NP). BPP=P is
   genuinely separate.
 - EXTENDED BRUTE FORCE (brute_force_all_open.py): all open items as variables (A1..A8 incl. NP=PSPACE and
   BPP=P), proved constraints only (P=NP=>NP subset P/poly, P=NP=>NP=coNP, NP=PSPACE=>NP=coNP, anticheckers
   => escape P/poly, anticheckers => EF not p-bounded). Result: 68 of 256 configurations consistent.
   P=NP true in 8, false in 60. NP=coNP true in 48, false in 20. NP=PSPACE true in 28, false in 40.
   BPP=P true in 34, false in 34. ell-gap realized in 12 configurations - ALL with P!=NP.
 - READ: each configuration assigns every open item; none certifies any (BGS oracles keep both world-groups
   consistent). The enumeration is the shape of the possibility space, not a verdict (Fig 9 :60).
 - No P=NP or P!=NP claim. No ground-certified receipt.
"""
p.write_text(s, encoding='utf-8')
print('recorded')
