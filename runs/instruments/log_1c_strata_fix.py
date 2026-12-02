from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

VISUAL CORRECTION 5 (user, 30 Nov 2026): 1c rebuilt after user caught that polyL and DSPACE(log^3 n) sit inside PSPACE in zoom 2.
 - User: "according to zoom 2 polyL & DSPACE(log^3 n) belongs to pspace/npspce so stratum B and C need to be
   fixed in 1c unless 1b is wrong."
 - Resolution: 1b is mathematically correct (polyL = union_k DSPACE(log^k n) and DSPACE(log^3 n) are both
   subsets of PSPACE, so they nest inside the PSPACE seal). 1c was wrong and was rebuilt.
 - STRATUM A (EXPSPACE=NEXPSPACE seal): NEXP, EXP.
 - STRATUM B (PSPACE=NPSPACE seal): ALL rungs nested inside that seal in zoom 2 — PH, NP, P (time axis)
   and polyL, DSPACE(log^3 n), DSPACE(log^2 n) (space axis). Savitch lands inside B; the gap stays in B.
 - STRATUM C (suspected L=NL boundary): the pair NL = NSPACE(log n) and L = DSPACE(log n) only.
 - One G per stratum on its seal; rungs carry no G. Re-rendered and inspected p_np_venn_spine_opened.png.
 - No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
