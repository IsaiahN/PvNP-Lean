from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

USER ASSUMPTION (30 Nov 2026): at stratum C the instruments are too weak to detect continued recursion below the boundary.
 - Governing lines re-opened verbatim: Fig 6 :27 "some unreachability is depth and some is genuine absence, and
   from inside the frame the two look the same"; Fig 6 :27 (membrane) "A link with no instrument is not a link
   that works. It is a link nobody has looked at"; Fig 8 :39 "So a search that finds nothing is never a proof of
   absence"; Fig 8 :49-51 "more search at the same reach: is it in here and unfound? The closure does not change...
   Figure 8 separates underivable-in-principle from unreachable-at-this-budget. The two instruments above both
   answer the first. Nothing here answers the second."
 - VERDICT: the assumption is correct and tether-licensed. Silence at C is not a verdict. We cannot distinguish
   "recursion continues below our resolution" from "recursion genuinely stops," so C stays a suspected, uncertified
   boundary — a filter (Fig 9 :60), never a crossing. No claim that recursion does or does not continue.
 - Encoded in p_np_venn.html panel 1c: "WORKING ASSUMPTION: at C the instruments are too weak to detect continued
   recursion below the boundary" with Fig 6 :27 and Fig 8 :39 citations. Re-rendered and inspected.
 - No P=NP or P!=NP claim. Circle unchanged.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
