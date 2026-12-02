from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

USER PROOF PROPOSAL — DOWNGRADED TO FILTER (30 Nov 2026): "prove and explain how space complexity changes/alters
time complexity and their being any space complexity changes between NP and P prevent the equivalence — that
would be the proof."
 - Re-opened verbatim: Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price
   the description. Actions price finding out whether it holds... Neither figure predicts the other, so both
   are read or the choice is made blind. Summing them into one figure is the error this names, not the fix."
   Fig 4 :28-32 "take the round trip and measure the gap... the gap is not an error to eliminate. It is the
   measurement of what the coarser description cannot hold." Fig 9 :60 "Use filters for the budget and
   witnesses for the verdict. Never let a filter hand you a verdict." Fig 2 :46 "what makes the correction
   sound is that neither frame can move it."
 - WATSON VERDICT: the intuition that space and time are linked is correct, but the proposed move fails as a
   proof for four independent reasons:
   (1) Both P and NP sit INSIDE PSPACE, and at that bound D=N holds (Savitch). The space hierarchy separations
       (PSPACE ⊊ EXPSPACE) are compatible with P=NP; they never distinguish two classes both inside PSPACE.
   (2) A space class separating P from NP would itself BE the P≠NP proof (P ⊆ NP, so the only possible
       separator contains P but not NP). It is the conclusion, not a route to it — assuming it is circular.
   (3) Relativization: Savitch's theorem relativizes (provenance: Wikipedia Savitch page, opened run 158), and
       Baker-Gill-Solovay gives oracles with P=NP and oracles with P≠NP (provenance: run 156/P versus NP page).
       Any space-vs-time argument that relativizes therefore cannot settle the Boolean question.
   (4) Tether two-currency rule forbids promoting a bit-reading (space) to an action-verdict (time). Fig 12 :130
       names this error explicitly.
 - The legitimate direction that IS known is the reverse and conditional: padding transfers a TIME collapse
   upward (P=NP implies EXP=NEXP), not a space change downward. Time-space tradeoff lower bounds exist only in
   restricted models (branching programs, etc.) and do not reach Boolean P vs NP.
 - No ground-certified receipt. Per Fig 9 :60 this claim is a FILTER, not a verdict. No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('claim downgraded and recorded')
