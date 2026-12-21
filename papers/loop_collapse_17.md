# Salvage — collapse loop 17 (ΨU3m2 partial)

Salvage record: the collapse room hit its API key limit mid-loop-17
(ΨU3m2 same-fuel closed form). Main session verified and banked the
green prefix only; the incomplete induction is NOT committed.

Banked (lean/BothCollapseShadow.lean append through ΨU3m2_zero_le_phi3form):
PsiU3m2aux/EBT2-style same-fuel definitions, PsiU3m2_prec_eq,
PsiU3m2_leaf/query/succ_leaf, PsiU3m2_prec_snd0, and
PsiU3m2_zero_le_phi3form (fuel-1 case incl. rfind' via stopIdx cf x 0 = 0).
One stray `rfl` bullet removed by main session (no-goals error); otherwise
append verbatim from the room's splice.

Not banked: PsiU3m2_le_phi3form_aux induction (missing rfind' case;
prec cf-term at snd>=1; omega at the hsum step). The room's full splice
remains in the main session's backup patch
(AppData/Local/Temp/opencode/salvage_deadrooms.patch) for resumption.
Remaining lemma unchanged: same-fuel PsiU3m2 closed form +
PsiU3m2_le_phi3form (guard-aware envelope), then Phi vs altQ.

Verification: lake env lean BothCollapseShadow.lean EXIT=0 (main session,
after truncation to the green prefix at line 13014 pre-truncation numbering;
PsiU3m2_zero_le_phi3form is the last theorem). 0 sorryAx in output.

No P=NP/P!=NP claim. Persistence UNKNOWN both directions; minimum stays 7.
