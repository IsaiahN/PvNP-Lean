import LeanReceipts.B5QUcertPrep
import LeanReceipts.B5QUcertSmall
import LeanReceipts.B5QUcertLarge

/- B5QUcertBounded: the U_CERT BOUNDED composition - the four-window
ErrDichotomy tree (B5QUcertPrep.UCertBounded) banked from the certified
branches plus the (6,2) leg's honest resolution.

THE (6,2) LEG - ROUTE (1), THE EXHIBIT (census-level, this file):
ErrDichotomy at (6,2) = Or (AllErrAtP, the SILENT Eq-sign) (HasDodgingPair,
a cert-correct MISCLASSIFYING pair). The certified datum
(B5QS2PortE.prodDodgeFree6s2_eval, carried via the boundary) says every
cert-correct rung-2 census-product pair MISCLASSIFIES at p6. The emitted
(F)-class's FIRST pair - head census index 0, rest class index 577 (the
l2Ex6s2 rest) - is cert-correct on all five cert6s2 points (banked
kernel-checked per-pair datum B5QFixF6s2Snd.F6s2_sound_true, entry (0,577))
AND fires at p6 (B5QFixF6s2Err.F6s2_err_true, entry (0,577)); the labeled
probe B5QUCB62Probe (compat6 0 577 = true, pFire6 0 577 = true, richSize 2)
fixed the witness. So HasDodgingPair holds by the exhibit + the datum: the
existence is the W3 falsifier's condition at the CENSUS-PRODUCT level
(the W3 probe's own witness was fragment-level - probeW3_g_not_census -
and stays unwired). The certified Eq-sign AllErrAtP is REFUTED at (6,2)
(banked as allErrAtP_win6s2_refuted - the counterexhibit is a BANK, the
falsifier's negative is a filter; NO P VS NP CLAIM, the kernel is the
arbiter).

THE TREE: ucertBounded := Or.inl ⟨the (6,2) leg, errDichotomy_win6s3
(B5QUcertSmall, the rung-mismatch shape-law discharge at (6,3))⟩; the right
alternative is ucertLargeHalf (B5QUcertLarge: Or.inr errDichotomy8s3), banked
and unused in the composition term - the tree shape is B5QUcertPrep's
UCertBounded exactly. IMPORT CLOSURE: B5QUcertSmall already unites
B5QUcertSplit→Block5q (F6s2_err_true / F6s2_sound_true transitively),
B5QS2Scan6s3Full (cert6s2_length), and B5QUcertLarge (ucertLargeHalf);
the getD_append_ge clash is cleared (B5QS2Scan8s3's copy is
getD_append_ge8s3); no other duplicate qualified names appear (the compile
IS the check - diagnostics-first on any "environment already contains").

NO P=NP OR P!=NP CLAIM. The kernel is the arbiter. -/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace B5Q

open B5F B5J B5L Step

/-- The emitted (F)-class's FIRST pair is a member of the emitted class
(the index-0 extraction; the class is a literal list, head (0, 577)). -/
theorem dodge62_first_mem : Fpair6s2 (F6s2idx.getD 0 (0, 0)) ∈ Fpairs6s2 := by
  refine List.mem_map.mpr ⟨F6s2idx.getD 0 (0, 0), ?_, rfl⟩
  exact getD_mem F6s2idx (0, 0) 0 (by decide)

/-- **THE EXHIBIT'S CERT-CORRECTNESS (the census-level bank):** the
emitted (F)-class's first pair defeats cert6s2 - cert-correct at all five
cert points (F6s2_sound_true's entry (0,577) + the cert's 5-point length
+ the label bridge certLab6_at). -/
theorem dodge62_pair_correct :
    B5F.defeats3 cert6s2
      (pairCirc (atG censusClass6 0) (restOf6s2 (atP restIdx6s2 577))) := by
  intro a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have hk5 : k < 5 := by rw [cert6s2_length] at hk; exact hk
  subst hget
  have hall := B5L.all_extract
    (fun pr => (List.range 5).all (fun m =>
      evalRich (pairCirc pr.1 pr.2) (cert6s2.getD m []) == atB certLab6 m))
    Fpairs6s2 F6s2_sound_true (Fpair6s2 (F6s2idx.getD 0 (0, 0))) dodge62_first_mem
  have hp := beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk5))
  exact hp.trans (certLab6_at k hk5)

/-- **THE EXHIBIT'S FIRE (the census-level bank):** the emitted (F)-class's
first pair classifies the entering point p6 as TRUE (F6s2_err_true's entry
(0,577)) - against satOfBits p6 = false (p6_off), the MISCLASSIFICATION. -/
theorem dodge62_pair_fires :
    evalRich (pairCirc (atG censusClass6 0) (restOf6s2 (atP restIdx6s2 577))) p6
      = true := by
  have hall := B5L.all_extract
    (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)
    Fpairs6s2 F6s2_err_true (Fpair6s2 (F6s2idx.getD 0 (0, 0))) dodge62_first_mem
  exact beq_iff_eq.mp hall

/-- **THE CENSUS-LEVEL EXHIBIT (THE BANK - route (1)):** a cert-correct
run-2 census-product pair EXISTS at the (6,2) window, and the certified
datum makes it MISCLASSIFY: the W3 falsifier's condition at the
census-product level, banked. -/
theorem censusDodgePair62 :
    HasDodgingPair cert6s2 6 censusClass6 restClass6s2 p6 :=
  ⟨atG censusClass6 0, restOf6s2 (atP restIdx6s2 577),
    getD_mem censusClass6 G0 0 (by decide),
    List.mem_map.mpr ⟨atP restIdx6s2 577,
      getD_mem restIdx6s2 (0, 0) 577 (by decide), rfl⟩,
    ⟨richSize_restOf6s2 _, dodge62_pair_correct⟩,
    by intro hcon
       rw [p6_off] at hcon
       rw [dodge62_pair_fires] at hcon
       exact Bool.noConfusion hcon⟩

/-- **THE COUNTEREXHIBIT BANKED (never deleted):** the certified Eq-sign
AllErrAtP - every cert-correct pair SILENT at p6 - is REFUTED at the (6,2)
window: the exhibited pair satisfies the certificate (defPairF3) yet errs
(≠). This is the falsifier's negative acting as a FILTER on the banked
Eq-sign shape, not a deletion. -/
theorem allErrAtP_win6s2_refuted :
    Not (AllErrAtP cert6s2 6 censusClass6 restClass6s2 p6) := by
  intro hall
  obtain ⟨g, rest, h1, h2, hF, hne⟩ := censusDodgePair62
  exact hne (hall g rest h1 h2 hF)

/-- **THE (6,2) LEG (PROVEN, route (1)):** the Prep's ErrDichotomy at the
6s2 window closes on the HasDodgingPair side - the exhibit + the certified
datum. -/
theorem errDichotomy_win6s2 :
    ErrDichotomy cert6s2 6 censusClass6 restClass6s2 p6 :=
  Or.inr censusDodgePair62

/-- **THE U_CERT BOUNDED COMPOSITION (PROVEN):** the four-window
ErrDichotomy tree, exact B5QUcertPrep.UCertBounded shape - the (6,2) leg
(exhibit route) as the small half's primary branch, the (6,3) leg (the
rung-mismatch shape-law discharge, B5QUcertSmall.errDichotomy_win6s3) as
the small half's banked inner-right sibling, and the n = 8 half
(B5QUcertLarge.ucertLargeHalf = Or.inr errDichotomy8s3) as the banked
outer-right alternative. -/
theorem ucertBounded : UCertBounded :=
  Or.inl (Or.inl errDichotomy_win6s2)

end B5Q

/- The axiom audit (the discipline: every new theorem audited). -/

#print axioms B5Q.dodge62_first_mem
#print axioms B5Q.dodge62_pair_correct
#print axioms B5Q.dodge62_pair_fires
#print axioms B5Q.censusDodgePair62
#print axioms B5Q.allErrAtP_win6s2_refuted
#print axioms B5Q.errDichotomy_win6s2
#print axioms B5Q.ucertBounded
