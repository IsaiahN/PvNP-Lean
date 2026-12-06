import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.Block5q

/- B5QFalsifierW3: the falsifier probe's Lean form - the datum's statement at
the WIDENED support (w = 3). The width-boundary probe is the datum's statement
at the widened support: the fragment misclassification at the 6s2 window with
the support widened from w = 2 to w = 3 - the SAME certificate (cert6s2), the
SAME rung (s = 2), the SAME entering point (p6); only w widens. The probe's
question: does the misclassification at w = 3 hold where the w = 2 datum holds?
The wider support ADMITS MORE fragment circuits, so the question is NOT
answered by the w = 2 datum's supply. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- **THE PROBE'S STATEMENT (the w = 3 datum, as an ordinary term):** the
fragment misclassification at the widened support - every cert-correct
support-3 width-6 fragment pair errs at the entering point p6. Exactly the
shape of MisclassAtPF cert6s2 2 2 6 p6 (the w = 2 datum
misclassAtPF_win6s2); only the w argument widens to 3. -/
def ProbeW3 : Prop :=
  MisclassAtPF cert6s2 2 3 6 p6

/-- **THE W = 2 DATUM'S FORM** (for the comparison; misclassAtPF_win6s2's
statement, conditional on the window lift): the fragment misclassification at
the datum's own support w = 2. -/
def DatumW2 : Prop :=
  MisclassAtPF cert6s2 2 2 6 p6

/- **THE INDEPENDENCE (named, NOT wired):** the w = 3 form is INDEPENDENT of
the w = 2 datum. 
ichSupportW (pairCirc g rest) 3 is a WEAKER gate than

ichSupportW (pairCirc g rest) 2 - the wider support admits MORE fragment
circuits - so ProbeW3 quantifies over a strictly larger class of pairs and
is the STRONGER claim. Neither implication is claimed or proven here:

- DatumW2 → ProbeW3 would need every NEW w = 3 pair to err at p6 too -
  exactly the falsifier's open question (the w = 2 supply
  misclassAtPF_win6s2 does NOT carry);
- ProbeW3 → DatumW2 would hold tautologically by weakening the support gate,
  but is beside the probe's question and likewise not wired. -/

/-- **THE FALSIFIER'S CONDITION (the probe's refutable form):** a single
counterexample pair at the widened support - the w = 3 hypotheses ALL hold
(the pair is cert-correct on cert6s2 at rung 2, support-3, width-6) AND the
pair does NOT err at p6 (evalRich = satOfBits): the fragment
misclassification FAILS there. -/
def FalsifierW3 : Prop :=
  Exists (fun g : MidRich => Exists (fun rest : Ac0Rich =>
    And (richSize rest = 2)
    (And (richSupportW (pairCirc g rest) 3)
    (And (richWidth 6 (pairCirc g rest))
    (And (B5F.defPairF3 cert6s2 2 g rest)
         (Eq (evalRich (pairCirc g rest) p6) (satOfBits p6)))))))

/-- **THE REFUTATION BRIDGE (PROVEN, constructive):** a falsifier witness
refutes the widened-support datum - the witness plugs into MisclassAtPF's
own universal quantifier and contradicts its conclusion. -/
theorem falsifierW3_refutes : FalsifierW3 → ¬ ProbeW3 := by
  rintro ⟨g, rest, hsize, hsupp, hwidth, hF, hcorrect⟩ hM
  exact hM g rest hsize hsupp hwidth hF hcorrect

/-- **THE BRIDGE (PROVEN, classical):** the falsifier's condition is EXACTLY
the negation of the probe's statement (the converse direction uses classical
reasoning: the datum's failure is the witness's existence). -/
theorem falsifierW3_iff : FalsifierW3 ↔ ¬ ProbeW3 := by
  constructor
  · exact falsifierW3_refutes
  · intro hno
    by_contra hne
    refine hno ?_
    intro g rest hsize hsupp hwidth hF
    by_contra hneq
    exact hne ⟨g, rest, hsize, hsupp, hwidth, hF, hneq⟩

end B5Q
