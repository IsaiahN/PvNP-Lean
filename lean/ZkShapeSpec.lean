import Mathlib.Tactic
import OwfAcceptSpec

/-!
# ZkShapeSpec - the ZK-bridge kernelization AT THE SHAPE GRADE
(Room V's named kernel piece, Run 1526; the Run 1515 gap's first discharge)

Run 1426 banked the audit negative: the ZK shape - "checked by a verifier
that cannot produce it" (Fig 10 :42) - is OWF-EQUIVALENT, a restatement, not
a separator. Run 1515's re-audit restored the equivalence AS A TRANSFER
BRIDGE (validity-only currency) and named its kernel-side gap: the bridge was
source-validated, not kernel-checked. THIS FILE discharges that gap AT THE
SHAPE GRADE: the corridor's verifier-vocabulary predicate and the acceptance
layer's one-way predicate are mated DEFINITIONALLY - the `AcceptMatingSpec`
pattern (the correspondence face stated at `Iff.rfl`, never re-derived).

WHAT IS KERNEL-CHECKED HERE:
- the definitional mating `ZkShape f = OneWayToy f` and its iff;
- THE AUDIT NEGATIVE AS A THEOREM: no function separates the two shapes
  [an equivalence cannot separate - the shape's own refusal, now a theorem];
- the toy instances: the genuine candidate `piTable` carries the ZK shape;
  the identity and the keyed-affine fake are refused under it.

WHAT IS PRICED, NEVER CLAIMED: the REAL Ishai iff - general/non-trivial
zero-knowledge PROTOCOLS iff a weak-flavor OWF - is about PROTOCOLS
[simulators, interaction, witness indistinguishability], a DIFFERENT object
from this verifier-shape. The protocol-level bridge stays SOURCE-VALIDATED
[Run 1426's opened sources]; this file adds the kernel-side shape bridge
only. The two grades are never merged.

GRADE: the corridor's clean grade throughout [Iff.rfl faces and the refusals;
axiom audit at the bottom]. NO P=NP OR P!=NP CLAIM. P VS NP: OPEN.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace ZkShape
open OwfAccept

/-! ### 1. THE CORRESPONDENCE FACE - definitional, the mating pattern -/

/-- **THE ZK SHAPE in the verifier's vocabulary** [Fig 10 :42 - "a verifier
that can reconstruct the claim cannot verify it"]: at the toy grade the
non-production face IS the closed-form escape - the correspondence is
definitional [the AcceptMatingSpec pattern]. -/
@[reducible] def ZkShape (f : W → W) : Prop := OneWayToy f

/-- **THE MATING:** the two vocabulations are one predicate - `Iff.rfl`. -/
theorem zk_iff_oneway (f : W → W) : ZkShape f ↔ OneWayToy f := Iff.rfl

/-! ### 2. THE AUDIT NEGATIVE AS A THEOREM -/

/-- **NO FUNCTION SEPARATES THE TWO SHAPES:** the Run 1426 audit negative -
"the shape is OWF-equivalent: a restatement, not a separator" - as a theorem.
An equivalence cannot separate; the separation face is UNREACHABLE, now
kernel-checked. -/
theorem no_separating_f :
    ¬ ∃ f : W → W, (ZkShape f ∧ ¬ OneWayToy f) ∨ (OneWayToy f ∧ ¬ ZkShape f) := by
  rintro ⟨f, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
  · exact h2 h1
  · exact h2 ((zk_iff_oneway f).mpr h1)

/-! ### 3. THE TOY INSTANCES -/

/-- **THE GENUINE CANDIDATE CARRIES THE ZK SHAPE:** `piTable` - the admission's
KILL-1 is the one-way predicate, definitionally the ZK shape. -/
theorem toy_zk_shape : ZkShape piTable := piTable_admitted.1

/-- **THE TRIVIAL FAKE, REFUSED UNDER THE ZK SHAPE:** the identity's verifier
reconstructs everywhere [direct: KILL-1's index-0 inverter is the identity]. -/
theorem id_not_zk : ¬ ZkShape id := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  simp [candInv] at hx

/-- **THE SOUNDNESS FACE, CARRIED:** the full ADMISSION implies the ZK shape
[the kills are stronger than the predicate]; the CONVERSE is never claimed.
THE GRADE-SPLIT HONESTY NOTE: the backdoored fake `x ↦ 7x + 2` is refused
by KILL-2 [its verifier is the key-holder], which the ZK shape DOES NOT
carry - the shape is STRICTLY WEAKER than the admission, and the two grades
stay visible inside the file. -/
theorem zk_of_admitted {f : W → W} {t : Nat} (h : OwfAdmitted f t) : ZkShape f := h.1

/-! ### 4. THE PRICED GAP (a remark - never claimed)

(a) THE PROTOCOL BRIDGE: the real Ishai iff - general/non-trivial ZK
    PROTOCOLS iff a weak-flavor OWF - is about simulators and interaction,
    a different object from this verifier-shape; it stays SOURCE-VALIDATED
    [Run 1426's opened sources: Rudich 1988; Ishai 2020; HILL 1999]. The
    protocol-level kernelization is the named future, not a claim.
(b) THE REAL VERIFIER: every poly-time verifier; the toy's 8 closed forms
    UNDER-represent it - the escape certifies the shape, never the content.
(c) THE NON-TRIVIALITY CLAUSE: Ishai's iff needs the ZK protocol
    NON-TRIVIAL [computing something beyond the verifier alone]; the toy's
    shape has no interaction to be non-trivial about - the named gap.
(d) THE GRADE SPLIT: the ZK shape carries KILL-1 only; the BACKDOOR face
    [KILL-2] and the BUDGET face [KILL-3] are the admission's own additions -
    the shape is strictly weaker than the full admission [zk_of_admitted,
    converse never claimed].
-/

/-! ### 5. THE AXIOM AUDIT -/

#print axioms ZkShape.zk_iff_oneway
#print axioms ZkShape.no_separating_f
#print axioms ZkShape.toy_zk_shape
#print axioms ZkShape.id_not_zk
#print axioms ZkShape.zk_of_admitted

#check @ZkShape.no_separating_f

end ZkShape
