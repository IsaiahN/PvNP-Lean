import Mathlib.Tactic

/-!
# OwfAcceptSpec - THE ACCEPTANCE LAYER FOR OWF CANDIDATES, STATED AND PRICED
(the cryptomania default lane, deliverable [2]; the record's Run 1391)

THE ONE QUESTION: CAN THE MANUFACTURED-CANDIDATE PROGRAM'S ACCEPTANCE
SPECIFICATION BE BUILT AT THE CORRIDOR'S STANDARD - Run 1202's principle
applied to one-way-function candidates: the fake-detection ledger is the
real object's acceptance specification, every kill is an admission test,
the checks define the object, and the specification is complete exactly as
far as the fake forms have been named - with the kills kernel-checked as
Lean statements over a concrete candidate family, a genuine candidate
ADMITTED, the named fakes REFUSED, and the two-grade discipline carried?

THE PRINCIPLE (Run 1202's, carried verbatim in substance): the acceptance
layer is NECESSARY NOT SUFFICIENT - it defines what a candidate
manufacture must pass; it does not build one (the find side remains the
expensive face). The specification is OPEN-ENDED: each new fake form adds
a kill; the completeness decision-grade never closes.

THE THREE KILLS (each an ADMISSION TEST - the checks define the object):

- **KILL-1 (the closed-form kill):** the candidate escapes the stated
  candidate-inverter language - the OneWayToy shape (CryptoChainSpec's
  predicate, restated here self-contained). The real adversary (every
  poly-time machine, negligible average-case failure) is the named gap.
- **KILL-2 (the oracle-keyed kill, FAKE-A1b's transfer):** the candidate
  is NOT a keyed affine composition - no secret key makes inversion easy
  for the key-holder (the backdoor face: a map that looks hard but is
  easy under a hidden parameter is refused at the manufactured grade).
  The real face (the key-recovery adversary class) is the named gap.
- **KILL-3 (the time-budget kill, Run 1389's face):** each candidate
  inverter fails on at least `t` of the window's 16 cells - the escape is
  WINDOW-WIDE, not point-wise: the hardness certificate is a TIME-BUDGET
  certificate, the wall as a per-cell list keyed by budget (Campaign VC's
  selector form at the candidate scale). The real face (the negligible
  fraction over the standard ensemble) is the named gap.

THE ADMISSION: `OwfAdmitted f t` = the three kills' conjunction. The
layer's soundness face: the admission implies the one-way predicate (the
kills are STRONGER than the predicate - an admitted candidate is a
predicate witness, never conversely).

THE TWO-GRADE DISCIPLINE (Run 1271's, carried; the mating stated as a
correspondence remark, never a theorem): the manufactured admission is the
PROTOCOL grade's object; the kernel-checked conditional lives at
tether-lean (CryptomaniaChain + PaperLib.Selman, the record's Run 1266;
the first full barrel build at Run 1388). An admitted candidate does NOT
prove the formal premise - the two grades are never merged; what the
admission buys is a CHECKABLE object the conditional can consume IF the
formal grade's bridge is ever priced and built (that bridge is the lane's
priced future, not a claim).

FALSIFIER DISCIPLINE: a kill that fails on the genuine candidate is the
layer's own refuter (the specification's error, banked); a fake that
passes all kills is a MISSING KILL - the specification's completeness is
exactly as far as the fake forms are named, and each passing fake adds a
kill (the open-ended rule). No P=NP or P!=NP claim anywhere. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace OwfAccept

abbrev W := Fin 16

/-! ### 0. THE CANDIDATE-INVERTER LANGUAGE (shared with CryptoChainSpec) -/

def candInv : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

/-- The one-way predicate at toy grade (CryptoChainSpec's shape, restated
self-contained; reducible so `decide` unfolds it). -/
@[reducible] def OneWayToy (f : W → W) : Prop :=
  ∀ i : Fin 8, ∃ x : W, candInv i (f x) ≠ x

/-! ### 1. THE THREE KILLS (each an admission test) -/

/-- **KILL-1 - the closed-form kill:** the candidate escapes the stated
inverter language. REDUCIBLE so `decide` unfolds the full admission. -/
@[reducible] def Kill1 (f : W → W) : Prop := OneWayToy f

/-- **KILL-2 - the oracle-keyed kill (the backdoor face):** the candidate
is not expressible as ANY keyed affine map - no hidden key parameter
makes inversion easy for the key-holder. -/
@[reducible] def Kill2 (f : W → W) : Prop :=
  ∀ a b : W, ∃ x : W, f x ≠ a * x + b

/-- **KILL-3 - the time-budget kill (Run 1389's face):** each candidate
inverter fails on at least `t` of the window's 16 cells - the escape is
window-wide (the certificate's per-cell list keyed by budget). -/
@[reducible] def Kill3 (f : W → W) (t : Nat) : Prop :=
  ∀ i : Fin 8,
    t ≤ (List.finRange 16).countP (fun x => decide (candInv i (f x) ≠ x))

/-- **THE ADMISSION:** the three kills' conjunction - the checks define
the object. -/
@[reducible] def OwfAdmitted (f : W → W) (t : Nat) : Prop :=
  Kill1 f ∧ Kill2 f ∧ Kill3 f t

/-! ### 2. THE LAYER'S SOUNDNESS FACE -/

/-- **THE ADMISSION IMPLIES THE PREDICATE:** an admitted candidate is a
one-way-predicate witness (the kills are stronger than the predicate;
KILL-1 is the predicate itself, so the soundness face is the left
conjunct). The converse is NEVER claimed: a predicate witness need not be
admitted - the kills are the layer's own added content. -/
theorem admitted_implies_oneway (f : W → W) (t : Nat)
    (h : OwfAdmitted f t) : OneWayToy f := h.1

/-! ### 3. THE TOY INSTANCES (proved at toy scale) -/

/-- **THE GENUINE CANDIDATE:** the CryptoChainSpec table - ADMITTED at the
budget band `t = 12` (every candidate inverter fails on at least 12 of
the window's 16 cells; the table is not affine; it escapes every
closed-form inverter). -/
def piTable : W → W := ![3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]

theorem piTable_admitted : OwfAdmitted piTable 12 := by decide

/-- **THE TRIVIAL FAKE, REFUSED:** the identity map is killed by KILL-1
(the identity inverter inverts it everywhere - no escape exists). -/
theorem id_not_admitted : ¬ OwfAdmitted id 12 := by
  intro h
  have h0 := h.1 0
  obtain ⟨x, hne⟩ := h0
  simp [candInv] at hne

/-- **THE BACKDOORED FAKE, REFUSED:** the keyed affine map `x ↦ 7x + 2`
is killed by KILL-2 - it IS a keyed affine composition (the hidden key
`(7, 2)` inverts it everywhere: the kill's own witness). -/
theorem backdoored_not_admitted :
    ¬ OwfAdmitted (fun x => 7 * x + 2) 12 := by
  intro h
  have h2 := h.2.1 7 2
  obtain ⟨x, hne⟩ := h2
  exact hne rfl

/-! ### 4. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE REAL ADVERSARY: every poly-time machine (the toy's 8 closed forms
    UNDER-represent it - the escape certifies the shape, never the
    content; the kernel-checked real form lives at tether-lean via
    PaperLib's `IsAverageCaseOneWay`).
(b) THE REAL BACKDOOR CLASS: the key-recovery adversaries beyond the
    affine family (the toy kills affine forms only; a real kill prices
    the candidate against the declared key-embedding class).
(c) THE REAL BUDGET BAND: the negligible fraction over the standard
    ensemble (`n^(-c)` - upstream, kernel-checked); the toy's `t` of 16
    is the shape's stand-in (the per-cell list keyed by budget scales to
    Campaign VC's selector form).
(d) THE MATING (deliverable [3]): the witness-forward hunt's
    empirical-hardness engine supplies candidates AND their per-cell
    failure data (N4's structure-robustness: in-window instance
    engineering is FREE - the hardness floor follows by the mass lemma);
    the admission layer adjudicates; the kernel-checked conditional
    consumes at the formal grade's bridge - priced, never claimed.
(e) THE OPEN-ENDED RULE: the specification is complete exactly as far as
    the fake forms are named - each fake that passes all kills adds a
    kill (FAKE-A1/A2/FAKE-A1b's precedent, Run 1202). The construction
    remains the expensive side: this layer ADMITS, it does not BUILD.
The two-grade discipline: no theorem here or downstream claims P = NP,
P != NP, or that any one-way function exists. The manufactured admission
is the protocol grade's object; the formal premise stays open. Circle.
-/

/-! ### 5. THE CAPSTONE: THE LAYER SEPARATES THE GENUINE FROM THE FAKES -/

/-- **THE ACCEPTANCE LAYER'S CAPSTONE:** the genuine candidate is ADMITTED
at the stated budget band, and both named fakes are REFUSED (the trivial
fake by the closed-form kill, the backdoored fake by the oracle-keyed
kill) - the specification is non-vacuous AND discriminating at toy
scale. This certifies the LAYER (the checks define a testable object),
never any real-world candidate: the filters remain filters. -/
def OwfAcceptSound (t : Nat) : Prop :=
  OwfAdmitted piTable t ∧
  ¬ OwfAdmitted id t ∧
  ¬ OwfAdmitted (fun x => 7 * x + 2) t

/-- The capstone, proved by the three toy outcomes. -/
theorem owfAccept_sound_toy : OwfAcceptSound 12 :=
  ⟨piTable_admitted, id_not_admitted, backdoored_not_admitted⟩

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: decide over the finite structures - the profiles should
be [propext, Quot.sound] or cleaner (the corpus's clean standard); 0
sorryAx; 0 Classical.choice. The record banks whatever the audit returns,
per theorem, with any delta named. -/

#print axioms piTable_admitted
#print axioms id_not_admitted
#print axioms backdoored_not_admitted
#print axioms admitted_implies_oneway
#print axioms owfAccept_sound_toy

#check @Kill1
#check @Kill2
#check @Kill3
#check @OwfAdmitted
#check @OwfAcceptSound

end OwfAccept
