import LeanReceipts.B5QUcertPrep
import LeanReceipts.B5QUcertSmall
import LeanReceipts.B5QUcertLarge

/- B5QUcertUniversalS: THE G4/U_CERT RUNG'S UNIVERSAL - the cert-shape
dichotomy at EVERY window in the census family's domain, carried by the two
parameterized methods composed (the WATSON terminal ruling's rung 4; the
bounded form ucertBounded is certified - this is the universal form).

THE PROOF-SHAPE DECISION (the rung's own):
- THE REFINED DICHOTOMY (ErrDichotomyS): the rung-parameterized, err-sign
  form. The Prep's ErrDichotomy hardcodes rung 2 and the SILENT Eq-sign;
  the certified branches read erring as the NEq-sign at the pair's OWN rung
  (the run 723/731 shape adaptations). The refined form:
  Or (AllErrAtPErr - every cert-correct member errs at the pair's own rung)
     (LargeDodgeDatum - a cert-correct member dodges the err (silent)).
  The rung is the pair's own (defPairF3 cert s), never the parameter's
  magnitude (the granularity law; the Run 719 shape law).
- THE QUANTIFIER ORDER: the window's members' forall is INNER-most and the
  composition is POINTWISE - no induction at the census-product level. The
  scan's forall-form IS the refined all-err form (productScanS_eq_
  allErrAtPErr, rfl): the parameterized-scan theorem's census-product half
  is pure packaging; its residual sits entirely in the group-scan's own
  forall-form one level up (named, not closed here).
- THE BOUNDARY TERM: CensusBoundary (= ProdDodgeFree, the certified
  first-class def) is the dichotomy's pivot; the universal's only logical
  step is the classical case split on it (the certified norm's named
  dependency). The middle is named, never assumed empty (Ladner; Run 719).
- THE TWO METHODS: the small branch (the certified padding descent + the
  small-n scan: ucertSmallErr, [propext]) carries the boundary side; the
  large branch (the explicit dodging-pair construction lifted to a forall,
  run 723's honest dodge side = LargeDodgeDatum -> NOT ProdDodgeFree)
  carries the past-boundary side via the classical lift.
- HONEST LOAD: NONE - the file lives entirely at the census-product level;
  the window-lift transfer is consumed NOWHERE.

NO P=NP OR P!=NP CLAIM. All models/frames/conjectures are FILTERS on the
receipts, never verdicts. The kernel is the arbiter. -/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace B5Q

open B5F B5J B5L Step

/-! ### 1. THE REFINED DICHOTOMY (the universal's own shape) -/

/-- **THE REFINED ERR-DICHOTOMY (rung-parameterized, err-sign):** at a
window, either every cert-correct census-product pair errs at the entering
point (the boundary, packaged), or one dodges the err (silent). The sides
are mutually exclusive and (classically) exhaustive - the boundary decides
which side holds. -/
def ErrDichotomyS (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  Or (AllErrAtPErr cert n s heads restClass p)
     (LargeDodgeDatum cert s heads restClass p)

/-- **THE LEFT SIDE IS THE BOUNDARY (the iff, both directions banked):**
the refined all-err form and the census boundary are the same datum - the
packaging is the defPairF3 shape law (richSize rest = s carried). -/
theorem allErrAtPErr_iff_censusBoundaryRef
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) :
    AllErrAtPErr cert n s heads restClass p ↔
      CensusBoundaryRef cert n s heads restClass p :=
  ⟨fun h g rest hg hrest hsize hdef => h g rest hg hrest ⟨hsize, hdef⟩,
   allErrAtPErr_of_censusBoundaryRef cert n s heads restClass p⟩

/-! ### 2. THE SCAN'S FORALL-FORM (the parameterized-scan theorem's
census-product half - the bound statement's residual, located) -/

/-- **THE SCAN'S FORALL-FORM, P-PARAMETERIZED:** the bound statement's
ProductScan (B5QScanUniversal) with the p6 hardcoding removed and the
unused w dropped. This is the form the group-scan's method must supply at
every window. -/
def ProductScanS (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (heads : List MidRich) (restClass : List Ac0Rich) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), List.Mem g heads → List.Mem rest restClass →
    B5F.defPairF3 cert s g rest → Ne (evalRich (B5F.pairCirc g rest) p) (satOfBits p)

/-- **THE IDENTIFICATION (rfl - the finding):** the scan's forall-form IS
the refined all-err form. The parameterized-scan theorem's census-product
packaging carries NO content - the residual sits entirely in the
group-scan's own forall-form (the measurement; see the ruling). -/
theorem productScanS_eq_allErrAtPErr (cert : List (List Bool)) (n s : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) (p : List Bool) :
    ProductScanS cert s p heads restClass = AllErrAtPErr cert n s heads restClass p :=
  rfl

/-- **THE SCAN LIFTS TO THE BOUNDARY (pointwise, no induction):** the
scan's forall-form packages into the census boundary exactly - per member,
the defPairF3 shape law carries the rung. -/
theorem prodDodgeFree_of_productScanS
    (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (heads : List MidRich) (restClass : List Ac0Rich)
    (hscan : ProductScanS cert s p heads restClass) :
    ProdDodgeFree cert s p heads restClass :=
  fun g rest hg hrest hsize hdef => hscan g rest hg hrest ⟨hsize, hdef⟩

/-! ### 3. THE LARGE BRANCH'S FORALL-LIFT (the dodge side) -/

/-- **THE CLASSICAL DODGE LIFT (the large branch's honest forall-form):**
past the boundary, the dodge exhibit exists - the run 723 shape adaptation
(the honest dodge side = LargeDodgeDatum, a cert-correct member that is
SILENT at the entering point), lifted to every window. Classical: the
negation of the boundary's universal is the exhibit's existence - the
certified norm's named dependency. -/
theorem largeDodge_of_not_censusBoundary
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : Not (CensusBoundaryRef cert n s heads restClass p)) :
    LargeDodgeDatum cert s heads restClass p := by
  by_contra hnd
  apply h
  intro g rest hg hrest hsize hdef
  -- by_contra peels the Ne-unfolds-to-negation goal directly: hsilent IS the Eq.
  by_contra hsilent
  exact hnd ⟨g, rest, hg, hrest, hsize, hdef, hsilent⟩

/-! ### 4. THE EXCLUSIVITY (the dichotomy's sides at most one) -/

/-- **THE DODGE EXHIBIT REFUTES THE ALL-ERR FORM:** the witness applied to
the all-err quantifier (the mirror of the landed hasDodgingPairS_not_allErr
at the window's own rung). -/
theorem not_allErrAtPErr_of_largeDodge
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : LargeDodgeDatum cert s heads restClass p) :
    Not (AllErrAtPErr cert n s heads restClass p) := by
  obtain ⟨g, rest, hg, hrest, hsize, hcor, hdodge⟩ := h
  intro hA
  exact hA g rest hg hrest ⟨hsize, hcor⟩ hdodge

/-- **THE ALL-ERR FORM REFUTES THE DODGE EXHIBIT** (the converse). -/
theorem not_largeDodge_of_allErrAtPErr
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : AllErrAtPErr cert n s heads restClass p) :
    Not (LargeDodgeDatum cert s heads restClass p) := by
  intro hd
  obtain ⟨g, rest, hg, hrest, hsize, hcor, hdodge⟩ := hd
  exact h g rest hg hrest ⟨hsize, hcor⟩ hdodge

/-- **THE RUNG-MISMATCH SHAPE LAW, REFINED-FORM MIRROR:** a family whose
rest members ALL sit at a rung r ≠ s has an empty s-rung cert-correct
class, so the refined all-err form holds vacuously (the banked
allErrAtP_of_rung_mismatch's parameterized mirror). -/
theorem allErrAtPErr_of_rung_mismatch_S
    (cert : List (List Bool)) (n s r : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (hr : forall (rest : Ac0Rich), List.Mem rest restClass -> Eq (richSize rest) r)
    (hne : Ne r s) :
    AllErrAtPErr cert n s heads restClass p := by
  intro g rest _hg hrest hF
  obtain ⟨hsize, _⟩ := hF
  have h3 := hr rest hrest
  rw [h3] at hsize
  exact absurd hsize hne

/-! ### 5. THE UNIVERSAL (the two parameterized methods composed) -/

/-- **THE CERT-SHAPE UNIVERSAL (PROVEN - the G4/U_CERT rung's deliverable):
** at every window in the census family's domain, the refined err-dichotomy
holds. The small method (the certified padding descent + the small-n scan)
carries the boundary side; the classical dodge lift carries the
past-boundary side. Zero decides; the only logical step is the classical
case split on the boundary (the certified norm's named dependency). -/
theorem errDichotomyS_universal :
    forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
      (restClass : List Ac0Rich) (p : List Bool),
      (forall a, List.Mem a cert -> Eq a.length n) ->
      Eq p.length n ->
      Eq (satOfBits p) false ->
      ErrDichotomyS cert n s heads restClass p := by
  intro cert n s heads restClass p _hunif _hlen _hoff
  by_cases h : ProdDodgeFree cert s p heads restClass
  · exact Or.inl (ucertSmallErr cert n s heads restClass p _hunif _hlen _hoff h)
  · exact Or.inr (largeDodge_of_not_censusBoundary cert n s heads restClass p h)

/-- **THE SPLIT, HONEST-ADAPTED (PROVEN - the run 718-719 prescription's
candidate 3 at the refined form):** the dichotomy at every window resolves
through the boundary - the small method on the boundary side, the dodge
lift past it. The bound's UCertSplit shapes (B5QUcertSplit) adapted: the
large side's conclusion is the dodge exhibit (run 723's adaptation), not
the Prep's erring rung-2 form. -/
def UCertSplitS : Prop :=
  forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool),
    (forall a, List.Mem a cert -> Eq a.length n) ->
    Eq p.length n ->
    Eq (satOfBits p) false ->
    Or (And (CensusBoundaryRef cert n s heads restClass p)
            (AllErrAtPErr cert n s heads restClass p))
       (And (Not (CensusBoundaryRef cert n s heads restClass p))
            (LargeDodgeDatum cert s heads restClass p))

theorem ucertSplitS : UCertSplitS := by
  intro cert n s heads restClass p _hunif _hlen _hoff
  by_cases h : ProdDodgeFree cert s p heads restClass
  · exact Or.inl ⟨h, ucertSmallErr cert n s heads restClass p _hunif _hlen _hoff h⟩
  · exact Or.inr ⟨h, largeDodge_of_not_censusBoundary cert n s heads restClass p h⟩

/-! ### 6. THE BOUNDED REFINED LEGS (the certified supply's reach) -/

/-- **THE REFINED LEG AT (6,2):** the small method instantiated at the
port's kernel-checked datum (prodDodgeFree6s2_eval via the boundary). -/
theorem errDichotomyS_win6s2 :
    ErrDichotomyS cert6s2 6 2 censusClass6 restClass6s2 p6 :=
  Or.inl ucertSmall_win6s2

/-- **THE REFINED LEG AT (6,3):** the small method instantiated at the 6s3
scan's kernel-checked datum (prodDodgeFree6s3_eval). -/
theorem errDichotomyS_win6s3 :
    ErrDichotomyS cert6s2 6 3 censusClass6 restClass6s3 p6 :=
  Or.inl ucertSmall_win6s3

/-- **THE BOUNDED REFINED SMALL HALF (PROVEN):** both 6-windows' refined
dichotomy legs, banked together (the ucertSmallBounded6 mirror at the
refined form). -/
theorem ucertErrSBounded6 :
    And (ErrDichotomyS cert6s2 6 2 censusClass6 restClass6s2 p6)
        (ErrDichotomyS cert6s2 6 3 censusClass6 restClass6s3 p6) :=
  ⟨errDichotomyS_win6s2, errDichotomyS_win6s3⟩

end B5Q

/- The axiom audit (the discipline: every new theorem audited).
   EXPECTED: the classical lifts and the universal carry
   [propext, Classical.choice, Quot.sound] (the certified norm's named
   dependency - run 694: the choice is a NAMED LEGITIMATE DEPENDENCY);
   the packaging/rfl lemmas carry less. NO sorryAx, NO ofReduceBool. -/

#print axioms B5Q.allErrAtPErr_iff_censusBoundaryRef
#print axioms B5Q.productScanS_eq_allErrAtPErr
#print axioms B5Q.prodDodgeFree_of_productScanS
#print axioms B5Q.largeDodge_of_not_censusBoundary
#print axioms B5Q.not_allErrAtPErr_of_largeDodge
#print axioms B5Q.not_largeDodge_of_allErrAtPErr
#print axioms B5Q.allErrAtPErr_of_rung_mismatch_S
#print axioms B5Q.errDichotomyS_universal
#print axioms B5Q.ucertSplitS
#print axioms B5Q.errDichotomyS_win6s2
#print axioms B5Q.errDichotomyS_win6s3
#print axioms B5Q.ucertErrSBounded6
