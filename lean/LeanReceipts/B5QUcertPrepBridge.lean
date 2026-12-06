import LeanReceipts.B5QUcertUniversalS
import LeanReceipts.B5QScanUniversal

/- B5QUcertPrepBridge: THE PREP-FORM BRIDGE - the honest disposition of
B5QUcertPrep's UCertUniversal (the Eq-sign, rung-2-hardcoded ErrDichotomy)
relative to the certified refined universal (B5QUcertUniversalS).

THE PREP FORM'S SHAPE (named, per the words-carry-models law): the Prep's
ErrDichotomy = Or (AllErrAtP - every cert-correct rung-2 pair SILENT)
(HasDodgingPair - an erring cert-correct rung-2 pair). Its sides are NOT
the boundary's sides: the left is the boundary's OPPOSITE sign, the right
is the erring exhibit (the falsifier's witness, not the dodge exhibit).
So the Prep form is a THIRD reading of the window - the rung-2 silence
map - and its universal needs a per-window datum the refined universal
does not carry: THE POPULATION DATUM (Ladner's middle, Run 719's "the
middle named, never assumed empty").

THE TWO POPULATION ROUTES (banked here as the parameterized bridges):
- THE EXHIBIT ROUTE: refined-left (all err) + a cert-correct rung-2
  exhibit => the Prep's RIGHT side (the exhibit errs). This is exactly the
  landed (6,2) leg's route (errDichotomy_win6s2 via censusDodgePair62) at
  the parameterized form.
- THE VACUITY ROUTE: no cert-correct rung-2 pair exists => the Prep's
  LEFT side vacuously. This is the (8,2) leg's route - the vacuity datum
  (the cert-correct class empty) is the in-flight Datum8s2 lane's owned
  work-item (B5QS2Datum8s2Prep/BaseC/Datum8s2; NOT imported here - the
  two-writers law).
- THE MIDDLE (named, never assumed empty): at a window PAST the boundary
  at rung 2 with a populated cert-correct class, the Prep's ErrDichotomy
  needs Or (all-silent) (an erring exhibit) - NEITHER side is supplied by
  the refined universal (the silent dodge exhibit confirms, not refutes,
  the all-silent form). This is the Prep form's genuine residual - the
  (8,2) leg once the vacuity-or-population datum lands.

THE BOUND STATEMENT'S RESIDUALS (B5QScanUniversal, read not repaired): the
bound's ProductScan hardcodes p6 in its conclusion while carrying the p
binder (the forall-form owed - ProductScanS in B5QUcertUniversalS is the
p-parameterized correction); the w parameter is unused at the
census-product level (it belongs to MisclassAtPF's fragment level - the
window-lift transfer's honest load, consumed NOWHERE here); the
CensusFamilyGenerated placeholder hardcodes a.length = 6 and its exact
invariant list is the statement's OWN residual (runs 697/699).

NO P=NP OR P!=NP CLAIM. All models/frames/conjectures are FILTERS. The
kernel is the arbiter. -/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace B5Q

open B5F B5J B5L Step

/-! ### 1. THE POPULATION DATUM (the Prep form's own per-window shape) -/

/-- **THE CERT-CORRECT POPULATION (the exhibit datum):** the window's
cert-correct class is POPULATED - a census-product pair satisfying the
certificate exists at the window's own rung. This is the population datum
the Prep form's right side consumes (the falsifier's witness condition at
the census-product level). -/
def CensusPairCorrect (cert : List (List Bool)) (s : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) : Prop :=
  Exists (fun g => Exists (fun rest =>
    And (List.Mem g heads)
    (And (List.Mem rest restClass) (B5F.defPairF3 cert s g rest))))

/-! ### 2. THE EXHIBIT ROUTE (refined-left + exhibit => the Prep's right) -/

/-- **THE EXHIBIT ROUTE (PROVEN, parameterized):** at a rung-2 window where
every cert-correct pair errs (the refined left) AND a cert-correct pair
exists (the exhibit), the Prep's ErrDichotomy resolves on its RIGHT side -
the exhibited pair is cert-correct and errs. The landed (6,2) leg's route
(errDichotomy_win6s2 via censusDodgePair62) at the parameterized form. -/
theorem errDichotomyPrep_of_left_and_exhibit
    (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (hleft : AllErrAtPErr cert n 2 heads restClass p)
    (hex : CensusPairCorrect cert 2 heads restClass) :
    ErrDichotomy cert n heads restClass p := by
  refine Or.inr ?_
  obtain ⟨g, rest, hg, hrest, hF⟩ := hex
  exact ⟨g, rest, hg, hrest, hF, hleft g rest hg hrest hF⟩

/-- **THE REFINED LEFT IS FREE FROM THE BOUNDARY** (the bridge's supply
side): at a boundary-holding window the exhibit route's first premise is
the certified small method's own conclusion. -/
theorem allErrAtPErr_rung2_of_censusBoundaryRef
    (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : CensusBoundaryRef cert n 2 heads restClass p) :
    AllErrAtPErr cert n 2 heads restClass p :=
  allErrAtPErr_of_censusBoundaryRef cert n 2 heads restClass p h

/-- **THE COMPOSED EXHIBIT ROUTE (PROVEN):** boundary + exhibit => the
Prep's ErrDichotomy (the small method + the population datum - the
(6,2)-shaped composition, parameterized). -/
theorem errDichotomyPrep_of_boundary_and_exhibit
    (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : CensusBoundaryRef cert n 2 heads restClass p)
    (hex : CensusPairCorrect cert 2 heads restClass) :
    ErrDichotomy cert n heads restClass p :=
  errDichotomyPrep_of_left_and_exhibit cert n heads restClass p
    (allErrAtPErr_rung2_of_censusBoundaryRef cert n heads restClass p h) hex

/-! ### 3. THE VACUITY ROUTE (no cert-correct pair => the Prep's left) -/

/-- **THE VACUITY ROUTE (PROVEN, parameterized):** if NO cert-correct
rung-2 pair exists at the window, the Prep's all-err form (the Eq sign)
holds VACUOUSLY - the quantifier's hypothesis is unsatisfiable. The (8,2)
leg's route; the vacuity datum itself is the in-flight Datum8s2 lane's
owned work-item (named, not claimed here). -/
theorem allErrAtP_of_no_correct
    (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : Not (CensusPairCorrect cert 2 heads restClass)) :
    AllErrAtP cert n heads restClass p := by
  intro g rest hg hrest hF
  exact absurd ⟨g, rest, hg, hrest, hF⟩ h

/-! ### 4. THE SPLIT'S BOUND-STATEMENT SIDE (the consumption shape) -/

/-- **THE BOUND'S CENSUS-PRODUCT HALF (PROVEN):** the corrected bound
statement's inner implication - the scan's forall-form lifts to the census
boundary with NO construction invariants consumed. THE FINDING (the
residual ledger's location): the exact CensusFamilyGenerated invariant
list is NOT load-bearing at the census-product level; its load sits in
the group-scan's own forall-form one level up (the instrument's remaining
mass - named in the ruling). -/
theorem prodDodgeFree_of_scan_universalS_half :
    forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
      (restClass : List Ac0Rich) (p : List Bool),
      CensusFamilyGenerated cert heads ->
      (forall a, List.Mem a cert -> Eq a.length n) ->
      Eq p.length n ->
      Eq (satOfBits p) false ->
      (ProductScanS cert s p heads restClass ->
        ProdDodgeFree cert s p heads restClass) := by
  intro cert _n s heads restClass p _hgen _hunif _hlen _hoff hscan
  exact prodDodgeFree_of_productScanS cert s p heads restClass hscan

end B5Q

/- The axiom audit (the discipline: every new theorem audited).
   EXPECTED: all at the certified norm [propext, Classical.choice,
   Quot.sound] or less (Classical enters only via the imported
   errDichotomyS-free bridges' absurd/classical-free routes - verify per
   theorem). NO sorryAx. -/

#print axioms B5Q.errDichotomyPrep_of_left_and_exhibit
#print axioms B5Q.allErrAtPErr_rung2_of_censusBoundaryRef
#print axioms B5Q.errDichotomyPrep_of_boundary_and_exhibit
#print axioms B5Q.allErrAtP_of_no_correct
#print axioms B5Q.prodDodgeFree_of_scan_universalS_half
