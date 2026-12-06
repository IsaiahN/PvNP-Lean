import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QUcertPrep
import LeanReceipts.Block5q

/- B5QUcertLarge: the U_CERT split's LARGE BRANCH (the census boundary's
n = 8 side). The WATSON prescription (Runs 718-719): U_CERT splits into
UCert_small (the certified padding descent + the small-n scan method) and
UCert_large (the explicit dodging-pair construction lifted to a forall).
THIS FILE IS THE LARGE BRANCH ONLY.

The parameterized method, stated on the family's own members (Run 719's
validated shape law - NOT on the parameter's magnitude):
- `HasDodgingPairS`: the rung-parameterized dodging-pair form (the Prep's
  `HasDodgingPair` with the rung generalized to the pair's OWN size; the
  s = 2 instance is definitionally the Prep form).
- `FclassDatum`: the emitted (F)-class datum - a listed class of
  cert-correct census pairs, every member firing at the entering point,
  every member inside the window's own census x rest family at its own
  rung. This is the supply-side precondition the explicit construction
  certifies.
- `LargeDodgeDatum`: the dodge-side precondition - a cert-correct
  census-product pair that classifies the entering point as satOfBits p
  (it dodges the err). This is the boundary's failure hypothesis.
- The lifted theorems: the (F)-class datum lifts to the HasDodgingPair
  disjunct (at the pair's own rung); the dodge datum refutes the
  dodge-free datum (`ProdDodgeFree`) at the window; the dichotomy's two
  sides are mutually exclusive at the Prep's s = 2 rung; and a family
  whose members all sit at a rung r != 2 discharges the Prep's
  `AllErrAtP` vacuously (the shape-law discharge).

The window instances landed here: the (8,3) window's emitted (F)-class
(the banked lab pattern's shape: the emitted pairs, cert-correct on
cert8s3 and firing at p8) lifts to `HasDodgingPairS` at rung 3; the
(8,3) dichotomy discharges via the vacuous `AllErrAtP` (the 8s3 rest
class sits at rung 3, so the s = 2 form is empty); and the banked
kernel-checked dodging pair at n = 8 s = 1 lifts through the dodge-side
method. NO P VS NP CLAIM. All models/frames/conjectures are FILTERS.
The kernel is the arbiter. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-! ### 1. THE FIRST-CLASS TERMS (the large branch's own shapes) -/

/-- **THE DODGING-PAIR FORM, RUNG-PARAMETERIZED:** a census-product pair
inside the window's own family, cert-correct at the pair's OWN rung
(`defPairF3 cert s g rest` carries `richSize rest = s`), whose circuit
classifies the entering point as NOT satOfBits p (it errs at p - the
(F)-class witness). The s = 2 instance is definitionally the Prep's
`HasDodgingPair`; the rung is the pair's own, never the parameter's. -/
def HasDodgingPairS (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  Exists (fun g => Exists (fun rest =>
    And (List.Mem g heads)
    (And (List.Mem rest restClass)
    (And (B5F.defPairF3 cert s g rest)
         (Not (Eq (evalRich (B5F.pairCirc g rest) p) (satOfBits p)))))))

/-- **THE ADAPTATION IS CONSERVATIVE:** at the Prep's own s = 2 rung the
parameterized form IS the Prep form (definitional). -/
theorem hasDodgingPairS_2_iff (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) :
    HasDodgingPairS cert n 2 heads restClass p ↔ HasDodgingPair cert n heads restClass p :=
  Iff.rfl

/-- **THE PER-PAIR (F)-DATUM:** the pair is cert-correct on cert and FIRES
at the entering point (evaluates to true there - the banked per-pair
datum's own form, `F8s3_err`'s shape). -/
def FpairOk (cert : List (List Bool)) (p : List Bool)
    (pr : MidRich × Ac0Rich) : Prop :=
  And (forall (a : List Bool), List.Mem a cert ->
        Eq (evalRich (B5F.pairCirc pr.1 pr.2) a) (satOfBits a))
      (Eq (evalRich (B5F.pairCirc pr.1 pr.2) p) true)

/-- **THE EMITTED (F)-CLASS DATUM (the supply-side precondition):** a
listed class of pairs, nonempty, every member carrying the per-pair
(F)-datum, and every member inside the window's own census x rest family
at the family's own rung. Stated on the family's own members - the
census, the rest class, the entering point, the rung the members sit at
- never on the parameter's magnitude. -/
def FclassDatum (cert : List (List Bool)) (s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (pairs : List (MidRich × Ac0Rich)) : Prop :=
  And (Not (Eq pairs []))
  (And (forall (pr : MidRich × Ac0Rich), List.Mem pr pairs -> FpairOk cert p pr)
       (forall (pr : MidRich × Ac0Rich), List.Mem pr pairs ->
         And (List.Mem pr.1 heads)
         (And (List.Mem pr.2 restClass) (Eq (richSize pr.2) s))))

/-- **THE DODGE-SIDE PRECONDITION (the boundary's failure hypothesis):** a
cert-correct census-product pair inside the window's own family, at its
own rung, whose circuit classifies the entering point AS satOfBits p -
it dodges the err (the banked dodging-pair exhibits' own shape,
`dodge6s1_neg`/`dodge8s1_neg`). -/
def LargeDodgeDatum (cert : List (List Bool)) (s : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  Exists (fun g => Exists (fun rest =>
    And (List.Mem g heads)
    (And (List.Mem rest restClass)
    (And (Eq (richSize rest) s)
    (And (B5F.defeats3 cert (B5F.pairCirc g rest))
         (Eq (evalRich (B5F.pairCirc g rest) p) (satOfBits p)))))))

/-! ### 2. THE LIFTED METHOD (the parameterized construction) -/

/-- **THE BEq-TRUE ELIMINATION (the constructive Bool form):** the generic
`beq_iff_eq` audits clean as a constant, but its APPLICATION synthesizes a
classical `LawfulBEq` instance chain (hazard noted: the leak surfaced only
in the per-theorem axiom audit). The Bool-level elimination is banked here
directly from the cases route - axiom-clean. -/
theorem beqTrue_eq {x y : Bool} (h : (x == y) = true) : Eq x y := by
  cases x <;> cases y <;> simp_all

/-- **THE (F)-CLASS LIFT (the explicit construction lifted to a forall):**
the emitted (F)-class datum at ANY window - the family's own census, rest
class, entering point, rung - lifts to the HasDodgingPair disjunct at the
pair's own rung. Constructive: the witness is the datum's own head member;
the firing side and the OFF entering point give the mismatch. -/
theorem hasDodgingPairS_of_fclassDatum
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (pairs : List (MidRich × Ac0Rich))
    (hpoff : Eq (satOfBits p) false)
    (hF : FclassDatum cert s heads restClass p pairs) :
    HasDodgingPairS cert n s heads restClass p := by
  obtain ⟨hne, hok, hfam⟩ := hF
  obtain ⟨pr, hmem⟩ : Exists (fun pr => List.Mem pr pairs) := by
    cases pairs with
    | nil => exact absurd rfl hne
    | cons a t => exact ⟨a, List.Mem.head _⟩
  obtain ⟨hdefeats, hfire⟩ := hok pr hmem
  obtain ⟨hg, hrest, hsize⟩ := hfam pr hmem
  refine ⟨pr.1, pr.2, hg, hrest, ⟨hsize, hdefeats⟩, ?_⟩
  intro heq
  rw [hpoff] at heq
  rw [hfire] at heq
  exact absurd heq (by decide)

/-- **THE DODGE-SIDE METHOD:** a dodging witness on the family's own
members refutes the dodge-free datum (`ProdDodgeFree`) at that window.
Constructive: the witness is applied to the datum's own universal
quantifier. -/
theorem largeDodge_refutes_boundary
    (cert : List (List Bool)) (s : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) (p : List Bool)
    (hD : LargeDodgeDatum cert s heads restClass p) :
    Not (ProdDodgeFree cert s p heads restClass) := by
  obtain ⟨g, rest, hg, hrest, hsize, hcor, hdodge⟩ := hD
  intro hP
  exact hP g rest hg hrest hsize hcor hdodge

/-- **THE DICHOTOMY'S SIDES ARE EXCLUSIVE at the Prep's s = 2 rung:** an
(F)-class witness (a cert-correct pair erring at p) refutes the
all-err form (the same pair is applied to the all-err quantifier). -/
theorem hasDodgingPairS_not_allErr
    (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : HasDodgingPairS cert n 2 heads restClass p) :
    Not (AllErrAtP cert n heads restClass p) := by
  obtain ⟨g, rest, hg, hrest, hF, hne⟩ := h
  intro hA
  exact hne (hA g rest hg hrest hF)

/-- **THE SHAPE-LAW DISCHARGE (vacuous all-err):** a family whose rest
members ALL sit at a rung r != 2 has an EMPTY s = 2 (F)-class, so the
Prep's all-err form holds vacuously - the discharge is carried by the
family's own member-shape, never by the parameter's magnitude. -/
theorem allErrAtP_of_rung_mismatch
    (cert : List (List Bool)) (n r : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) (p : List Bool)
    (hr : forall (rest : Ac0Rich), List.Mem rest restClass -> Eq (richSize rest) r)
    (hne : Ne r 2) :
    AllErrAtP cert n heads restClass p := by
  intro g rest hg hrest hF
  obtain ⟨hsize, _⟩ := hF
  have h3 := hr rest hrest
  rw [h3] at hsize
  exact absurd hsize hne

/-! ### 3. THE (8,3) WINDOW: the explicit construction, kernel-checked -/

/-- **THE (F)-CLASS WITNESS AT (8,3):** the head pair of the banked
emitted (F)-enumeration `F8s3idx` (the lab pattern's shape: the 4-fold OR
of census gates - the head gate plus the triple of rest gates). The
indices are the enumeration's own first entry (14, 43, 200, 218). -/
def fclassHead8s3 : MidRich := atG censusClass8 14

def fclassRest8s3 : Ac0Rich :=
  Ac0Rich.mk [atG censusClass8 43, atG censusClass8 200, atG censusClass8 218]

/-- The census class's length datum (banked): the bounds come free. -/
theorem fclassHead8s3_mem : List.Mem fclassHead8s3 censusClass8 :=
  getD_mem censusClass8 G0 14 (by have := census8_len; omega)

/-- The rest triple sits in the 8s3 rest class (the class's own
flatMap+flatMap+map construction; the indices in range). -/
theorem fclassRest8s3_mem : List.Mem fclassRest8s3 restClass8s3 := by
  have h43 : 43 < censusClass8.length := by have := census8_len; omega
  have h200 : 200 < censusClass8.length := by have := census8_len; omega
  have h218 : 218 < censusClass8.length := by have := census8_len; omega
  unfold fclassRest8s3 restClass8s3
  apply List.mem_flatMap.mpr
  refine ⟨43, List.mem_range.mpr h43, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨200, List.mem_range.mpr h200, ?_⟩
  apply List.mem_map.mpr
  refine ⟨218, List.mem_range.mpr h218, ?_⟩
  rfl

/-- The rest triple's rung: 3 (the family's own member-shape). -/
theorem fclassRest8s3_rung3 : Eq (richSize fclassRest8s3) 3 := rfl

/-- **THE KERNEL-CHECKED PAIR DATUM (the explicit construction):** the
witness pair is cert-correct on all 15 points of cert8s3 AND fires at p8
(the (F)-datum: evalRich p8 = true, while satOfBits p8 = false - the
banked `p8_off`). -/
def fclass8s3_pair_ok : Bool :=
  (cert8s3.all (fun a =>
    evalRich (B5F.pairCirc fclassHead8s3 fclassRest8s3) a == satOfBits a)) &&
  (evalRich (B5F.pairCirc fclassHead8s3 fclassRest8s3) p8 == true)

theorem fclass8s3_pair_ok_true : fclass8s3_pair_ok = true := by decide

/-- The witness pair, listed (the singleton (F)-class). -/
def fclassPairs8s3 : List (MidRich × Ac0Rich) := [(fclassHead8s3, fclassRest8s3)]

/-- **THE (F)-CLASS DATUM AT (8,3):** the singleton emitted class carries
the full supply-side precondition - nonempty, per-pair (F)-datum
(kernel-checked), every member inside the window's own census x rest
family at rung 3. -/
theorem fclassDatum8s3 :
    FclassDatum cert8s3 3 censusClass8 restClass8s3 p8 fclassPairs8s3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold fclassPairs8s3 at h
    exact absurd h (List.cons_ne_nil _ _)
  · intro pr hmem
    cases hmem with
    | head =>
      unfold FpairOk
      refine ⟨?_, ?_⟩
      · intro a ha
        exact beqTrue_eq
          (all_extract (fun a => evalRich (B5F.pairCirc fclassHead8s3 fclassRest8s3) a ==
            satOfBits a) cert8s3 (Bool.and_eq_true_iff.mp fclass8s3_pair_ok_true).1 a ha)
      · exact beqTrue_eq (Bool.and_eq_true_iff.mp fclass8s3_pair_ok_true).2
    | tail b htail => exact absurd htail List.not_mem_nil
  · intro pr hmem
    cases hmem with
    | head => exact ⟨fclassHead8s3_mem, fclassRest8s3_mem, fclassRest8s3_rung3⟩
    | tail b htail => exact absurd htail List.not_mem_nil

/-- **THE (F)-CLASS LIFT AT (8,3):** the kernel-checked construction lifts
to the HasDodgingPair disjunct at the window's own rung 3 (the Prep
form's rung-parameterized honest generalization). -/
theorem hasDodgingPairS8s3 :
    HasDodgingPairS cert8s3 8 3 censusClass8 restClass8s3 p8 :=
  hasDodgingPairS_of_fclassDatum cert8s3 8 3 censusClass8 restClass8s3 p8
    fclassPairs8s3 p8_off fclassDatum8s3

/-! ### 4. THE (8,3) DICHOTOMY (the shape-law discharge) -/

/-- The 8s3 rest class's own member-shape: every member sits at rung 3
(the triple-OR class's construction). -/
theorem restClass8s3_rung3 :
    forall (rest : Ac0Rich), List.Mem rest restClass8s3 -> Eq (richSize rest) 3 := by
  intro rest hmem
  unfold restClass8s3 at hmem
  obtain ⟨i, hi, h1⟩ := List.exists_of_mem_flatMap hmem
  obtain ⟨j, hj, h2⟩ := List.exists_of_mem_flatMap h1
  obtain ⟨k, hk, hrest⟩ := List.mem_map.mp h2
  subst hrest
  rfl

/-- **THE VACUOUS DISCHARGE AT (8,3):** the Prep's all-err form holds
vacuously - the 8s3 rest class sits at rung 3, so the s = 2 (F)-class is
empty (the shape-law discharge; the family's own member-shape carries
it, never the parameter's magnitude). -/
theorem allErrAtP8s3 : AllErrAtP cert8s3 8 censusClass8 restClass8s3 p8 :=
  allErrAtP_of_rung_mismatch cert8s3 8 3 censusClass8 restClass8s3 p8
    restClass8s3_rung3 (by decide)

/-- **THE (8,3) DICHOTOMY, DISCHARGED** (the left side; the right side is
refuted at the s = 2 rung below - the dichotomy's sides are exclusive). -/
theorem errDichotomy8s3 :
    ErrDichotomy cert8s3 8 censusClass8 restClass8s3 p8 :=
  Or.inl allErrAtP8s3

/-- **THE s = 2 DODGING-PAIR FORM IS REFUTED AT (8,3):** the rung-2 form
needs a rung-2 rest in the 8s3 class - there are none (the family's own
member-shape refutes it). -/
theorem hasDodgingPairS2_8s3_false :
    Not (HasDodgingPairS cert8s3 8 2 censusClass8 restClass8s3 p8) := by
  rintro ⟨g, rest, hg, hrest, hF, hne⟩
  obtain ⟨hsize, _⟩ := hF
  have h3 := restClass8s3_rung3 rest hrest
  rw [h3] at hsize
  exact absurd hsize (by decide)

/-- **THE U_CERT BOUNDED FORM's n = 8 HALF:** the two (8,2)/(8,3)
dichotomy instances disjoin - the (8,3) instance is discharged (above),
so the half holds regardless of the (8,2) instance's status. -/
theorem ucertLargeHalf :
    Or (ErrDichotomy cert8s2 8 censusClass8 restClass8s2 p8)
       (ErrDichotomy cert8s3 8 censusClass8 restClass8s3 p8) :=
  Or.inr errDichotomy8s3

/-! ### 5. THE (8,1) RUNG: the banked kernel-checked dodging pair, lifted -/

/-- The singleton family carrying the banked n = 8 s = 1 dodging pair
(the family's own members: the pair's own head and rest). -/
def dodgeFam8s1_heads : List MidRich := [dodge8s1_head]

def dodgeFam8s1_rests : List Ac0Rich := [Ac0Rich.mk [dodge8s1_rest]]

/-- **THE DODGE-SIDE DATUM AT (8,1):** the banked kernel-checked dodging
pair's Bool datum (`dodge8s1_check_true`: cert-correct on cert8s1 AND
classifying p8s1 as satOfBits p8s1 - it dodges the err), stated on the
pair's own singleton family at the pair's own rung 1. The derivation is
the constructive re-route: the banked `dodge8s1_neg`'s own proof leans on
`beq_iff_eq.mp`'s classical instance chain, so the same kernel-checked
Bool is re-derived here through the axiom-clean `beqTrue_eq`. -/
theorem largeDodge8s1 :
    LargeDodgeDatum cert8s1 1 dodgeFam8s1_heads dodgeFam8s1_rests p8s1 := by
  refine ⟨dodge8s1_head, Ac0Rich.mk [dodge8s1_rest],
    List.Mem.head _, List.Mem.head _, rfl, ?_, ?_⟩
  · intro a ha
    exact beqTrue_eq
      (all_extract (fun a => evalRich (B5F.pairCirc dodge8s1_head
        (Ac0Rich.mk [dodge8s1_rest])) a == satOfBits a) cert8s1
        (Bool.and_eq_true_iff.mp dodge8s1_check_true).1 a ha)
  · exact beqTrue_eq (Bool.and_eq_true_iff.mp dodge8s1_check_true).2

/-- **THE (8,1) BOUNDARY REFUTED (the dodge-side method's consumption):**
the dodge-free datum fails on the dodging pair's own family - the
kernel-checked witness is applied to the datum's universal quantifier.
Constructive; no classical step. -/
theorem boundary8s1_fam_refuted :
    Not (ProdDodgeFree cert8s1 1 p8s1 dodgeFam8s1_heads dodgeFam8s1_rests) :=
  largeDodge_refutes_boundary cert8s1 1 dodgeFam8s1_heads dodgeFam8s1_rests p8s1
    largeDodge8s1

end B5Q
