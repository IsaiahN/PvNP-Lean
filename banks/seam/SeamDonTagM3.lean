import LeanReceipts.SeamDonTagM2
import Mathlib.Tactic

/-!
# SeamDonTagM3 - Run 1082's M3 PROOF PASS: THE STATUS LEMMA

THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12): the
routing rows below hand the named gap / mint / decision to "Isaiah" (the
person-name); each reads as handed to THE GROUND MAINTAINER (the office) -
roles bind to offices, not people (the relationship-relative law; the
occupant's operation delegated to the loop, Run 1055/1336). No identifier,
theorem or type changed by this row. Nothing here is, or supports, a
P-versus-NP claim. P VS NP: OPEN.

Fired per Run 1082's row SEAM-M3 under the standing delegation (the uniform
programme's M3 proof pass, the family order M1 then M2 then M3; M1 landed
Run 1082's pass, M2 landed Run 1099/1100's pass). THE STATUS LEMMA: the ODD
tag's donation status (the flipped re-parse's satisfiability and
non-tautology, the two status bits the certificate consumes) is DERIVABLE
across the toy's SUB-PARSE CLASSES from the LANDED status machinery:
satF_swapV (landed :748), evalF_tower_parity (landed :759),
satF_neg_of_false (landed :703), tableEq_neg_neg (landed :726), and the
idempotence lemmas (landed :715-722). NOTHING re-proved; NO NEW Mathlib
proof content; the certified norm (no sorry/admit/native_decide).

THE STATUS PAIR AND THE ENGINES (the module's one definitional mint, the
same class of move as Run 1082's DonTag mint, flagged for Isaiah):
 - `Contingent f` = the two status bits (satF f = true AND satF (neg f) =
   true): exactly what DonOdd consumes through one negation (the not-root
   adds one negation: the flipped not-span's acceptance is the child
   re-parse's non-tautology bit, and its status conjunct is the child
   re-parse's SAT bit through the double-negation collapse).
 - `donodd_va_landing / donodd_vb_landing` (the var-atom normal-form
   landing), `donodd_neg_landing` (the negation-of-contingent landing):
   the two landed-in-normal-form schemas; the composite
   `donodd_landing_schema` is M3's headline: acceptance AND the odd tag
   both derived from the class's parse certificate plus Contingent.
 - `donodd_neg_equiv_fls_refuted` (the tautology refutation engine: the
   flipped re-parse is a negation of a form table-equal to F: the status
   conjunct dies through tableEq_neg_neg + satF fls = false),
   `donodd_fls_refuted` (the UNSAT refutation engine: the flipped re-parse
   is F: the acceptance conjunct dies), `doneven_not_of_lt` (the exact-fit
   refutation engine: the re-parse consumed k < the span).

THE PER-CLASS STATUS TABLE (each entry a landed theorem; the classes are
the toy's sub-parse classes over the accepted carriers, the quantifier the
strengthened induction runs over, per Run 1082's loop 1):
 - VAR class (01-headed, parse va/vb at 3): the twin flip (U2s's class) at
   2: ODD derived POSITIVE for every tail (the twin's status composed from
   va's via satF_swapV); EVEN derived positive at the 3-bit exact fit and
   negative for every nonempty tail (the exact-fit table).
 - F-LEAF class (00-headed, parse fls at 2):
   - position 1 (the var-coalesce INTO the var class): ODD derived
     POSITIVE for every tail; EVEN positive at 3 bits, negative beyond.
   - position 0, var branch (the span 00 01..., the U8-class engine): the
     flipped re-parse is a NEGATED var atom: ODD derived POSITIVE through
     the double-negation collapse (tableEq_neg_neg + the var statuses);
     EVEN positive at the 5-bit exact fit, negative beyond.
   - position 0, F branch (the span 00 00...): the flipped re-parse is
     neg fls: A TAUTOLOGY: ODD derived NEGATIVE for EVERY tail (the
     tautology trap, `fleaflip0_trap`: LOCALIZED falsifier); EVEN positive
     only at the 4-bit exact fit 0000 (the Run 1100 counterinstance's
     positive half), negative beyond.
 - U4 class (the not-over-var span 1001..., the child's var bit flipped
   into F): ODD derived NEGATIVE for every tail (`u4_flip3_odd_refuted`:
   the tautology trap, LOCALIZED: Run 1082's loop-2 line "a flip that
   turns a child into neg-F kills a not-parent").
 - CONJ class (110-headed): the head's first-bit flip at 0 re-parses to a
   var atom: ODD POSITIVE (the donodd_u6_head instance at b = false); the
   second bit's flip at 1 BRANCHES on the child's head: the 00-headed
   child drops the re-parse to neg fls: ODD NEGATIVE for every tail
   (`u10_flip1_odd_refuted`: the tautology trap, LOCALIZED); the
   01-headed child re-parses to a negated var atom: ODD POSITIVE
   (`donodd_u10_flip1_var`, through the not-landing).
 - NOT class (10-headed): the class ENGINE `donodd_not_class`: the child's
   odd certificate at 2 + j is DERIVED from the flipped child's re-parse
   being CONTINGENT (both status bits), composed from M2's landed
   flip decomposition + parseLen_commit_neg + tableEq_neg_neg; the child
   re-parse F kills the certificate's acceptance
   (`not_child_f_flip_refuted`, M2's banked routing kill, re-derived as a
   M3 refutation); through TWO negations the same two status bits land the
   odd tag (`donodd_not2_of_contingent`, the tower-even parity, composed
   with `contingent_neg` and the banked tableEq_neg + tableEq_neg_neg).
 - DISJ class (111-headed): the head's first-bit flip at 0 re-parses the
   span to a var atom: ODD derived POSITIVE (`donodd_u6_head`, the var
   landing; the conj head is its b = false instance).
 - TOWER: the tower-parity compositions `satF_tower_even` and
   `satF_tower_odd` (composed from the landed evalF_tower_parity: the even
   tower is the identity on satF, the odd tower is the negation's status).
 - IDEMPOTENCE: `contingent_conj_self` and `contingent_disj_self`: the
   self-compositions preserve the status pair (composed from
   tableEq_conj_self / tableEq_disj_self + satF_of_tableEq): the
   idempotence lemmas' landing as status lemmas.

RUN 1100'S TWO DONATION-BOOKKEEPING CONDITIONS, DERIVABLE PER CLASS:
 - the odd-onto-even landing needs the flipped re-parse EXACT FIT
   (k' = w.length): the per-class exact-fit table supplies it (positives:
   doneven_var_twin, doneven_fleaf_var, doneven_fleaf_negf,
   doneven_fleaf_negvar; negatives: doneven_not_of_lt instantiated per
   class); necessity banked at M2 (seamZ_m2_not_parent_even). The
   end-to-end composition `swap_odd_even_fleaf_negvar` fires the swap for
   the F-leaf var branch from M3's table alone.
 - the even-onto-odd landing needs the flipped re-parse NON-TAUTOLOGY:
   the per-class Contingent derivations supply it; the end-to-end
   composition `swap_even_odd_var_twin` fires the swap for the var class
   from M3's Contingent derivation alone (composed over M2's LANDED
   donSwap_even_odd). Necessity banked at M2 (swapEvenOdd_counter), with
   the counterinstance's class-shape derived here
   (`not_contingent_negfls`: the neg-F re-parse is NOT contingent).

THE SEAMZ EXTENSION (the kernel-verified frontier, Run 1099/1100's
findings matched): odd at 0 re-derived through the vb landing;
even-at-0 refuted through the exact-fit engine (3 < 9); odd-at-1 refuted
through the IDEMPOTENCE composition (conj F F ~= F: the tautology trap at
the frontier); the shift witness's status composed through the idempotence
route; M2's parent landings re-derived through the not-class engine and
the exact-fit engine. The per-class status table covers the frontier's
four entries; nothing at the frontier escapes it.

THE HONEST RESIDUE (what M3 does NOT cover): M4 (the induction assembly
over the sub-parses of accepted carriers) and the window tag-decide; M5
(the shift family's six-configuration enumeration, the campaign
remainder); the DISJ class's INTERNAL child-donation status (whether
disj f g is a non-tautology is a witness-assignment question NOT derivable
from the children's status pairs alone: the or-step does not consume it,
U6 at 0 serves, but M4's routing must not ask for it); the deep recursions
(the F-leaf's var-branch tails and the conj/disj children's deeper
shapes recurse into the not/conj/disj classes: their general status is
the parity recursion, not enumerated here); the k-tower general form beyond the two-step
instance. Nothing here discharges the SeamObligation; M3 converts only
the status lemma's piece of its content from definition to theorem.
NO P=NP OR P!=NP CLAIM of any kind here or downstream; the filters remain
filters. No TETHER_VPVNP_TRANSFER_RECORD.md stamp (the main session
stamps). Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace SeamCov

/-! ### §0 THE STATUS PAIR (the one definitional mint, flagged) -/

/-- **THE STATUS PAIR** (the M3 mint, flagged for Isaiah like Run 1082's
DonTag mint): the two status bits the odd certificate consumes through one
negation - the re-parse is SAT and NOT a tautology. The not-class engine
reads exactly this pair off the flipped child's re-parse; the var atoms
are the canonical contingent forms. -/
def Contingent (f : Form) : Prop :=
  satF f = true ∧ satF (Form.neg f) = true

/-- The var atom va is contingent (both status bits compute). -/
theorem contingent_va : Contingent Form.va := ⟨rfl, rfl⟩

/-- The var atom vb is contingent: its status composed from va's via the
LANDED satF_swapV (the var interchange: the SAT quantifier is
renaming-invariant), not re-computed. -/
theorem contingent_vb : Contingent Form.vb := by
  have h := satF_swapV (Form.neg Form.va)
  rw [show swapV (Form.neg Form.va) = Form.neg Form.vb from rfl] at h
  exact ⟨rfl, by rw [h]; rfl⟩

/-- Contingence through one negation (the tower's odd step): the negated
form's SAT bit is the body's non-tautology bit and vice versa, composed
from the LANDED tableEq_neg_neg. -/
theorem contingent_neg {g : Form} (hc : Contingent g) : Contingent (Form.neg g) :=
  ⟨hc.2, by rw [satF_of_tableEq (tableEq_neg_neg g)]; exact hc.1⟩

/-! ### §1 THE LANDING SCHEMAS AND THE REFUTATION ENGINES -/

/-- The var-atom normal-form landing: a flip whose re-parse is the va atom
lands the odd certificate (the var statuses supply both bits). -/
theorem donodd_va_landing (s : List Bool) (p : Nat) (hp : p < s.length)
    (hacc : satOfBits (flipAt s p) = true)
    (h : parseLen (flipAt s p) = some (Form.va, 3)) : DonOdd s p :=
  ⟨hp, hacc, Form.va, 3, h, rfl⟩

/-- The var-atom normal-form landing, vb side: the twin's status composed
from va's via satF_swapV (through contingent_vb), not re-computed. -/
theorem donodd_vb_landing (s : List Bool) (p : Nat) (hp : p < s.length)
    (hacc : satOfBits (flipAt s p) = true)
    (h : parseLen (flipAt s p) = some (Form.vb, 3)) : DonOdd s p :=
  ⟨hp, hacc, Form.vb, 3, h, contingent_vb.2⟩

/-- **THE NOT-LANDING (the parity swap's status engine)**: a flip whose
re-parse is a NEGATION of a contingent form lands the odd certificate:
the acceptance conjunct is the body's non-tautology bit and the status
conjunct is the body's SAT bit through the LANDED double-negation
collapse. -/
theorem donodd_neg_landing (s : List Bool) (p : Nat) (g : Form) (k : Nat)
    (hp : p < s.length) (hacc : satOfBits (flipAt s p) = true)
    (h : parseLen (flipAt s p) = some (Form.neg g, k))
    (hc : Contingent g) : DonOdd s p := by
  refine ⟨hp, hacc, Form.neg g, k, h, ?_⟩
  rw [satF_of_tableEq (tableEq_neg_neg g)]
  exact hc.1

/-- **M3'S HEADLINE (the status lemma's consumable form)**: from the
class's parse certificate for the flipped re-parse plus the class's
Contingent derivation, BOTH the flipped parent's acceptance and the odd
tag are derived. The form M4's bookkeeping consumes. -/
theorem donodd_landing_schema (s : List Bool) (p : Nat) (g : Form) (k : Nat)
    (hp : p < s.length) (h : parseLen (flipAt s p) = some (Form.neg g, k))
    (hc : Contingent g) : satOfBits (flipAt s p) = true ∧ DonOdd s p := by
  have hacc : satOfBits (flipAt s p) = true := by
    have heq := satOfBits_eq_satF (flipAt s p) (Form.neg g) k h
    rw [heq, hc.2]
  exact ⟨hacc, donodd_neg_landing s p g k hp hacc h hc⟩

/-- **THE TAUTOLOGY REFUTATION ENGINE (the falsifier's general form)**: a
flip whose re-parse is a negation of a form table-equal to F (a
tautology) refutes the odd certificate: the status conjunct dies through
the LANDED double-negation collapse and satF fls = false. LOCALIZABLE:
every per-class trap below is an instance. -/
theorem donodd_neg_equiv_fls_refuted (s : List Bool) (p : Nat) (g : Form) (k : Nat)
    (h : parseLen (flipAt s p) = some (Form.neg g, k))
    (he : tableEq g Form.fls) : ¬ DonOdd s p := by
  intro hdon
  obtain ⟨-, -, f', k', hp, hs⟩ := hdon
  rw [h] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  rw [satF_of_tableEq (tableEq_neg_neg g), satF_of_tableEq he] at hs
  have hf : satF Form.fls = false := by rfl
  rw [hf] at hs
  exact Bool.noConfusion hs

/-- **THE UNSAT REFUTATION ENGINE**: a flip whose re-parse is F refutes
the odd certificate through its ACCEPTANCE conjunct (the flip is not
accepted): M2's banked routing kill, stated as a general engine. -/
theorem donodd_fls_refuted (s : List Bool) (p : Nat) (k : Nat)
    (h : parseLen (flipAt s p) = some (Form.fls, k)) : ¬ DonOdd s p := by
  intro hdon
  obtain ⟨-, h2, f', k', hp, -⟩ := hdon
  rw [h] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have heq : satOfBits (flipAt s p) = satF Form.fls :=
    satOfBits_eq_satF (flipAt s p) Form.fls k h
  rw [heq] at h2
  have hf : satF Form.fls = false := by rfl
  rw [hf] at h2
  exact Bool.noConfusion h2

/-- **THE EXACT-FIT REFUTATION ENGINE** (Run 1100's condition (a)'s
negative half): a flip whose re-parse consumed k strictly less than the
span refutes the even certificate: the exact-fit conjunct needs
k = (flipAt s p).length = s.length. -/
theorem doneven_not_of_lt (s : List Bool) (p : Nat) (f' : Form) (k : Nat)
    (h : parseLen (flipAt s p) = some (f', k)) (hk : k < s.length) :
    ¬ DonEven s p := by
  intro hdon
  obtain ⟨-, -, ⟨f'', hp, -⟩⟩ := hdon
  rw [h] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, hke⟩ := hp
  rw [flipAt_length] at hke
  omega

/-! ### §2 THE PER-CLASS DERIVATIONS -/

/-! #### §2.1 The VAR class (01-headed, parse va/vb at 3) -/

/-- The twin flip's parse certificate: the flipped re-parse is the twin
var atom at 3 (the class's parse derivation). -/
theorem var_twin_parse (b : Bool) (r : List Bool) :
    parseLen (flipAt ([false, true, b] ++ r) 2)
      = some (if b then Form.va else Form.vb, 3) := by
  cases b <;> rfl

/-- **VAR CLASS, ODD, POSITIVE**: the twin flip (U2s's class) donates odd
for every tail: the twin's status composed from va's via satF_swapV. -/
theorem donodd_var_twin (b : Bool) (r : List Bool) :
    DonOdd ([false, true, b] ++ r) 2 := by
  have hlen : ([false, true, b] ++ r).length = 3 + r.length := by
    rw [List.length_append]; rfl
  have hflip : flipAt ([false, true, b] ++ r) 2 = [false, true, !b] ++ r := by
    cases b <;> rfl
  cases b with
  | false =>
      refine donodd_vb_landing _ 2 (by have := hlen; omega) ?_ ?_
      · rw [hflip]; rfl
      · rw [hflip]; rfl
  | true =>
      refine donodd_va_landing _ 2 (by have := hlen; omega) ?_ ?_
      · rw [hflip]; rfl
      · rw [hflip]; rfl

/-- **VAR CLASS, EVEN, POSITIVE**: the twin's exact fit at the 3-bit span. -/
theorem doneven_var_twin (b : Bool) : DonEven [false, true, b] 2 := by
  cases b with
  | false => exact ⟨by decide, rfl, ⟨Form.vb, rfl, rfl⟩⟩
  | true  => exact ⟨by decide, rfl, ⟨Form.va, rfl, rfl⟩⟩

/-- **VAR CLASS, EVEN, NEGATIVE**: the twin's re-parse consumes 3, so the
exact fit fails for every nonempty tail (the exact-fit table's negative,
through the general engine). -/
theorem donodd_var_twin_not_even (b : Bool) (r : List Bool) (hr : r ≠ []) :
    ¬ DonEven ([false, true, b] ++ r) 2 := by
  have hflip : flipAt ([false, true, b] ++ r) 2 = [false, true, !b] ++ r := by
    cases b <;> rfl
  rcases r with _ | ⟨a, r'⟩
  · exact absurd rfl hr
  · intro h
    cases b with
    | false =>
        exact doneven_not_of_lt _ 2 Form.vb 3 (by rw [hflip]; rfl)
          (by simp only [List.length_append, List.length_cons, List.nil_append]; omega) h
    | true =>
        exact doneven_not_of_lt _ 2 Form.va 3 (by rw [hflip]; rfl)
          (by simp only [List.length_append, List.length_cons, List.nil_append]; omega) h

/-! #### §2.2 The F-LEAF class (00-headed, parse fls at 2) -/

/-- **F-LEAF CLASS, POSITION 1, ODD, POSITIVE**: the second bit's flip
re-parses the span to a var atom (the var-coalesce INTO the var class):
the var landing supplies the certificate for every tail. -/
theorem donodd_fleaf_var (b : Bool) (r : List Bool) :
    DonOdd ([false, false, b] ++ r) 1 := by
  have hlen : ([false, false, b] ++ r).length = 3 + r.length := by
    rw [List.length_append]; rfl
  have hflip : flipAt ([false, false, b] ++ r) 1 = [false, true, b] ++ r := by
    cases b <;> rfl
  cases b with
  | false =>
      refine donodd_va_landing _ 1 (by have := hlen; omega) ?_ ?_
      · rw [hflip]; rfl
      · rw [hflip]; rfl
  | true =>
      refine donodd_vb_landing _ 1 (by have := hlen; omega) ?_ ?_
      · rw [hflip]; rfl
      · rw [hflip]; rfl

/-- **F-LEAF CLASS, POSITION 1, EVEN, POSITIVE**: the var-coalesce's exact
fit at the 3-bit span. -/
theorem doneven_fleaf_var (b : Bool) : DonEven [false, false, b] 1 := by
  cases b with
  | false => exact ⟨by decide, rfl, ⟨Form.va, rfl, rfl⟩⟩
  | true  => exact ⟨by decide, rfl, ⟨Form.vb, rfl, rfl⟩⟩

/-- **F-LEAF CLASS, POSITION 1, EVEN, NEGATIVE**: the var-coalesce's
re-parse consumes 3: the exact fit fails for every nonempty tail. -/
theorem doneven_fleaf_var_not (b : Bool) (r : List Bool) (hr : r ≠ []) :
    ¬ DonEven ([false, false, b] ++ r) 1 := by
  have hflip : flipAt ([false, false, b] ++ r) 1 = [false, true, b] ++ r := by
    cases b <;> rfl
  rcases r with _ | ⟨a, r'⟩
  · exact absurd rfl hr
  · intro h
    cases b with
    | false =>
        exact doneven_not_of_lt _ 1 Form.va 3 (by rw [hflip]; rfl)
          (by simp only [List.length_append, List.length_cons, List.nil_append]; omega) h
    | true =>
        exact doneven_not_of_lt _ 1 Form.vb 3 (by rw [hflip]; rfl)
          (by simp only [List.length_append, List.length_cons, List.nil_append]; omega) h

/-- The F-leaf var branch's parse certificate (the span 00 01...: the
U8-class engine): the first bit's flip re-parses the span to a NEGATED
var atom at 5. -/
theorem fleaf_negvar_flip_parse (x : Bool) (r : List Bool) :
    parseLen (flipAt ([false, false, false, true, x] ++ r) 0)
      = some (if x then Form.neg Form.vb else Form.neg Form.va, 5) := by
  have hflip : flipAt ([false, false, false, true, x] ++ r) 0
      = [true, false, false, true, x] ++ r := by cases x <;> rfl
  rw [hflip]
  cases x <;> rfl

/-- **F-LEAF CLASS, POSITION 0, VAR BRANCH, ODD, POSITIVE**: the flip
re-parses to a negated var atom: the status composed through the LANDED
double-negation collapse plus the var statuses (the U8-class engine). -/
theorem donodd_fleaf_negvar (x : Bool) (r : List Bool) :
    DonOdd ([false, false, false, true, x] ++ r) 0 := by
  have hlen : ([false, false, false, true, x] ++ r).length = 5 + r.length := by
    rw [List.length_append]; rfl
  have hflip : flipAt ([false, false, false, true, x] ++ r) 0
      = [true, false, false, true, x] ++ r := by cases x <;> rfl
  cases x with
  | false =>
      refine donodd_neg_landing _ 0 Form.va 5 (by have := hlen; omega) ?_ ?_ contingent_va
      · rw [hflip]; rfl
      · rw [hflip]; rfl
  | true =>
      refine donodd_neg_landing _ 0 Form.vb 5 (by have := hlen; omega) ?_ ?_ contingent_vb
      · rw [hflip]; rfl
      · rw [hflip]; rfl

/-- **F-LEAF CLASS, POSITION 0, VAR BRANCH, EVEN, POSITIVE**: the negated
var's exact fit at the 5-bit span. -/
theorem doneven_fleaf_negvar (x : Bool) :
    DonEven [false, false, false, true, x] 0 := by
  cases x with
  | false => exact ⟨by decide, rfl, ⟨Form.neg Form.va, rfl, rfl⟩⟩
  | true  => exact ⟨by decide, rfl, ⟨Form.neg Form.vb, rfl, rfl⟩⟩

/-- **F-LEAF CLASS, POSITION 0, VAR BRANCH, EVEN, NEGATIVE**: the negated
var's re-parse consumes 5: the exact fit fails for every nonempty tail. -/
theorem doneven_fleaf_negvar_not (x : Bool) (r : List Bool) (hr : r ≠ []) :
    ¬ DonEven ([false, false, false, true, x] ++ r) 0 := by
  have hflip : flipAt ([false, false, false, true, x] ++ r) 0
      = [true, false, false, true, x] ++ r := by cases x <;> rfl
  rcases r with _ | ⟨a, r'⟩
  · exact absurd rfl hr
  · intro h
    cases x with
    | false =>
        exact doneven_not_of_lt _ 0 (Form.neg Form.va) 5 (by rw [hflip]; rfl)
          (by simp only [List.length_append, List.length_cons, List.nil_append]; omega) h
    | true =>
        exact doneven_not_of_lt _ 0 (Form.neg Form.vb) 5 (by rw [hflip]; rfl)
          (by simp only [List.length_append, List.length_cons, List.nil_append]; omega) h

/-- The F-leaf F branch's parse certificate (the span 00 00...): the
first bit's flip re-parses the span to neg fls at 4, for EVERY tail. -/
theorem fleaf_negf_flip_parse (r : List Bool) :
    parseLen (flipAt ([false, false, false, false] ++ r) 0)
      = some (Form.neg Form.fls, 4) := by
  have hflip : flipAt ([false, false, false, false] ++ r) 0
      = ([true, false] : List Bool) ++ [false, false] ++ r := rfl
  rw [hflip]
  exact parseLen_commit_neg ([false, false] ++ r) Form.fls 2 (parseLen_commit_fls r)

/-- **F-LEAF CLASS, POSITION 0, F BRANCH, ODD, NEGATIVE (THE TAUTOLOGY
TRAP, LOCALIZED)**: the flipped re-parse neg fls is a TAUTOLOGY: the odd
certificate's status conjunct dies for EVERY tail, through the LANDED
double-negation collapse and satF fls = false. The falsifier's class
shape: the span 0000-headed with the flip at the head's first bit. -/
theorem fleaflip0_trap (r : List Bool) :
    ¬ DonOdd ([false, false, false, false] ++ r) 0 :=
  donodd_neg_equiv_fls_refuted _ 0 Form.fls 4 (fleaf_negf_flip_parse r)
    (tableEq_refl Form.fls)

/-- **F-LEAF CLASS, POSITION 0, F BRANCH, EVEN, POSITIVE**: the 4-bit
exact fit 0000 (the Run 1100 counterinstance's positive half, re-derived
through the LANDED satF_neg_of_false: the not-of-UNSAT engine). -/
theorem doneven_fleaf_negf : DonEven [false, false, false, false] 0 := by
  refine ⟨by decide, rfl, ⟨Form.neg Form.fls, rfl, ?_⟩⟩
  exact satF_neg_of_false (by rfl)

/-- **F-LEAF CLASS, POSITION 0, F BRANCH, EVEN, NEGATIVE**: the neg-F
re-parse consumes 4: the exact fit fails for every nonempty tail. -/
theorem doneven_fleaf_negf_not (r : List Bool) (hr : r ≠ []) :
    ¬ DonEven ([false, false, false, false] ++ r) 0 := by
  rcases r with _ | ⟨a, r'⟩
  · exact absurd rfl hr
  · intro h
    obtain ⟨-, -, ⟨f', hp, -⟩⟩ := h
    rw [fleaf_negf_flip_parse (a :: r')] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, hke⟩ := hp
    rw [flipAt_length, List.length_append] at hke
    simp only [List.length_cons, List.nil_append] at hke
    omega

/-! #### §2.3 The U4 class (the not-over-var span 1001..., LOCALIZED
falsifier) -/

/-- The U4 class's parse certificate: the var's bit flipped into F drops
the re-parse to neg fls at 4, for EVERY tail. -/
theorem u4_flip3_flip_parse (r : List Bool) :
    parseLen (flipAt ([true, false, false, true] ++ r) 3)
      = some (Form.neg Form.fls, 4) := by
  have hflip : flipAt ([true, false, false, true] ++ r) 3
      = ([true, false] : List Bool) ++ [false, false] ++ r := rfl
  rw [hflip]
  exact parseLen_commit_neg ([false, false] ++ r) Form.fls 2 (parseLen_commit_fls r)

/-- **U4 CLASS, ODD, NEGATIVE (THE TAUTOLOGY TRAP, LOCALIZED)**: the var
bit's flip turns the child into F: the re-parse neg fls is a tautology:
the odd certificate's status conjunct dies for EVERY tail. This is Run
1082's loop-2 line ("a flip that turns a child into neg-F kills a
not-parent"), landed as a per-class refutation. -/
theorem u4_flip3_odd_refuted (r : List Bool) :
    ¬ DonOdd ([true, false, false, true] ++ r) 3 :=
  donodd_neg_equiv_fls_refuted _ 3 Form.fls 4 (u4_flip3_flip_parse r)
    (tableEq_refl Form.fls)

/-! #### §2.4 The NOT class (10-headed): the class engine -/

/-- **NOT CLASS, THE ENGINE**: the not-span's odd certificate at 2 + j is
DERIVED from the flipped child's re-parse being CONTINGENT (both status
bits): the acceptance conjunct is the body's non-tautology bit and the
status conjunct the body's SAT bit, composed from M2's LANDED flip
decomposition + parseLen_commit_neg + the LANDED double-negation
collapse (via donodd_neg_landing). THE PARITY SWAP'S STATUS SIDE: the
child's even donation (whose status conjunct IS the body's SAT bit) plus
the non-tautology condition lands the parent's odd tag per class. -/
theorem donodd_not_class (w0 rest : List Bool) (j : Nat) (f0' : Form) (k0' : Nat)
    (hj : j < w0.length)
    (h' : parseLen (flipAt w0 j) = some (f0', k0'))
    (hc : Contingent f0') :
    DonOdd (([true, false] : List Bool) ++ w0 ++ rest) (2 + j) := by
  have hlen : (([true, false] : List Bool) ++ w0 ++ rest).length
      = 2 + w0.length + rest.length := by
    rw [List.length_append, List.length_append]; rfl
  have hflip := flipAt_10_split w0 rest j hj
  have hprs : parseLen (flipAt w0 j ++ rest) = some (f0', k0') :=
    parseLen_append (flipAt w0 j) f0' k0' h' rest
  have hp : parseLen (([true, false] : List Bool) ++ flipAt w0 j ++ rest)
      = some (Form.neg f0', k0' + 2) :=
    parseLen_commit_neg (flipAt w0 j ++ rest) f0' k0' hprs
  have hacc : satOfBits (flipAt (([true, false] : List Bool) ++ w0 ++ rest) (2 + j))
      = true := by
    rw [hflip]
    have heq := satOfBits_eq_satF (([true, false] : List Bool) ++ flipAt w0 j ++ rest)
      (Form.neg f0') (k0' + 2) hp
    rw [heq, hc.2]
  exact donodd_neg_landing _ (2 + j) f0' (k0' + 2)
    (by have := hj; have := hlen; omega) hacc (by rw [hflip]; exact hp) hc

/-- **NOT CLASS, THE CHILD-F KILL (LOCALIZED)**: the child's first bit
flipped into an F-headed re-parse: the flipped re-parse is F: the odd
certificate's ACCEPTANCE conjunct dies for every tail (M2's banked
routing kill, re-derived through the general UNSAT engine). -/
theorem not_child_f_flip_refuted (r : List Bool) :
    ¬ DonOdd ([true, false] ++ r) 0 := by
  have hflip : flipAt ([true, false] ++ r) 0 = [false, false] ++ r := rfl
  have hp : parseLen (flipAt ([true, false] ++ r) 0) = some (Form.fls, 2) := by
    rw [hflip]; exact parseLen_commit_fls r
  exact donodd_fls_refuted _ 0 2 hp

/-- **NOT CLASS, THROUGH TWO NEGATIONS (the tower-even parity)**: the
double-not span's odd certificate at 4 + j is DERIVED from the same two
status bits (the child's contingent re-parse): the parity is EVEN, the
tower-even composition, via contingent_neg and the LANDED
tableEq_neg + tableEq_neg_neg chain. -/
theorem donodd_not2_of_contingent (w0 : List Bool) (j : Nat) (f0' : Form) (k0' : Nat)
    (hj : j < w0.length)
    (h' : parseLen (flipAt w0 j) = some (f0', k0'))
    (hc : Contingent f0') :
    DonOdd (([true, false, true, false] : List Bool) ++ w0) (4 + j) := by
  have hlen : (([true, false, true, false] : List Bool) ++ w0).length
      = 4 + w0.length := by
    rw [List.length_append]; rfl
  have hflip : flipAt (([true, false, true, false] : List Bool) ++ w0) (4 + j)
      = ([true, false, true, false] : List Bool) ++ flipAt w0 j := by
    have h := flipAt_append_ge ([true, false, true, false] : List Bool) w0 j
    rw [show List.length ([true, false, true, false] : List Bool) + j = 4 + j from rfl] at h
    exact h
  have hinner : parseLen (([true, false] : List Bool) ++ flipAt w0 j)
      = some (Form.neg f0', k0' + 2) :=
    parseLen_commit_neg (flipAt w0 j) f0' k0' h'
  have hprs : parseLen (([true, false, true, false] : List Bool) ++ flipAt w0 j)
      = some (Form.neg (Form.neg f0'), k0' + 4) :=
    parseLen_commit_neg (([true, false] : List Bool) ++ flipAt w0 j)
      (Form.neg f0') (k0' + 2) hinner
  have hacc : satOfBits (flipAt (([true, false, true, false] : List Bool) ++ w0) (4 + j))
      = true := by
    rw [hflip]
    have heq := satOfBits_eq_satF (([true, false, true, false] : List Bool)
      ++ flipAt w0 j) (Form.neg (Form.neg f0')) (k0' + 4) hprs
    rw [heq, satF_of_tableEq (tableEq_neg_neg f0'), hc.1]
  refine donodd_neg_landing _ (4 + j) (Form.neg f0') (k0' + 4)
    (by have := hj; have := hlen; omega) hacc (by rw [hflip]; exact hprs)
    (contingent_neg hc)

/-! #### §2.5 THE U6-CLASS HEAD LANDING (the DISJ class (111-headed) and the 11?-heads) -/

/-- **THE U6-CLASS HEAD LANDING**: the head's first bit flipped re-parses
the span to a var atom: the var landing supplies the certificate for
every tail. The conj head is the b = false instance, the disj head the
b = true instance (§2.5). The DISJ class's INTERNAL child-donation status
is NOT covered (the honest residue). -/
theorem donodd_u6_head (b : Bool) (r : List Bool) :
    DonOdd ([true, true, b] ++ r) 0 := by
  have hlen : ([true, true, b] ++ r).length = 3 + r.length := by
    rw [List.length_append]; rfl
  have hflip : flipAt ([true, true, b] ++ r) 0 = [false, true, b] ++ r := by
    cases b <;> rfl
  cases b with
  | false =>
      refine donodd_va_landing _ 0 (by have := hlen; omega) ?_ ?_
      · rw [hflip]; rfl
      · rw [hflip]; rfl
  | true =>
      refine donodd_vb_landing _ 0 (by have := hlen; omega) ?_ ?_
      · rw [hflip]; rfl
      · rw [hflip]; rfl

/-! #### §2.6 The CONJ class (110-headed): the head landing and the
second-bit trap -/

/-- The conj class's ODD entry at the head's first bit is the
`donodd_u6_head` instance at b = false (the head flip re-parses the span
to the va atom); the DISJ class's entry is the same lemma at b = true.
Stated here as the named per-class instances (no new proof content). -/
theorem donodd_conj_head (r : List Bool) : DonOdd ([true, true, false] ++ r) 0 :=
  donodd_u6_head false r

theorem donodd_disj_head (r : List Bool) : DonOdd ([true, true, true] ++ r) 0 :=
  donodd_u6_head true r

/-- The conj class's second-bit flip, F-CHILD branch (the child 00r):
the flipped span re-parses to neg fls at 4, for EVERY tail. -/
theorem u10_flip1_flip_parse_f (r : List Bool) :
    parseLen (flipAt ([true, true, false] ++ false :: r) 1)
      = some (Form.neg Form.fls, 4) := by
  have hflip : flipAt ([true, true, false] ++ false :: r) 1
      = ([true, false] : List Bool) ++ [false, false] ++ r := rfl
  rw [hflip]
  exact parseLen_commit_neg ([false, false] ++ r) Form.fls 2 (parseLen_commit_fls r)

/-- **CONJ CLASS, POSITION 1, F CHILD, ODD, NEGATIVE (THE TAUTOLOGY TRAP,
LOCALIZED)**: the second bit's flip with the child 00-headed drops the
re-parse to neg fls: a tautology: the odd certificate's status conjunct
dies for every tail (the U10 flip is ACCEPTED, landed u10_flip1, but
donates NO odd tag in this branch: the measured layer's exact-fit
reading). -/
theorem u10_flip1_odd_refuted (r : List Bool) :
    ¬ DonOdd ([true, true, false] ++ false :: r) 1 :=
  donodd_neg_equiv_fls_refuted _ 1 Form.fls 4 (u10_flip1_flip_parse_f r)
    (tableEq_refl Form.fls)

/-- **CONJ CLASS, POSITION 1, VAR CHILD, ODD, POSITIVE**: the second
bit's flip with the child 01-headed: the flipped re-parse is a negated
var atom at 5: the not-landing supplies the certificate (the U10 class's
var branch, composed from the class engine). Deeper child shapes
(the 11-headed child) recurse: the honest residue. -/
theorem donodd_u10_flip1_var (c : Bool) (r'' : List Bool) :
    DonOdd ([true, true, false] ++ [true, c] ++ r'') 1 := by
  have hlen : ([true, true, false] ++ [true, c] ++ r'').length
      = 5 + r''.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hflip : flipAt ([true, true, false] ++ [true, c] ++ r'') 1
      = ([true, false] : List Bool) ++ [false, true, c] ++ r'' := rfl
  cases c with
  | false =>
      have hp : parseLen (([true, false] : List Bool) ++ [false, true, false] ++ r'')
          = some (Form.neg Form.va, 5) :=
        parseLen_commit_neg ([false, true, false] ++ r'') Form.va 3
          (parseLen_commit_va r'')
      have hacc : satOfBits (flipAt ([true, true, false] ++ [true, false] ++ r'') 1)
          = true := by
        rw [hflip]
        have heq := satOfBits_eq_satF (([true, false] : List Bool)
          ++ [false, true, false] ++ r'') (Form.neg Form.va) 5 hp
        rw [heq]
        rfl
      exact donodd_neg_landing _ 1 Form.va 5 (by have := hlen; omega) hacc hp
        contingent_va
  | true =>
      have hp : parseLen (([true, false] : List Bool) ++ [false, true, true] ++ r'')
          = some (Form.neg Form.vb, 5) :=
        parseLen_commit_neg ([false, true, true] ++ r'') Form.vb 3
          (parseLen_commit_vb r'')
      have hacc : satOfBits (flipAt ([true, true, false] ++ [true, true] ++ r'') 1)
          = true := by
        rw [hflip]
        have heq := satOfBits_eq_satF (([true, false] : List Bool)
          ++ [false, true, true] ++ r'') (Form.neg Form.vb) 5 hp
        rw [heq]
        rfl
      exact donodd_neg_landing _ 1 Form.vb 5 (by have := hlen; omega) hacc hp
        contingent_vb

/-! #### §2.7 The IDEMPOTENCE LEMMAS AS STATUS LEMMAS -/

/-- **THE IDEMPOTENCE LEMMA AS A STATUS LEMMA (conj side)**: the
self-conjunction preserves the status pair, composed from the LANDED
tableEq_conj_self + satF_of_tableEq + satF_neg_of_tableEq. -/
theorem contingent_conj_self {f : Form} (hc : Contingent f) :
    Contingent (Form.conj f f) :=
  ⟨by rw [satF_of_tableEq (tableEq_conj_self f)]; exact hc.1,
   by rw [satF_neg_of_tableEq (tableEq_conj_self f)]; exact hc.2⟩

/-- **THE IDEMPOTENCE LEMMA AS A STATUS LEMMA (disj side)**: the
self-disjunction preserves the status pair, composed from the LANDED
tableEq_disj_self. -/
theorem contingent_disj_self {f : Form} (hc : Contingent f) :
    Contingent (Form.disj f f) :=
  ⟨by rw [satF_of_tableEq (tableEq_disj_self f)]; exact hc.1,
   by rw [satF_neg_of_tableEq (tableEq_disj_self f)]; exact hc.2⟩

/-! #### §2.8 The TOWER compositions (the LANDED evalF_tower_parity) -/

/-- **THE TOWER-EVEN STATUS**: an even tower of negations is the identity
on satF, composed from the LANDED evalF_tower_parity. -/
theorem satF_tower_even (n : Nat) (f : Form) (hn : n % 2 = 0) :
    satF (tower n f) = satF f := by
  have h : ∀ x y : Bool, evalF (tower n f) x y = evalF f x y := by
    intro x y
    rw [evalF_tower_parity, if_pos hn]
  simp only [satF, h]

/-- **THE TOWER-ODD STATUS**: an odd tower of negations has the
negation's status, composed from the LANDED evalF_tower_parity. -/
theorem satF_tower_odd (n : Nat) (f : Form) (hn : n % 2 = 1) :
    satF (tower n f) = satF (Form.neg f) := by
  have h : ∀ x y : Bool, evalF (tower n f) x y = evalF (Form.neg f) x y := by
    intro x y
    rw [evalF_tower_parity, if_neg (by have := hn; omega)]
    rfl
  simp only [satF, h]

/-! ### §3 RUN 1100'S TWO CONDITIONS, DERIVABLE PER CLASS (the parity
swap's compositions; the necessities banked at M2: the exact-fit
condition by seamZ_m2_not_parent_even, the non-tautology condition by
swapEvenOdd_counter) -/

/-- **THE EVEN-ONTO-ODD SWAP, VAR CLASS (condition (b), end to end)**: the
twin's even donation plus the twin's Contingent (M3's per-class
derivation) lands the not-parent's odd tag: composed from M2's LANDED
donSwap_even_odd with M3's status derivation supplying the non-tautology
condition. -/
theorem swap_even_odd_var_twin (b : Bool) :
    DonOdd ([true, false] ++ [false, true, b]) 4 := by
  cases b with
  | false =>
      exact donSwap_even_odd [false, true, false] [] 2 Form.vb 3 (by decide)
        (by rfl) contingent_vb.2 (doneven_var_twin false)
  | true =>
      exact donSwap_even_odd [false, true, true] [] 2 Form.va 3 (by decide)
        (by rfl) contingent_va.2 (doneven_var_twin true)

/-- **THE ODD-ONTO-EVEN SWAP, F-LEAF VAR BRANCH (condition (a), end to
end)**: the var-branch child's odd donation plus its 5-bit exact fit
(M3's per-class exact-fit table) lands the not-parent's even tag:
composed from M2's LANDED donSwap_odd_even with M3's table supplying the
exact fit. -/
theorem swap_odd_even_fleaf_negvar (x : Bool) :
    DonEven ([true, false] ++ [false, false, false, true, x]) 2 := by
  cases x with
  | false =>
      exact donSwap_odd_even [false, false, false, true, false] 0
        (Form.neg Form.va) 5 (by decide) (by rfl) rfl (donodd_fleaf_negvar false [])
  | true =>
      exact donSwap_odd_even [false, false, false, true, true] 0
        (Form.neg Form.vb) 5 (by decide) (by rfl) rfl (donodd_fleaf_negvar true [])

/-- **THE COUNTERINSTANCE'S CLASS-SHAPE, DERIVED**: the neg-F re-parse is
NOT contingent (the double-negation collapse kills the second status
bit): the kernel-verified counterinstance swapEvenOdd_counter is exactly
this shape - the even-onto-odd landing's non-tautology condition is
NECESSARY, and M3's Contingent table is what discharges it per class. -/
theorem not_contingent_negfls : ¬ Contingent (Form.neg Form.fls) := by
  intro h
  obtain ⟨-, h2⟩ := h
  have hf : satF (Form.neg (Form.neg Form.fls)) = false := by
    rw [satF_of_tableEq (tableEq_neg_neg Form.fls)]; rfl
  rw [hf] at h2
  exact Bool.noConfusion h2

/-! ### §4 THE SEAMZ EXTENSION (M3's per-class derivations applied at the
tightness frontier; the statuses matched against the kernel-verified
Run 1099/1100 findings) -/

/-- **ODD AT 0, RE-DERIVED**: the frontier's U6 witness's re-parse is the
var atom vb (the LANDED seamZ_flip0_parse): M3's vb landing + the landed
witness cover the confirmed odd-at-0. -/
theorem seamZ_m3_odd_0 : DonOdd seamZ 0 :=
  donodd_vb_landing seamZ 0 (by decide) seamZ_witness0 seamZ_flip0_parse

/-- **EVEN AT 0, REFUTED**: the frontier's U6 flip re-parses to vb at 3,
not the span's 9: M3's exact-fit engine covers the confirmed
even-at-0 refutation (Run 1082's seamZ_not_even_0, re-derived). -/
theorem seamZ_m3_not_even_0 : ¬ DonEven seamZ 0 :=
  doneven_not_of_lt seamZ 0 Form.vb 3 seamZ_flip0_parse (by decide)

/-- **ODD AT 1, REFUTED THROUGH THE IDEMPOTENCE COMPOSITION**: the shift
witness's re-parse is neg (conj F F), and conj F F is table-equal to F
(the LANDED tableEq_conj_self): a tautology: the odd certificate's
status conjunct dies. Run 1082's refuted hand-check line, re-derived
through M3's idempotence status landing (where M1's derivation went
through satF_neg_neg directly). -/
theorem seamZ_m3_not_odd_1 : ¬ DonOdd seamZ 1 :=
  donodd_neg_equiv_fls_refuted seamZ 1 (Form.conj Form.fls Form.fls) 9
    seamZ_flip1_parse (tableEq_conj_self Form.fls)

/-- **THE SHIFT WITNESS'S STATUS, THE IDEMPOTENCE ROUTE**: the frontier's
even-at-1 certificate's SAT status composed through the idempotence
landing (conj F F ~= F: the not-of-F is SAT); M1 banked the same status
through satF_neg_of_false - both routes land. -/
theorem seamZ_m3_shift_status :
    satF (Form.neg (Form.conj Form.fls Form.fls)) = true := by
  rw [satF_neg_of_tableEq (tableEq_conj_self Form.fls)]
  rfl

/-- **M2'S PARENT ODD LANDING, RE-DERIVED THROUGH M3'S NOT-CLASS ENGINE**:
the not-parent's odd tag at offset 2 composed from M2's LANDED frontier
parses plus M3's Contingent engine (where M2's derivation went through
satF_neg_neg directly): the parity swap's status side covers the
frontier. -/
theorem seamZ_m3_parent_odd : DonOdd ([true, false] ++ seamZ) 2 :=
  donodd_neg_landing _ 2 Form.vb 5 (by decide) seamZ_m2_b_engine
    seamZ_m2_parent_flip_parse contingent_vb

/-- **M2'S PARENT EVEN REFUTATION, RE-DERIVED THROUGH M3'S EXACT-FIT
ENGINE**: the not-parent's flipped re-parse consumes 5, not the parent's
11: Run 1099's finding (b)-analogue at the frontier, re-derived through
the general engine (where M2's derivation did the arithmetic directly). -/
theorem seamZ_m3_not_parent_even : ¬ DonEven ([true, false] ++ seamZ) 2 :=
  doneven_not_of_lt _ 2 (Form.neg Form.vb) 5 seamZ_m2_parent_flip_parse (by decide)

/-! ### §5 THE AXIOM AUDIT (the certified norm: the standard trio or
leaner per theorem; no sorryAx anywhere) -/

#print axioms contingent_va
#print axioms contingent_vb
#print axioms contingent_neg
#print axioms donodd_va_landing
#print axioms donodd_vb_landing
#print axioms donodd_neg_landing
#print axioms donodd_landing_schema
#print axioms donodd_neg_equiv_fls_refuted
#print axioms donodd_fls_refuted
#print axioms doneven_not_of_lt
#print axioms var_twin_parse
#print axioms donodd_var_twin
#print axioms doneven_var_twin
#print axioms donodd_var_twin_not_even
#print axioms donodd_fleaf_var
#print axioms doneven_fleaf_var
#print axioms doneven_fleaf_var_not
#print axioms fleaf_negvar_flip_parse
#print axioms donodd_fleaf_negvar
#print axioms doneven_fleaf_negvar
#print axioms doneven_fleaf_negvar_not
#print axioms fleaf_negf_flip_parse
#print axioms fleaflip0_trap
#print axioms doneven_fleaf_negf
#print axioms doneven_fleaf_negf_not
#print axioms u4_flip3_odd_refuted
#print axioms donodd_not_class
#print axioms not_child_f_flip_refuted
#print axioms donodd_not2_of_contingent
#print axioms donodd_conj_head
#print axioms donodd_disj_head
#print axioms u10_flip1_odd_refuted
#print axioms donodd_u10_flip1_var
#print axioms contingent_conj_self
#print axioms contingent_disj_self
#print axioms donodd_u6_head
#print axioms satF_tower_even
#print axioms satF_tower_odd
#print axioms swap_even_odd_var_twin
#print axioms swap_odd_even_fleaf_negvar
#print axioms not_contingent_negfls
#print axioms seamZ_m3_odd_0
#print axioms seamZ_m3_not_even_0
#print axioms seamZ_m3_not_odd_1
#print axioms seamZ_m3_shift_status
#print axioms seamZ_m3_parent_odd
#print axioms seamZ_m3_not_parent_even

end SeamCov
