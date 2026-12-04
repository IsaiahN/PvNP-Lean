import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import Mathlib.Tactic

/-!
# B5O / W6 — THE FRONTIER'S THIRD LEVER: the errs-set polarity under the internal-NOT composition

The W6 session (per the frontier's third lever: the errs-set polarity at the
internal-NOT composition). W6's verdict — **Fig 5 :56**: *"Requires an operator
for negation, which the seven bonds do not contain."* — negation is THE EIGHTH
OPERATOR, outside the bond vocabulary: the errs-set machinery's polarity (which
direction the err fires — the ON-point false-negative vs the OFF-point
false-positive) has no bond-level support at the internal-NOT composition; the
polarity must be carried EXPLICITLY at that class.

THE HONEST FORM OF THE QUESTION. Where does an INTERNAL NOT live? The banked
`MidRich` gate's truth table already encodes OUTPUT-negation (the `tt` entries
are arbitrary — the MidRich gate's tt encodes negation at the OUTPUT level).
The INTERNAL NOT is the composition's INPUT-SIDE negation: a gate whose value
is the negated form of ANOTHER GATE'S value. This file introduces the atom:
`DagGateN = leaf | ref j | notref j` — B5H's `DagGate` extended with the
NEGATED REFERENCE (`notref j`: the gate's value = NOT the j-th earlier gate's
value — the Bool.not through the lookup), with the same strictly-earlier order
carried (`DagWfN`, the `hwfN` analogue).

THE ZERO-BIT PRICE (stated formally below, `notref_eighth_operator`). The
notref's description price = the ref's price (the target's naming): ONE gate
slot (`notrefVariant_size` — the insertion preserves `dagSizeN`), ZERO input
wires (`gateWiresN = []` — no bond is read), NO truth table (no priced rows).
The negation's operator cost is ZERO in the Bool circuit model — the `!` is
free — WHICH IS EXACTLY WHY IT IS THE EIGHTH OPERATOR AND NOT A BOND: the
bonds are priced (the literal's bond charge, the truth-table row's naming);
Fig 12 :100-101: *"A bond that costs nothing is a bond that carries nothing."*
The negation carries the FLIP, priced by its consequences (the polarity
propagation below), not its bits. The notref is the eighth operator's formal
appearance: its entire content beyond the ref is `Bool.not` (`notref_val_flip`,
definitional), and no priced resource carries it.

THE POLARITY PROPAGATION (the deliverable's core). For a circuit `c` and its
notref-inserted variant `c'` (gate `j`'s value flipped: `ref t` → `notref t`,
under the no-consumer side condition `noReadN` — no gate reads `j`, so the
flip's locality is the TOP OR's), the errs directions' sign propagates:

- `errs_flip_local`: the eval flips at `a` IFF `a` is DECISIVE for the
  notref (`decisiveAtN c j a` = `j ∈ c.outs` ∧ every OTHER out's disjunct is
  false at `a`). THE HONEST NOTE: the pricing's sketch
  ("the other disjuncts all false ∧ the gate `j` fires") is the OR-true HALF;
  the exact iff needs the OR-false half too (an all-false OR flips
  false → true when `j`'s disjunct flips). `decisiveAtN` is the exact form,
  and `decisive_fires` recovers the sketch's second conjunct on the OR-true
  half. Kernel-checked both ways (`any_flip_iff_decisive`).
- the errs-set membership INVERTS exactly on the decisive points
  (`errs_membership_inverts`, `eval_unchanged_off_decisive`), and per sign:
  the ON-point false-negatives' membership inverts (`polarity_local_on`) as
  do the OFF-point false-positives' (`polarity_local_off`). The err's
  DIRECTION at a fixed point is pinned by the point's label; what the
  notref-insertion moves is WHICH points err — the certificate's ON/OFF
  composition inverts, and that is the load-bearing quantity.

THE POLARITY-COLLAPSE FALSIFIER (stated, not fired). `polarityCollapse c c'
cert`: every cert point is decisive for SOME notref (the one realizing `c'`,
with the no-consumer side condition carried in the witness data). The
falsifier's shape (`polarity_falsifier_shape`): under a polarity collapse, the
errs-set membership inverts on the WHOLE certificate — and in the set-level
form (`errsSetN_falsifier`) the variant's errs-set IS the pre-insertion
circuit's CLEAN-set: the cover condition the condition-F machinery consumes
(B5F's `coversE3` reads `errsSetAC0`) silently reads the COMPLEMENT after the
insertion, and the ON/OFF split the mixed certificates are built on (the
corrected invariant's whole point — the all-SAT form was refuted) inverts
(`polarity_falsifier_onoff`). THE RESISTANCE STATEMENT'S FORM IS NOT
INVARIANT under the notref-insertion: that is the falsifier's shape. Whether a
collapse FIRES on the toy windows is a data question (the windows' runs), NOT
banked here.

SCOPE: toy-invariant and receipt-filter work only — the errs-set polarity
algebra over the toy vocabulary (`satOfBits` over fixed-width Bool lists) and
the notref composition's bookkeeping. There is NO P = NP claim and NO P != NP
claim of any kind here or downstream. Every definition is a FILTER on the
receipts, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5O

instance : Inhabited MidRich := ⟨MidRich.mk [] [false] (by simp) (by simp)⟩

/-! ### 0. THE NOTREF ENCODING: the DAG class extended with the negated
references (the internal-NOT composition's atom) -/

/-- **THE N-DAG GATE**: the banked B5H `DagGate`'s honest extension — the flat
truth-table form (`leaf g`, a banked `MidRich`, S2-compatible verbatim), the
REFERENCE (`ref j` — the sharing's atom, the gate's value = the j-th earlier
gate's value), and THE NEGATED REFERENCE (`notref j` — THE INTERNAL NOT'S
ATOM: the gate's value = NOT the j-th earlier gate's value, the `Bool.not`
through the lookup). -/
inductive DagGateN : Type where
  | leaf : MidRich → DagGateN
  | ref : Nat → DagGateN
  | notref : Nat → DagGateN

deriving instance Inhabited for DagGateN

/-- The gate's reading-support: a leaf reads its wire support; a `ref`/`notref`
reads NO input wires (a pure wire into an earlier gate's output — negated or
not, no bond is consulted). -/
def gateWiresN : DagGateN → List Nat
  | .leaf g => g.wires
  | .ref _ => []
  | .notref _ => []

/-- The gate's reference content: a leaf contributes none; a `ref j` and a
`notref j` contribute the same target `j` — THE NOT'S PRICE IS THE REF'S
PRICE: the target's naming, nothing more. -/
def refTargetsN : DagGateN → List Nat
  | .leaf _ => []
  | .ref j => [j]
  | .notref j => [j]

/-- **THE N-DAG WELL-FORMEDNESS** (the strictly-earlier order, the `hwfN`
analogue): every `ref j` OR `notref j` occurring at gate index `i` has
`j < i` — the gates are in topological order, so the values resolve
left-to-right. -/
def DagWfN (gs : List DagGateN) : Prop :=
  ∀ (i : Nat), i < gs.length → ∀ (k : Nat),
    (atIdx gs i = DagGateN.ref k ∨ atIdx gs i = DagGateN.notref k) → k < i

/-- **THE NO-CONSUMER SIDE CONDITION** (the flip's locality condition): no
gate of `gs` READS the index `d` — no `ref d`, no `notref d` occurs anywhere
in the list. This is what makes the notref-insertion at `j` a SINGLE top
disjunct's flip (no propagation through consumers). -/
def noReadN (gs : List DagGateN) (d : Nat) : Prop :=
  ∀ (m k : Nat), m < gs.length →
    (atIdx gs m = DagGateN.ref k ∨ atIdx gs m = DagGateN.notref k) → k ≠ d

/-- **THE N-DAG CIRCUIT**: the gates list (each counted once), the designated
output list `outs`, the out-bounds, and the strictly-earlier order (`DagWfN`). -/
structure Ac0DagN : Type where
  gates : List DagGateN
  outs : List Nat
  houtb : ∀ j ∈ outs, j < gates.length
  hwf : DagWfN gates

/-- **THE N-DAG SIZE** = the gate count — the notref gates counted ONCE, like
a ref (the sharing-free insertion preserves the measure; the notref is a CHEAP
composition: one gate, the value flipped). -/
def dagSizeN (c : Ac0DagN) : Nat := c.gates.length

/-- One gate's resolved value given the running lookup `f`: a leaf evaluates
by the banked `midEvalR`; a `ref j` IS the lookup; a `notref j` is the lookup
NEGATED — the Bool.not through the lookup, the internal-NOT's eval. -/
def dagGateValN (G : DagGateN) (a : List Bool) (f : Nat → Bool) : Bool :=
  match G with
  | .leaf g => midEvalR g a
  | .ref j => f j
  | .notref j => !(f j)

theorem dagGateValN_leaf (g : MidRich) (a : List Bool) (f : Nat → Bool) :
    dagGateValN (DagGateN.leaf g) a f = midEvalR g a := rfl

theorem dagGateValN_ref (j : Nat) (a : List Bool) (f : Nat → Bool) :
    dagGateValN (DagGateN.ref j) a f = f j := rfl

theorem dagGateValN_notref (j : Nat) (a : List Bool) (f : Nat → Bool) :
    dagGateValN (DagGateN.notref j) a f = !(f j) := rfl

/-- **THE VALUES RESOLUTION** (the banked `dagLookup`'s N-form, a plain fold
left-to-right): `dagLookupN a gs off f` threads the running lookup through the
gates in order; `off` is the ABSOLUTE index of the head gate. -/
def dagLookupN (a : List Bool) :
    List DagGateN → Nat → (Nat → Bool) → (Nat → Bool)
  | [], _, f => f
  | G :: rest, off, f =>
    dagLookupN a rest (off + 1) (B5H.updF f off (dagGateValN G a f))

theorem dagLookupN_cons (a : List Bool) (G : DagGateN) (gs : List DagGateN)
    (off : Nat) (f : Nat → Bool) :
    dagLookupN a (G :: gs) off f
      = dagLookupN a gs (off + 1) (B5H.updF f off (dagGateValN G a f)) := rfl

/-- A gate's value: the gate at index `i`, resolved against the FULL lookup. -/
def dagValOfN (a : List Bool) (gs : List DagGateN) (i : Nat) : Bool :=
  dagGateValN (atIdx gs i) a (dagLookupN a gs 0 (fun _ => false))

/-- **THE N-DAG'S EVALUATION**: the top OR over the designated outs, each
resolved through the ref/notref-structure. -/
def evalDagN (c : Ac0DagN) (a : List Bool) : Bool :=
  c.outs.any (fun j => dagValOfN a c.gates j)

/-! ### 0b. THE ZERO-BIT PRICE: the eighth operator's formal appearance

Fig 5 :56 — *"Requires an operator for negation, which the seven bonds do not
contain."* The notref is that operator's formal appearance at the class: its
content beyond the ref is exactly `Bool.not`, and NO priced resource carries
it — same gate slot (one, like a ref), same target (the ref's price = the
target's naming), zero wire support (no bond read), no truth table (no priced
rows). The negation's operator cost is ZERO in the Bool circuit model, WHICH
IS EXACTLY WHY IT IS THE EIGHTH OPERATOR AND NOT A BOND: the bonds are priced;
Fig 12 :100-101: *"A bond that costs nothing is a bond that carries nothing."*
The negation carries the FLIP — priced by its consequences (the polarity
propagation below), not its bits. -/

/-- **THE FLIP, DEFINITIONAL**: the notref's entire content beyond the ref is
`Bool.not` — the eighth operator's whole body, zero bits. -/
theorem notref_val_flip (j : Nat) (a : List Bool) (f : Nat → Bool) :
    dagGateValN (DagGateN.notref j) a f = !(dagGateValN (DagGateN.ref j) a f) := rfl

/-- The notref reads NO wires — no bond is consulted: `a bond that costs
nothing is a bond that carries nothing`; the flip is carried by the OPERATOR,
not by any bond's priced data. -/
theorem notref_no_support (j : Nat) : gateWiresN (DagGateN.notref j) = [] := rfl

/-- **THE ZERO-BIT PRICE, STATED** (the honest conjunction): the notref's
price = the ref's price — the same (empty) wire support, the same target —
and the negation's operator content is the free `Bool.not`. -/
theorem notref_eighth_operator (j : Nat) :
    gateWiresN (DagGateN.notref j) = gateWiresN (DagGateN.ref j)
    ∧ refTargetsN (DagGateN.notref j) = refTargetsN (DagGateN.ref j)
    ∧ ∀ (a : List Bool) (f : Nat → Bool),
        dagGateValN (DagGateN.notref j) a f = !(dagGateValN (DagGateN.ref j) a f) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-! ### 1. THE GATE-LIST SUBSTITUTION: `substGate` (the notref-insertion's
surgical form) -/

/-- **THE SUBSTITUTION**: replace the gate at list-position `p` by `H`,
everything else verbatim — the notref-insertion's surgical form. -/
def substGate : List DagGateN → Nat → DagGateN → List DagGateN
  | [], _, _ => []
  | _ :: rest, 0, G => G :: rest
  | G :: rest, i + 1, G' => G :: substGate rest i G'

theorem substGate_zero (G : DagGateN) (rest : List DagGateN) (H : DagGateN) :
    substGate (G :: rest) 0 H = H :: rest := rfl

theorem substGate_succ (G : DagGateN) (rest : List DagGateN) (i : Nat) (H : DagGateN) :
    substGate (G :: rest) (i + 1) H = G :: substGate rest i H := rfl

theorem length_substGate : ∀ (gs : List DagGateN) (p : Nat) (H : DagGateN),
    (substGate gs p H).length = gs.length := by
  intro gs
  induction gs with
  | nil => intro p _; rfl
  | cons G rest ih =>
    intro p H
    cases p with
    | zero => rw [substGate_zero]; rfl
    | succ p' =>
      rw [substGate_succ, List.length_cons, List.length_cons, ih p' H]

theorem atIdx_substGate_self : ∀ (gs : List DagGateN) (p : Nat) (H : DagGateN),
    p < gs.length → atIdx (substGate gs p H) p = H := by
  intro gs
  induction gs with
  | nil => intro p H hp; rw [List.length_nil] at hp; omega
  | cons G rest ih =>
    intro p H hp
    cases p with
    | zero => rw [substGate_zero, atIdx_zero]
    | succ p' =>
      rw [substGate_succ, atIdx_succ]
      have hp' : p' < rest.length := by
        rw [List.length_cons] at hp
        omega
      exact ih p' H hp'

theorem atIdx_substGate_ne : ∀ (gs : List DagGateN) (p : Nat) (H : DagGateN) (i : Nat),
    i ≠ p → atIdx (substGate gs p H) i = atIdx gs i := by
  intro gs
  induction gs with
  | nil => intro p H i _; rfl
  | cons G rest ih =>
    intro p H i hi
    cases p with
    | zero =>
      cases i with
      | zero => exact absurd rfl hi
      | succ i' => rw [substGate_zero, atIdx_succ, atIdx_succ]
    | succ p' =>
      cases i with
      | zero => rw [substGate_succ, atIdx_zero, atIdx_zero]
      | succ i' =>
        rw [substGate_succ, atIdx_succ, atIdx_succ]
        refine ih p' H i' ?_
        intro h
        exact hi (show i' + 1 = p' + 1 from by rw [h])

/-! ### 2. THE LOOKUP ENGINE: the no-flip congruence, the write-below helper -/

theorem updF_apply (f : Nat → Bool) (i : Nat) (v : Bool) (k : Nat) :
    B5H.updF f i v k = if k = i then v else f k := rfl

/-- The fold never writes below its starting offset. -/
theorem lookupN_write_below (a : List Bool) :
    ∀ (gs : List DagGateN) (off k : Nat) (f : Nat → Bool),
      k < off → dagLookupN a gs off f k = f k := by
  intro gs
  induction gs with
  | nil => intro off k f _; rfl
  | cons G rest ih =>
    intro off k f hk
    show dagLookupN a rest (off + 1) (B5H.updF f off (dagGateValN G a f)) k = f k
    rw [ih (off + 1) k (B5H.updF f off (dagGateValN G a f)) (by omega),
      updF_apply, if_neg (by omega : ¬(k = off))]

/-- **THE NO-FLIP CONGRUENCE (the lookup engine's base):** two accumulators
agreeing outside `d`, over gate lists whose gates never READ `d`, resolve to
lookups agreeing outside `d` — the flip index is never consulted, so the
resolution cannot see the difference. No well-formedness needed: the engine
rides only the no-read condition. -/
theorem lookupN_congr_outside (a : List Bool) (d : Nat) :
    ∀ (gs : List DagGateN) (off : Nat) (f f' : Nat → Bool),
      (∀ k, k ≠ d → f k = f' k) → noReadN gs d →
      ∀ k, k ≠ d → dagLookupN a gs off f k = dagLookupN a gs off f' k := by
  intro gs
  induction gs with
  | nil => intro off f f' hag _ k hk; exact hag k hk
  | cons G rest ih =>
    intro off f f' hag hnc k hk
    show dagLookupN a rest (off + 1) (B5H.updF f off (dagGateValN G a f)) k
       = dagLookupN a rest (off + 1) (B5H.updF f' off (dagGateValN G a f')) k
    have hval : dagGateValN G a f = dagGateValN G a f' := by
      cases G with
      | leaf g => rfl
      | ref j =>
        have hjd : j ≠ d := hnc 0 j (by simp only [List.length_cons]; omega) (Or.inl rfl)
        exact hag j hjd
      | notref j =>
        have hjd : j ≠ d := hnc 0 j (by simp only [List.length_cons]; omega) (Or.inr rfl)
        show (!(f j)) = (!(f' j))
        rw [hag j hjd]
    have hupd : ∀ k, k ≠ d → B5H.updF f off (dagGateValN G a f) k
                         = B5H.updF f' off (dagGateValN G a f') k := by
      intro k hkd
      rw [updF_apply, updF_apply]
      by_cases hko : k = off
      · rw [if_pos hko, if_pos hko, hval]
      · rw [if_neg hko, if_neg hko]
        exact hag k hkd
    have hnc' : noReadN rest d := by
      intro m k hm hcase
      refine hnc (m + 1) k ?_ ?_
      · simp only [List.length_cons]; omega
      · rw [atIdx_succ]; exact hcase
    exact ih (off + 1) _ _ hupd hnc' k hk

/-! ### 3. THE FLIP ENGINE: the notref-insertion's exact lookup behavior -/

/-- **THE HEAD-FLIP LEMMA (PROVEN):** the flip gate IS the fold's next gate
(absolute index `j`, a `ref t` resolved into a `notref t`): the two folds'
final lookups agree outside `j`, and AT `j` they are exact negations — the
c-side records `f t`, the c'-side records `!(f t)` (the eighth operator's
value-level signature, through the whole resolution). -/
theorem lookupN_flip_head (a : List Bool) (j t : Nat) (rest : List DagGateN)
    (f f' : Nat → Bool) (heq : ∀ k, f k = f' k) (hnt : t ≠ j) (hnc : noReadN rest j) :
    (∀ k, k ≠ j → dagLookupN a rest (j + 1) (B5H.updF f j (f t)) k
                   = dagLookupN a rest (j + 1) (B5H.updF f' j (!(f t))) k)
    ∧ dagLookupN a rest (j + 1) (B5H.updF f j (f t)) j = f t
    ∧ dagLookupN a rest (j + 1) (B5H.updF f' j (!(f t))) j = !(f t) := by
  have hupd : ∀ k, k ≠ j → B5H.updF f j (f t) k = B5H.updF f' j (!(f t)) k := by
    intro k hk
    rw [updF_apply, updF_apply, if_neg hk, if_neg hk, heq k]
  refine ⟨?_, ?_, ?_⟩
  · exact lookupN_congr_outside a j rest (j + 1) _ _ hupd hnc
  · rw [lookupN_write_below a rest (j + 1) j (B5H.updF f j (f t)) (by omega),
      updF_apply, if_pos rfl]
  · rw [lookupN_write_below a rest (j + 1) j (B5H.updF f' j (!(f t))) (by omega),
      updF_apply, if_pos rfl]

/-- **THE FLIP LEMMA, FULL POSITIONAL FORM (PROVEN — the polarity engine):**
the notref-insertion `gs' = substGate gs (j - off) (notref t)` — the gate at
absolute index `j` turned from `ref t` into `notref t` — under the
no-consumer condition (`noReadN gs j`: no gate reads `j`, so the flip's
locality is the TOP OR's) and the strictly-earlier sanity `t ≠ j`: the two
folds' final lookups agree EXACTLY outside `j`, and AT `j` the c'-lookup is
the exact negation of the c-lookup. THE POLARITY'S SIGN PROPAGATES THROUGH
THE RESOLUTION AS A PURE NEGATION AT ONE INDEX — the err directions' sign
transform's engine half. -/
theorem lookupN_flip (a : List Bool) (j t : Nat) :
    ∀ (gs : List DagGateN) (off : Nat) (f f' : Nat → Bool),
      (∀ k, f k = f' k) →
      off ≤ j →
      atIdx gs (j - off) = DagGateN.ref t →
      noReadN gs j →
      j - off < gs.length →
      t ≠ j →
      (∀ k, k ≠ j → dagLookupN a gs off f k
                    = dagLookupN a (substGate gs (j - off) (DagGateN.notref t)) off f' k)
      ∧ (dagLookupN a gs off f j
         = !(dagLookupN a (substGate gs (j - off) (DagGateN.notref t)) off f' j)) := by
  intro gs
  induction gs with
  | nil =>
    intro off f f' _ _ _ _ hpos _
    rw [List.length_nil] at hpos
    exact absurd hpos (by omega)
  | cons G rest ih =>
    intro off f f' heq hoff hat hnc hpos hnt
    by_cases hjo : off = j
    · -- THE HEAD CASE: the flip gate is the fold's next gate
      rw [hjo] at hat
      rw [Nat.sub_self, atIdx_zero] at hat
      subst hat
      rw [hjo, Nat.sub_self, substGate_zero]
      have hnc' : noReadN rest j := by
        intro m k hm hcase
        refine hnc (m + 1) k ?_ ?_
        · simp only [List.length_cons]; omega
        · rw [atIdx_succ]; exact hcase
      have e1 : dagLookupN a (DagGateN.ref t :: rest) j f
          = dagLookupN a rest (j + 1) (B5H.updF f j (f t)) := rfl
      have e2 : dagLookupN a (DagGateN.notref t :: rest) j f'
          = dagLookupN a rest (j + 1) (B5H.updF f' j (!(f' t))) := rfl
      rw [e1, e2, ← heq t]
      obtain ⟨H1, H2, H3⟩ := lookupN_flip_head a j t rest f f' heq hnt hnc'
      exact ⟨H1, by rw [H2, H3, Bool.not_not]⟩
    · -- THE TAIL CASE: the flip gate is deeper; the head is unchanged, and its
      -- value never reads `j`, so the accumulators stay FULLY equal
      have hlt : off < j := by omega
      have hs : j - off = (j - (off + 1)) + 1 := by omega
      rw [hs] at hat
      rw [atIdx_succ] at hat
      rw [hs, substGate_succ]
      have hv : dagGateValN G a f = dagGateValN G a f' := by
        cases G with
        | leaf g => rfl
        | ref k => exact heq k
        | notref k =>
          show (!(f k)) = (!(f' k))
          rw [heq k]
      have hacc : ∀ k, B5H.updF f off (dagGateValN G a f) k
                  = B5H.updF f' off (dagGateValN G a f') k := by
        intro k
        rw [updF_apply, updF_apply]
        by_cases hko : k = off
        · rw [if_pos hko, if_pos hko]; exact hv
        · rw [if_neg hko, if_neg hko]; exact heq k
      have hnc' : noReadN rest j := by
        intro m k hm hcase
        refine hnc (m + 1) k ?_ ?_
        · simp only [List.length_cons]; omega
        · rw [atIdx_succ]; exact hcase
      have hpos' : j - (off + 1) < rest.length := by
        rw [List.length_cons] at hpos
        omega
      exact ih (off + 1) _ _ hacc (by omega) hat hnc' hpos' hnt

/-! ### 4. THE NOTREF-INSERTED VARIANT CIRCUIT and its value relation -/

/-- Well-formedness is preserved by the insertion: at index `j` the gate
becomes `notref t` with `t < j` (from the original circuit's own
well-formedness); everywhere else the gate is verbatim. -/
theorem wfN_subst (gs : List DagGateN) (j t : Nat) (hj : atIdx gs j = DagGateN.ref t)
    (hlen : j < gs.length) (hwf : DagWfN gs) :
    DagWfN (substGate gs j (DagGateN.notref t)) := by
  intro i hi k hcase
  by_cases hij : i = j
  · have hi' : atIdx (substGate gs j (DagGateN.notref t)) i = DagGateN.notref t := by
      rw [hij]
      exact atIdx_substGate_self gs j (DagGateN.notref t) hlen
    rw [hi'] at hcase
    rcases hcase with h1 | h1
    · exact DagGateN.noConfusion h1
    · injection h1 with h1'
      have hkt : k = t := h1'.symm
      have hlt := hwf j hlen t (Or.inl hj)
      rw [hkt, hij]
      exact hlt
  · rw [atIdx_substGate_ne gs j (DagGateN.notref t) i hij] at hcase
    have hi' : i < gs.length := by rw [length_substGate] at hi; exact hi
    exact hwf i hi' k hcase

/-- **THE NOTREF-INSERTED VARIANT** (the deliverable's `c' = c with gate j's
value negated`, as a genuine circuit): the same outs, the same measures, gate
`j` turned from `ref t` into `notref t`. -/
def notrefVariant (c : Ac0DagN) (j t : Nat) (hjlen : j < c.gates.length)
    (hj : atIdx c.gates j = DagGateN.ref t) : Ac0DagN :=
  Ac0DagN.mk (substGate c.gates j (DagGateN.notref t)) c.outs
    (fun k hk => by
      rw [length_substGate]
      exact c.houtb k hk)
    (wfN_subst c.gates j t hj hjlen c.hwf)

theorem gates_variant (c : Ac0DagN) (j t : Nat) (hjlen : j < c.gates.length)
    (hj : atIdx c.gates j = DagGateN.ref t) :
    (notrefVariant c j t hjlen hj).gates
      = substGate c.gates j (DagGateN.notref t) := rfl

theorem outs_variant (c : Ac0DagN) (j t : Nat) (hjlen : j < c.gates.length)
    (hj : atIdx c.gates j = DagGateN.ref t) :
    (notrefVariant c j t hjlen hj).outs = c.outs := rfl

/-- **THE SIZE ACCOUNTING (the notref's price = the ref's price):** the
insertion preserves the gate count — the notref occupies ONE gate slot, the
negation adds NO slot (the zero-bit price, at the measure). -/
theorem notrefVariant_size (c : Ac0DagN) (j t : Nat) (hjlen : j < c.gates.length)
    (hj : atIdx c.gates j = DagGateN.ref t) :
    dagSizeN (notrefVariant c j t hjlen hj) = dagSizeN c := by
  simp only [dagSizeN, gates_variant, length_substGate]

/-- **THE VALUE RELATION (PROVEN — the polarity's data form):** under the
no-consumer condition, the variant's resolved values agree with the
original's EXACTLY outside `j`, and AT `j` the variant's value is the exact
negation — the top OR sees a single flipped disjunct. -/
theorem valOfN_variant (c : Ac0DagN) (j t : Nat) (a : List Bool)
    (hjlen : j < c.gates.length) (hj : atIdx c.gates j = DagGateN.ref t)
    (hnc : noReadN c.gates j) :
    (∀ m, m ≠ j → m < c.gates.length →
        dagValOfN a (notrefVariant c j t hjlen hj).gates m = dagValOfN a c.gates m)
    ∧ (dagValOfN a (notrefVariant c j t hjlen hj).gates j
       = !(dagValOfN a c.gates j)) := by
  have hnt : t ≠ j := hnc j t hjlen (Or.inl hj)
  obtain ⟨h1, _h2⟩ := lookupN_flip a j t c.gates 0 (fun _ => false) (fun _ => false)
    (fun k => rfl) (Nat.zero_le j) (by rw [Nat.sub_zero]; exact hj) hnc
    (by rw [Nat.sub_zero]; exact hjlen) hnt
  rw [Nat.sub_zero] at h1
  refine ⟨?_, ?_⟩
  · intro m hmj hmlen
    unfold dagValOfN
    rw [gates_variant, atIdx_substGate_ne c.gates j (DagGateN.notref t) m hmj]
    cases hgat : atIdx c.gates m with
    | leaf g => rfl
    | ref k =>
      have hkj : k ≠ j := hnc m k hmlen (Or.inl hgat)
      exact (h1 k hkj).symm
    | notref k =>
      have hkj : k ≠ j := hnc m k hmlen (Or.inr hgat)
      show (!(dagLookupN a (substGate c.gates j (DagGateN.notref t)) 0 (fun _ => false) k))
         = (!(dagLookupN a c.gates 0 (fun _ => false) k))
      rw [h1 k hkj]
  · unfold dagValOfN
    rw [gates_variant, atIdx_substGate_self c.gates j (DagGateN.notref t) hjlen, hj]
    show (!(dagLookupN a (substGate c.gates j (DagGateN.notref t)) 0 (fun _ => false) t))
       = (!(dagLookupN a c.gates 0 (fun _ => false) t))
    rw [h1 t hnt]

/-! ### 5. THE OR-KERNEL: the Bool OR's flip-iff-decisive, exact -/

/-- The OR's axis: when `j` is the only possibly-true disjunct, the OR's value
IS `j`'s disjunct's value. -/
theorem any_eq_axis (outs : List Nat) (vals : Nat → Bool) (j : Nat)
    (hjin : j ∈ outs) (hrest : ∀ k ∈ outs, k ≠ j → vals k = false) :
    outs.any vals = vals j := by
  cases hvj : vals j with
  | true =>
    rw [List.any_eq_true]
    exact ⟨j, hjin, hvj⟩
  | false =>
    rw [List.any_eq_false]
    intro k hk
    by_cases hke : k = j
    · rw [hke, hvj]; simp
    · rw [hrest k hk hke]; simp

/-- The Bool two-value bookkeeping the kernel's forward direction consumes. -/
theorem bool_ne_true_eq_false {b : Bool} (h : ¬(b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

/-- **THE OR-KERNEL, EXACT (PROVEN — the deliverable's Bool OR flip-iff-
decisive):** flipping ONE disjunct's value (the `notref`'s flip at the top
OR) changes the OR's value IFF the flipped disjunct's index is an out AND
every OTHER out's disjunct is false there — the decisive points. Both halves
kernel-checked: the OR-true half (`j` fires, the others are false) and the
OR-false half (everything false — the OR still flips, false → true; the
pricing sketch's "fires" conjunct is only the OR-true half, and the exact
form subsumes it). -/
theorem any_flip_iff_decisive (outs : List Nat) (vals : Nat → Bool) (j : Nat) :
    (outs.any (fun m => if m = j then !(vals m) else vals m) ≠ outs.any vals) ↔
      (j ∈ outs ∧ ∀ k ∈ outs, k ≠ j → vals k = false) := by
  constructor
  · intro hne
    by_contra hnd
    by_cases hjin : j ∈ outs
    · have hkex : ∃ k, k ∈ outs ∧ k ≠ j ∧ vals k = true := by
        by_contra hno
        push_neg at hno
        refine hnd ⟨hjin, fun k hk hke => ?_⟩
        exact bool_ne_true_eq_false (hno k hk hke)
      obtain ⟨k, hk1, hk2, hk3⟩ := hkex
      have hflipk : (fun m => if m = j then !(vals m) else vals m) k = true := by
        show (if k = j then !(vals k) else vals k) = true
        rw [if_neg hk2]
        exact hk3
      have e1 : outs.any vals = true := List.any_eq_true.mpr ⟨k, hk1, hk3⟩
      have e2 : outs.any (fun m => if m = j then !(vals m) else vals m) = true :=
        List.any_eq_true.mpr ⟨k, hk1, hflipk⟩
      rw [e2, e1] at hne
      exact absurd rfl hne
    · have hc : outs.any (fun m => if m = j then !(vals m) else vals m)
          = outs.any vals :=
        B5G.any_congr (fun m => if m = j then !(vals m) else vals m) vals outs
          (fun m hm => by
            show (if m = j then !(vals m) else vals m) = vals m
            rw [if_neg (fun he => hjin (by rw [← he]; exact hm))])
      rw [hc] at hne
      exact absurd rfl hne
  · rintro ⟨hjin, hrest⟩
    have e1 : outs.any vals = vals j := any_eq_axis outs vals j hjin hrest
    have e2 : outs.any (fun m => if m = j then !(vals m) else vals m) = !vals j := by
      have hrest' : ∀ k ∈ outs, k ≠ j →
          (fun m => if m = j then !(vals m) else vals m) k = false := by
        intro k hk hke
        show (if k = j then !(vals k) else vals k) = false
        rw [if_neg hke]
        exact hrest k hk hke
      rw [any_eq_axis outs (fun m => if m = j then !(vals m) else vals m) j hjin hrest']
      simp
    cases hvj : vals j with
    | false => rw [hvj] at e1 e2; simp [e1, e2]
    | true => rw [hvj] at e1 e2; simp [e1, e2]

/-! ### 6. THE DECISIVE POINTS and the locality theorem (the deliverable's
core) -/

/-- **THE DECISIVE POINT** (the exact form): point `a` is decisive for the
notref at gate `j` iff `j` is a top out AND every OTHER out's disjunct is
false at `a` — the OR-structure's flip condition (the pricing sketch's
"the other outs' disjuncts all false" ∧, on the OR-true half, "the gate j's
disjunct fires" — recovered exactly by `decisive_fires`). -/
def decisiveAtN (c : Ac0DagN) (j : Nat) (a : List Bool) : Prop :=
  j ∈ c.outs ∧ ∀ k ∈ c.outs, k ≠ j → dagValOfN a c.gates k = false

/-- **THE EVAL-FLIP THEOREM (PROVEN):** the notref-insertion flips the eval at
`a` IFF `a` is decisive for the inserted notref — the errs directions' sign
transforms EXACTLY on the decisive points, and is UNCHANGED elsewhere
(`eval_unchanged_off_decisive` below). -/
theorem evalDagN_flip_iff_decisive (c : Ac0DagN) (j t : Nat) (a : List Bool)
    (hjlen : j < c.gates.length) (hj : atIdx c.gates j = DagGateN.ref t)
    (hnc : noReadN c.gates j) :
    (evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a) ↔
      (j ∈ c.outs ∧ ∀ k ∈ c.outs, k ≠ j → dagValOfN a c.gates k = false) := by
  obtain ⟨h1, h2⟩ := valOfN_variant c j t a hjlen hj hnc
  have e : (notrefVariant c j t hjlen hj).outs.any
        (fun m => dagValOfN a (notrefVariant c j t hjlen hj).gates m)
      = c.outs.any (fun m => if m = j then !(dagValOfN a c.gates m)
                             else dagValOfN a c.gates m) := by
    rw [outs_variant]
    exact B5G.any_congr _ _ c.outs (fun m hm => by
      show dagValOfN a (notrefVariant c j t hjlen hj).gates m
         = (if m = j then !(dagValOfN a c.gates m) else dagValOfN a c.gates m)
      have hb := c.houtb m hm
      by_cases hmj : m = j
      · rw [hmj, h2, if_pos rfl]
      · rw [h1 m hmj hb, if_neg hmj])
  unfold evalDagN
  rw [e]
  exact any_flip_iff_decisive c.outs (fun m => dagValOfN a c.gates m) j

/-- **THE LOCALITY THEOREM (PROVEN — the deliverable's headline):** the err
at `a` flips IFF the gate `j`'s value was decisive at `a` — the errs swap
EXACTLY on the decisive points, on the OR-structure's decisiveness. -/
theorem errs_flip_local (c : Ac0DagN) (j t : Nat) (a : List Bool)
    (hjlen : j < c.gates.length) (hj : atIdx c.gates j = DagGateN.ref t)
    (hnc : noReadN c.gates j) :
    (evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a) ↔ decisiveAtN c j a :=
  evalDagN_flip_iff_decisive c j t a hjlen hj hnc

/-- The flip's exact locality, the other half: OFF the decisive points the
insertion changes NOTHING — the eval is preserved verbatim (the errs-set is
untouched there: the polarity propagates only through the decisive points). -/
theorem eval_unchanged_off_decisive (c : Ac0DagN) (j t : Nat) (a : List Bool)
    (hjlen : j < c.gates.length) (hj : atIdx c.gates j = DagGateN.ref t)
    (hnc : noReadN c.gates j) (hnd : ¬ decisiveAtN c j a) :
    evalDagN (notrefVariant c j t hjlen hj) a = evalDagN c a := by
  cases h1 : evalDagN c a with
  | false =>
    cases h2 : evalDagN (notrefVariant c j t hjlen hj) a with
    | false => rfl
    | true =>
      exact absurd ((evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mp
        (by rw [h2, h1]; simp)) hnd
  | true =>
    cases h2 : evalDagN (notrefVariant c j t hjlen hj) a with
    | true => rfl
    | false =>
      exact absurd ((evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mp
        (by rw [h2, h1]; simp)) hnd

/-- The pricing sketch's second conjunct, recovered exactly: at a decisive
point where the OR FIRES, the flipped gate's own disjunct is the firer. -/
theorem decisive_fires (c : Ac0DagN) (j : Nat) (a : List Bool)
    (hd : decisiveAtN c j a) (hT : evalDagN c a = true) :
    dagValOfN a c.gates j = true := by
  simp only [evalDagN] at hT
  rw [List.any_eq_true] at hT
  obtain ⟨m, hm, hmv⟩ := hT
  by_cases hmj : m = j
  · rw [← hmj]; exact hmv
  · exact absurd hmv (by rw [hd.right m hm hmj]; simp)

/-! ### 7. THE ERRS-SET POLARITY: the ON-point false-negatives and the
OFF-point false-positives, formalized, and the sign transform -/

/-- **THE ERR** (the N-DAG errs-set's pointwise form): the circuit errs at
`a` iff its eval disagrees with the point's label. -/
def errsAtN (c : Ac0DagN) (a : List Bool) : Prop := evalDagN c a ≠ satOfBits a

/-- **THE ON-POINT FALSE-NEGATIVE** (the errs-set's ON side): the label says
SAT, the circuit says FALSE. -/
def onErrN (c : Ac0DagN) (a : List Bool) : Prop :=
  satOfBits a = true ∧ evalDagN c a = false

/-- **THE OFF-POINT FALSE-POSITIVE** (the errs-set's OFF side): the label
says UNSAT, the circuit says TRUE. -/
def offErrN (c : Ac0DagN) (a : List Bool) : Prop :=
  satOfBits a = false ∧ evalDagN c a = true

/-- **THE N-DAG ERRS-SET** (`errsSetAC0`'s N-form): the points of cert where
the circuit's evaluation disagrees with the point's label. -/
def errsSetN (c : Ac0DagN) (cert : List (List Bool)) : List (List Bool) :=
  cert.filter (fun a => evalDagN c a != satOfBits a)

/-- Errs-set membership, forward. -/
theorem mem_errsSetN {cert : List (List Bool)} {c : Ac0DagN} {a : List Bool}
    (ha : a ∈ cert) (herr : evalDagN c a ≠ satOfBits a) :
    a ∈ errsSetN c cert := by
  refine List.mem_filter.mpr ⟨ha, ?_⟩
  show (evalDagN c a != satOfBits a) = true
  cases hb : evalDagN c a <;> cases hc : satOfBits a
  · rw [hb, hc] at herr; exact absurd rfl herr
  · rfl
  · rfl
  · rw [hb, hc] at herr; exact absurd rfl herr

/-- Errs-set membership, backward. -/
theorem errsSetN_mem {cert : List (List Bool)} {c : Ac0DagN} {a : List Bool}
    (h : a ∈ errsSetN c cert) : a ∈ cert ∧ evalDagN c a ≠ satOfBits a := by
  have hmem := List.mem_filter.mp h
  refine ⟨hmem.1, fun he => ?_⟩
  have hpb : (evalDagN c a != satOfBits a) = true := hmem.2
  rw [he] at hpb
  cases hc : satOfBits a <;> rw [hc] at hpb <;> exact absurd hpb (by simp)

/-- The Bool two-value bookkeeping the sign transforms consume. -/
theorem eq_of_ne_ne {x y z : Bool} (h1 : y ≠ x) (h2 : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- **THE ERRS-MEMBERSHIP INVERSION (PROVEN — the sign transform's core):**
at a flip point, the errs membership INVERTS: `c'` errs at `a` iff `c` does
not — the ON/OFF err directions' composition flips pointwise. -/
theorem errs_membership_inverts (c c' : Ac0DagN) (a : List Bool)
    (hflip : evalDagN c' a ≠ evalDagN c a) :
    (errsAtN c' a ↔ ¬ errsAtN c a) := by
  unfold errsAtN
  cases hv : evalDagN c a <;> cases h2 : evalDagN c' a <;>
    cases hl : satOfBits a <;> simp_all

/-- **THE ON-SIGN TRANSFORM (PROVEN — the polarity's per-sign form):** at a
flip point carrying an ON label, the ON-point false-negatives' membership
inverts: `c`'s false-negative becomes `c'`'s CLEAN, and `c`'s clean becomes
`c'`'s false-negative — the errs-set's ON side inverts under the notref. -/
theorem polarity_local_on (c c' : Ac0DagN) (a : List Bool)
    (hflip : evalDagN c' a ≠ evalDagN c a) (hlab : satOfBits a = true) :
    (onErrN c a ↔ ¬ onErrN c' a) := by
  unfold onErrN
  rw [hlab]
  cases hv : evalDagN c a <;> cases h2 : evalDagN c' a <;> simp_all

/-- **THE OFF-SIGN TRANSFORM (PROVEN):** at a flip point carrying an OFF
label, the OFF-point false-positives' membership inverts — the errs-set's OFF
side inverts under the notref, symmetrically. -/
theorem polarity_local_off (c c' : Ac0DagN) (a : List Bool)
    (hflip : evalDagN c' a ≠ evalDagN c a) (hlab : satOfBits a = false) :
    (offErrN c a ↔ ¬ offErrN c' a) := by
  unfold offErrN
  rw [hlab]
  cases hv : evalDagN c a <;> cases h2 : evalDagN c' a <;> simp_all

/-! ### 8. THE POLARITY-COLLAPSE FALSIFIER (stated, not fired) -/

/-- **THE POLARITY-COLLAPSE FALSIFIER'S SHAPE:** a notref-insertion `c'` of
`c` whose decisive-point set covers ALL the certificate's points — every cert
point is decisive for SOME notref (the one realizing `c'`; the no-consumer
side condition rides the witness data). Under a collapse the errs directions
FULLY swap: the errs-set's ON/OFF composition inverts
(`polarity_falsifier_shape`, `errsSetN_falsifier`,
`polarity_falsifier_onoff`). WHETHER a collapse FIRES on the toy windows' data
is a data question, NOT banked here — this is the falsifier's SHAPE. -/
def polarityCollapse (c c' : Ac0DagN) (cert : List (List Bool)) : Prop :=
  ∃ (j t : Nat) (hjlen : j < c.gates.length)
    (hj : atIdx c.gates j = DagGateN.ref t) (_ : noReadN c.gates j),
    c' = notrefVariant c j t hjlen hj ∧ ∀ a ∈ cert, decisiveAtN c j a

/-- **THE FALSIFIER'S SHAPE (PROVEN):** a polarity collapse inverts the errs
membership on the WHOLE certificate — the resistance statement's form breaks:
the errs-set the certificate machinery reads (the cover condition's
`errsSetAC0`-analogue input) becomes the complement, silently. -/
theorem polarity_falsifier_shape (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    ∀ a ∈ cert, errsAtN c' a ↔ ¬ errsAtN c a := by
  obtain ⟨j, t, hjlen, hj, hnc, hc'eq, hdc⟩ := hcol
  rw [hc'eq]
  intro a ha
  have hflip : evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a :=
    (evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mpr (hdc a ha)
  exact errs_membership_inverts c (notrefVariant c j t hjlen hj) a hflip

/-- The filter congruence (the set-level falsifier's tool). -/
theorem filter_congr' {α : Type} (p q : α → Bool) : ∀ (l : List α),
    (∀ x ∈ l, p x = q x) → l.filter p = l.filter q := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hpx : p x = q x := h x (by simp)
    cases hpx' : p x with
    | true =>
      have hqx : q x = true := by rw [← hpx]; exact hpx'
      rw [List.filter_cons_of_pos hpx', List.filter_cons_of_pos hqx,
        ih (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))]
    | false =>
      have hqx : q x = false := by rw [← hpx]; exact hpx'
      rw [List.filter_cons_of_neg (by rw [hpx']; simp),
        List.filter_cons_of_neg (by rw [hqx]; simp),
        ih (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))]

theorem bne_flip (x z : Bool) : (x != z) = ((!x) == z) := by
  cases x <;> cases z <;> rfl

/-- **THE FALSIFIER'S SET-LEVEL FORM (PROVEN — the silent break, banked):**
under a polarity collapse, the variant's errs-set IS the pre-insertion
circuit's CLEAN-set (the filter of the label-agreement). THE FORM BREAKS
SILENTLY: the cover condition the condition-F machinery consumes reads the
errs-set as its input; after the insertion it silently reads the COMPLEMENT —
the certificate's ON/OFF structure the mixed certificates are built on
(the corrected invariant's whole point) has inverted, and the resistance
statement's form no longer says what it said. -/
theorem errsSetN_falsifier (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    errsSetN c' cert = cert.filter (fun a => evalDagN c a == satOfBits a) := by
  obtain ⟨j, t, hjlen, hj, hnc, hc'eq, hdc⟩ := hcol
  rw [hc'eq]
  simp only [errsSetN]
  refine filter_congr' _ _ cert (fun a ha => ?_)
  have hflip : evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a :=
    (evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mpr (hdc a ha)
  have hneg : evalDagN (notrefVariant c j t hjlen hj) a = !(evalDagN c a) := by
    cases h1 : evalDagN c a with
    | false =>
      cases h2 : evalDagN (notrefVariant c j t hjlen hj) a with
      | false => exact absurd (h2.trans h1.symm) hflip
      | true => rfl
    | true =>
      cases h2 : evalDagN (notrefVariant c j t hjlen hj) a with
      | false => rfl
      | true => exact absurd (h2.trans h1.symm) hflip
  show (evalDagN (notrefVariant c j t hjlen hj) a != satOfBits a)
     = (evalDagN c a == satOfBits a)
  rw [hneg, bne_flip, Bool.not_not]

/-- The falsifier's membership form (the pointwise reading of the set-level
break). -/
theorem errsSetN_falsifier_mem (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    ∀ a ∈ cert, (a ∈ errsSetN c' cert ↔ a ∉ errsSetN c cert) := by
  intro a ha
  obtain ⟨j, t, hjlen, hj, hnc, hc'eq, hdc⟩ := hcol
  rw [hc'eq]
  have hflip : evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a :=
    (evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mpr (hdc a ha)
  constructor
  · intro h
    obtain ⟨_, hne⟩ := errsSetN_mem h
    have hcx : evalDagN c a = satOfBits a := eq_of_ne_ne hflip hne
    intro hC
    obtain ⟨_, hneC⟩ := errsSetN_mem hC
    exact hneC hcx
  · intro h
    have hcx : evalDagN c a = satOfBits a := by
      by_contra hne
      exact h (mem_errsSetN ha hne)
    refine mem_errsSetN ha ?_
    rw [← hcx]
    exact hflip

/-- **THE FALSIFIER'S ON/OFF-SPLIT FORM (PROVEN — the load-bearing break):**
under a polarity collapse the ON-point false-negatives' membership inverts on
every ON point of cert, and the OFF-point false-positives' membership inverts
on every OFF point — the certificate's ON/OFF composition (the mixed
certificates' whole point) INVERTS. A resistance statement whose proof reads
the errs-set's ON/OFF split now reads the inverted split — the silent break
the falsifier names. -/
theorem polarity_falsifier_onoff (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    (∀ a ∈ cert, satOfBits a = true → (onErrN c a ↔ ¬ onErrN c' a))
    ∧ (∀ a ∈ cert, satOfBits a = false → (offErrN c a ↔ ¬ offErrN c' a)) := by
  obtain ⟨j, t, hjlen, hj, hnc, hc'eq, hdc⟩ := hcol
  rw [hc'eq]
  refine ⟨?_, ?_⟩
  · intro a ha hlab
    have hflip : evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a :=
      (evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mpr (hdc a ha)
    exact polarity_local_on c (notrefVariant c j t hjlen hj) a hflip hlab
  · intro a ha hlab
    have hflip : evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a :=
      (evalDagN_flip_iff_decisive c j t a hjlen hj hnc).mpr (hdc a ha)
    exact polarity_local_off c (notrefVariant c j t hjlen hj) a hflip hlab

/-! ### 9. THE NOTREF EXHIBIT (kernel-checked, concrete): the eighth operator
at work — a leaf's value, negated at the composition's input side -/

/-- The exhibit's leaf: a single-wire gate computing the wire's identity. -/
def notrefEx_g0 : MidRich := MidRich.mk [0] [false, true] (by norm_num) (by simp)

/-- **THE NOTREF EXHIBIT**: two gates — the leaf (the identity on wire 0) and
`notref 0` (THE INTERNAL NOT'S ATOM: the negated reference to the leaf) —
with the top reading only the notref. The circuit's eval is the leaf's value
NEGATED: the internal NOT's formal appearance, at zero extra slots (the
notref counts once, like a ref). -/
def notrefEx : Ac0DagN :=
  Ac0DagN.mk [DagGateN.leaf notrefEx_g0, DagGateN.notref 0] [1]
    (by
      intro k hk
      simp at hk
      rcases hk with rfl | rfl <;> decide)
    (by
      intro i hi k hcase
      cases i with
      | zero =>
        rw [show atIdx [DagGateN.leaf notrefEx_g0, DagGateN.notref 0] 0
              = DagGateN.leaf notrefEx_g0 from rfl] at hcase
        rcases hcase with h | h
        · exact DagGateN.noConfusion h
        · exact DagGateN.noConfusion h
      | succ i' =>
        cases i' with
        | zero =>
          rw [show atIdx [DagGateN.leaf notrefEx_g0, DagGateN.notref 0] 1
                = DagGateN.notref 0 from rfl] at hcase
          rcases hcase with h | h
          · exact DagGateN.noConfusion h
          · injection h with h'
            omega
        | succ i'' =>
          rw [List.length_cons, List.length_cons, List.length_nil] at hi
          omega)

theorem notrefEx_size : dagSizeN notrefEx = 2 := rfl

/-- The exhibit's lookup at the leaf: the fold resolves the leaf to the wire's
bit. -/
theorem notrefEx_lookup (a : List Bool) :
    dagLookupN a notrefEx.gates 0 (fun _ => false) 0 = a.getD 0 false := by
  have e : dagLookupN a notrefEx.gates 0 (fun _ => false)
      = dagLookupN a [DagGateN.leaf notrefEx_g0, DagGateN.notref 0] 0
          (fun _ => false) := rfl
  have hid : midEvalR notrefEx_g0 a = a.getD 0 false := by
    show notrefEx_g0.tt.getD (patIdx notrefEx_g0.wires a) false = a.getD 0 false
    rw [show notrefEx_g0.wires = [0] from rfl, show notrefEx_g0.tt = [false, true] from rfl]
    cases hh : a.getD 0 false <;>
      rw [show patIdx [0] a = (if a.getD 0 false then 1 else 0) * 2 ^ 0 + 0 from rfl, hh] <;>
      simp
  rw [e]
  simp [dagLookupN, dagGateValN, B5H.updF, hid]

/-- The exhibit's eval: the internal NOT, computed — the circuit says NOT the
leaf's bit, at the notref's zero-bit price. -/
theorem notrefEx_eval (a : List Bool) : evalDagN notrefEx a = !(a.getD 0 false) := by
  have h1 : atIdx notrefEx.gates 1 = DagGateN.notref 0 := rfl
  have hlook := notrefEx_lookup a
  show notrefEx.outs.any (fun m => dagValOfN a notrefEx.gates m) = !(a.getD 0 false)
  rw [show notrefEx.outs = [1] from rfl, B5G.any_singleton 1
    (fun m => dagValOfN a notrefEx.gates m)]
  show dagValOfN a notrefEx.gates 1 = !(a.getD 0 false)
  unfold dagValOfN
  rw [h1]
  show (!(dagLookupN a notrefEx.gates 0 (fun _ => false) 0)) = !(a.getD 0 false)
  rw [hlook]

/-! ### 10. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- the notref encoding (`DagGateN` = leaf | ref | notref, `DagWfN` — the
  strictly-earlier order carried — `noReadN`, `Ac0DagN`, the resolution fold
  `dagLookupN`, `evalDagN`, `dagSizeN`);
- the ZERO-BIT PRICE (`notref_val_flip`, `notref_no_support`,
  `notref_eighth_operator`, `notrefVariant_size`): the notref's description
  price = the ref's price (the target's naming); the negation's operator cost
  is ZERO in the Bool circuit model — WHICH IS EXACTLY WHY IT IS THE EIGHTH
  OPERATOR AND NOT A BOND (Fig 5 :56 banked; Fig 12 :100-101: a bond that
  costs nothing carries nothing — the flip is priced by its consequences,
  not its bits);
- the FLIP ENGINE (`lookupN_flip_head`, `lookupN_flip`): the notref-insertion
  negates the resolution EXACTLY at one index (under the no-consumer side
  condition `noReadN` — the locality's honest price), and the value relation
  `valOfN_variant` carries the single flipped disjunct to the top OR;
- the OR-KERNEL `any_flip_iff_decisive` (the Bool OR's flip-iff-decisive,
  exact both halves) and the LOCALITY THEOREM `errs_flip_local` (the err at
  `a` flips IFF the gate `j`'s value was decisive at `a`; OFF the decisive
  points the eval is unchanged, `eval_unchanged_off_decisive`; the sketch's
  "fires" conjunct recovered on the OR-true half, `decisive_fires`);
- the errs-set polarity formalized (`errsAtN`, `onErrN` — the ON-point
  false-negatives, `offErrN` — the OFF-point false-positives, `errsSetN`
  with both membership directions) and the SIGN TRANSFORM
  (`errs_membership_inverts`, `polarity_local_on`, `polarity_local_off`):
  the err's direction at a fixed point is pinned by the label; what moves is
  WHICH points err — the certificate's ON/OFF composition inverts;
- the POLARITY-COLLAPSE FALSIFIER'S SHAPE (`polarityCollapse`,
  `polarity_falsifier_shape`, `errsSetN_falsifier`, `errsSetN_falsifier_mem`,
  `polarity_falsifier_onoff`): a collapse inverts the errs membership on the
  whole certificate; in the set-level form the variant's errs-set IS the
  pre-insertion circuit's clean-set — the cover condition's input silently
  becomes the complement, and the ON/OFF split the mixed certificates are
  built on inverts;
- the exhibit `notrefEx` (+ `notrefEx_lookup`, `notrefEx_eval`,
  `notrefEx_size`): the internal NOT's concrete, kernel-checked appearance at
  the notref's zero-bit price.

**WHAT STAYS OPEN (named, not discharged):**
- whether a polarity collapse FIRES on the toy windows' data — a data
  question (the runs), never banked as a proof here;
- the no-consumer side condition `noReadN` is the locality's honest price: a
  notref insertion at a gate OTHER gates read propagates through the
  consumers' chains, and the single-disjunct story no longer describes the
  flip — the multi-flip polarity transform is a separate layer;
- the falsifier's shape is banked as a SHAPE: no claim that the resistance
  statements of any banked rung actually break, and no construction of a
  collapse over any certificate.

**Toy-and-filter work only; every definition above is a FILTER on the
receipts, never a claim about SAT or circuits. NO P = NP claim and NO P != NP
claim anywhere in this file or downstream.**
-/

end B5O
