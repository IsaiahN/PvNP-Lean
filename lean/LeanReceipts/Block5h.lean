import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5f
import LeanReceipts.Block5g
import Mathlib.Tactic

/-!
# B5H / S3-D2 — THE SHARING'S INTRODUCTION: the first genuinely circuit-shaped class, and the crossing's honest test

The S3-D2 session (per `record/data/bridge_s3_pricing_paper_form.md` §5-D2: "a
two-gate DAG whose gate-1 output feeds gate-2 ... THE ERRS-TRANSFER'S HONEST
TEST: does condition F survive without `rich_decomp`'s cons shape, via a cut
decomposition?"; and §2(b): the fan-out sharing, the cons decomposition FALSE
in general at S3, the topological-cut replacement named). S3-D1's bank
(Block5g) established the surprise: the truth-table-gate depth does NOT widen
the class (`d4GateEval_eq_midEvalR` — every D4 gate is functionally a flat
gate; the composition's first layer is PRICED via `d4InnerBudget`, not
widening). The genuinely new S3 content is THE SHARING — and this session
formalizes the crossing's test.

## §A. THE DAG ENCODING (the fan-out sharing, formalized honestly)

`DagGate` = a leaf `leaf (g : MidRich)` — the flat truth-table form,
S2-compatible verbatim (the gate chooses distinct wires and a table of length
`2 ^ |wires|`, and evaluates by the banked `midEvalR`) — OR a reference
`ref (j : Nat)` — THE SHARING'S ATOM: the gate's value = the j-th earlier
gate's value, consumed at ZERO extra size (a `ref` gate is a pure wire into
the referenced gate's output). The references are ABSOLUTE indices into the
circuit's gate list.

`Ac0Dag` = `(gates : List DagGate, outs : List Nat)` with the two structural
constraints: `houtb` — every out index is in bounds (`< gates.length`), and
`hwf` — every `ref j` occurring at gate index `i` has `j < i` (the references
point STRICTLY EARLIER: the gates are in topological order, so the values
resolve; a `ref` at index 0 would dangle below the list and is excluded by
form). The eval: each gate's value is resolved left-to-right (the running
lookup `dagLookup` of the already-computed values, threaded through the fold),
and the circuit's eval is the top OR over the designated output list `outs`,
each out resolved through the ref-structure.

THE SIZE: `dagSize c` = the GATE COUNT — the SHARED gates counted ONCE (a
gate feeding many consumers appears once in `gates` and is referenced many
times). This is the sharing's power: size stops decomposing by cons, because
removing a shared gate does not leave an s-gate DAG computing the rest — its
consumers' wires dangle.

## §B. THE CROSSING'S TEST (the session's core, what banks here)

(a) **THE NO-CONS-DECOMPOSITION THEOREM (PROVEN, the kernel-checked
exhibit).** The S2 class is formula-shaped: `rich_decomp` (PROVEN in Block5f)
says every (s+1)-gate object IS one head gate + an exactly-s rest. The DAG
cons form `ConsFormDag` translates that: the gate list = a head gate consed
onto the SHIFTED image (`shiftDag`, refs pushed one later — prepending a gate
shifts absolute indices) of an exactly-s-gate DAG's gate list, and the outs =
the head plus the shifted outs. The exhibit `sharedEx` — three gates `leaf g₀,
ref 0, ref 0` with outs `[1, 2]`: ONE shared gate feeding TWO consumers
through the gate-wires — admits NO cons decomposition at any s: the tail's
refs point AT INDEX 0 (the head), and a shifted image's refs point at index
≥ 1, so the equation `tail = shiftImage(rest.gates)` is impossible. THE
MECHANISM: the consumers' resolution chains run THROUGH the head; removing
the head leaves the sharing edges dangling below the list — exactly the
pricing's "the shared gate appears in BOTH consumers' resolution chains".

(b) **THE (F)-PAIR FORM'S BREAKAGE (the honest test, banked as a REFUTATION
exhibit).** The S0/S2 condition-F pair form ((the new gate) + (the rest of
exactly s terms)) relies on the cons shape. The cut-form candidate
`defPairFdag` replaces the cons by the TOPOLOGICAL CUT: the cut `S` is a set
of gate indices of the whole DAG (the would-be new gates); the CUT-RESIDUAL
`evalDagCut S c a` is the DAG's eval with the cut gates' values FORCED FALSE,
the forcing PROPAGATED through every consumer's resolution (the honest
in-context rest: a consumer of a cut gate reads false); the size bookkeeping
counts the NON-cut gates. The errs-set `errsSetDagCut` and the cover
`coversEdag` mirror `errsSetAC0` / `coversE3` mechanically. THE TEST'S
OUTCOME (kernel-checked): the S2 backward direction's exact form — cover +
the two glosses → the pair defeats — is REFUTED at the DAG cut form. The
exhibit `cutTransfer_breaks`: the cut's gate is NOT WIRED to the top (its
value reaches the top only through consumers, and here through none), so the
cut FIRES on the certificate's ON point while the circuit says FALSE: cover
holds, both glosses hold (vacuously or by the point's own label), and the
defeats clause FAILS. WHAT BREAKS, NAMED: the S2 transfer's pointwise
identity `evalRich_pairCirc` (the pair's eval = the head's value OR the
rest's value, two INDEPENDENT evals) has no cut analogue — the cut's
contribution reaches the top only THROUGH THE TOPOLOGY (the consumers'
chains), so a wiring/reachability side condition, which has NO S2
counterpart, is missing from the candidate. This is the banked negative that
prices Route B's geometry honestly (the pricing's §2(b) falsifier shape: an
(F)-pair-shaped attack where no cons-or-cut decomposition at exact size
carries the S2 machinery over).

## §C. THE HONESTY

This session banks the CROSSING'S TEST, not a claim: the no-cons-decomposition
theorem + the cut-form candidate's refutation are the S3-D2 deliverables; the
resistance side (whether the witness-set certificate survives the cut
replacement) is the OPEN question the pricing named — carried as the
documented open item in §E. NO P vs NP CLAIM ANYWHERE: there is NO P = NP
claim and NO P != NP claim of any kind here or downstream. Every definition
below is a FILTER on the receipts and the rows, never a claim about SAT or
circuits. A rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5H

/-! ### 0. THE DAG GATE AND THE WELL-FORMEDNESS (the sharing edge's form) -/

/-- **THE DAG GATE**: either the flat truth-table form (`leaf g`, a banked
`MidRich` — S2-compatible verbatim) or the REFERENCE (`ref j` — THE SHARING'S
ATOM: the gate's value = the j-th gate's value, an ABSOLUTE index into the
circuit's gate list, consumed at zero extra size). -/
inductive DagGate : Type where
  | leaf : MidRich → DagGate
  | ref : Nat → DagGate

deriving instance Inhabited for DagGate

/-- The gate's reading-support: a leaf reads its wire support (the banked
S2 form); a ref reads NO input wires (it is a pure wire into an earlier
gate's output). The engine's lock rides this. -/
def gateWires : DagGate → List Nat
  | .leaf g => g.wires
  | .ref _ => []

/-- The gate's index content: a leaf contributes no reference, a `ref j`
contributes `j` — the counting instrument for the sharing predicate. -/
def refTargets : DagGate → List Nat
  | .leaf _ => []
  | .ref j => [j]

/-- **THE DAG WELL-FORMEDNESS**: every `ref j` occurring at gate index `i`
points STRICTLY EARLIER (`j < i`) — the gates are in topological order (the
values resolve left-to-right; a `ref` at index 0 would dangle below the list
and is excluded by form). -/
def DagWf (gs : List DagGate) : Prop :=
  ∀ (i : Nat), i < gs.length → ∀ j : Nat, atIdx gs i = DagGate.ref j → j < i

/-- **THE SHIFT** (the cons form's re-indexing): prepending a gate shifts
every absolute index one later, so the cons form's rest carries its refs
shifted — a leaf stays a leaf, a `ref j` becomes `ref (j + 1)`. -/
def shiftDag : DagGate → DagGate
  | .leaf g => .leaf g
  | .ref j => .ref (j + 1)

/-- **THE SHARING PREDICATE (FILTER, computable):** some gate index `j` is
referenced by at least two gate positions — one gate's output feeding
multiple consumers THROUGH THE GATE-WIRES. -/
def dagSharedWires (gs : List DagGate) : Prop :=
  ∃ j : Nat, 2 ≤ (gs.flatMap refTargets).count j

/-! ### 1. THE DAG CIRCUIT: the encoding, the resolution, the eval -/

/-- **THE DAG CIRCUIT (the first genuinely circuit-shaped class)**: the gates
list (shared gates counted ONCE), the designated output list `outs` (the top
OR's disjuncts, absolute indices), the out-bounds and the well-formedness. -/
structure Ac0Dag : Type where
  gates : List DagGate
  outs : List Nat
  houtb : ∀ j ∈ outs, j < gates.length
  hwf : DagWf gates

/-- **THE DAG SIZE** = the GATE COUNT — the SHARED gates counted ONCE (the
sharing's power: the measure does not decompose by cons). -/
def dagSize (c : Ac0Dag) : Nat := c.gates.length

/-- One gate's resolved value given the running lookup `f` of the
already-computed values (absolute indexing): a leaf evaluates by the banked
`midEvalR`; a `ref j` IS the lookup — the sharing edge, the pure wire. -/
def dagGateVal (G : DagGate) (a : List Bool) (f : Nat → Bool) : Bool :=
  match G with
  | .leaf g => midEvalR g a
  | .ref j => f j

theorem dagGateVal_leaf (g : MidRich) (a : List Bool) (f : Nat → Bool) :
    dagGateVal (DagGate.leaf g) a f = midEvalR g a := rfl

theorem dagGateVal_ref (j : Nat) (a : List Bool) (f : Nat → Bool) :
    dagGateVal (DagGate.ref j) a f = f j := rfl

/-- The lookup update: record gate `i`'s value `v` (absolute indexing). -/
def updF (f : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool :=
  fun j => if j = i then v else f j

theorem updF_congr (f f' : Nat → Bool) (i : Nat) (v v' : Bool)
    (hfeq : f = f') (hveq : v = v') : updF f i v = updF f' i v' := by
  rw [hfeq, hveq]

/-- **THE VALUES RESOLUTION (a plain fold, left-to-right):** `dagLookup a gs
off f` threads the running lookup through the gates in order; `off` is the
ABSOLUTE index of the head gate, and `f` is the lookup of the gates before
`off` (absolute indexing; the top-level call starts at `off = 0` with the
junk lookup — well-formedness guarantees no `ref` is ever read past the
computed prefix). -/
def dagLookup (a : List Bool) :
    List DagGate → Nat → (Nat → Bool) → (Nat → Bool)
  | [], _, f => f
  | G :: rest, off, f =>
    dagLookup a rest (off + 1) (updF f off (dagGateVal G a f))

theorem dagLookup_cons (a : List Bool) (G : DagGate) (gs : List DagGate)
    (off : Nat) (f : Nat → Bool) :
    dagLookup a (G :: gs) off f
      = dagLookup a gs (off + 1) (updF f off (dagGateVal G a f)) := rfl

/-- A gate's value: the gate at index `i`, resolved against the FULL
lookup — for a well-formed list, the full lookup already holds every
earlier gate's value (the resolution only ever reads strictly-earlier
indices), so the full lookup resolves gate `i` exactly. -/
def dagValOf (a : List Bool) (gs : List DagGate) (i : Nat) : Bool :=
  dagGateVal (atIdx gs i) a (dagLookup a gs 0 (fun _ => false))

/-- **THE DAG'S EVALUATION**: the top OR over the designated outs, each
resolved through the ref-structure. -/
def evalDag (c : Ac0Dag) (a : List Bool) : Bool :=
  c.outs.any (fun j => dagValOf a c.gates j)

/-- **THE GATE-WIRE CONGRUENCE'S ACCUMULATOR FORM (PROVEN, the S3-D2
statement's named engine re-derivation):** two inputs agreeing on every leaf
gate's wires give IDENTICAL resolutions — the per-gate half (a leaf's
`midEvalR` agrees by the banked S2 engine `midEvalR_congr`) composes through
the accumulator: gate-1's output agreement makes the lookup update agree,
hence gate-2's ref-resolution agrees. NO well-formedness needed: the
congruence rides the lookups' equality, not the indices' bounds. -/
theorem dagLookup_congr (a p : List Bool) : ∀ (gs : List DagGate) (off : Nat)
    (f f' : Nat → Bool), f = f' →
    (∀ G ∈ gs, ∀ i ∈ gateWires G, a.getD i false = p.getD i false) →
    dagLookup a gs off f = dagLookup p gs off f' := by
  intro gs
  induction gs with
  | nil => intro _ _ _ hfeq _; exact hfeq
  | cons G gs' ih =>
    intro off f f' hfeq hlock
    have hG : ∀ i ∈ gateWires G, a.getD i false = p.getD i false :=
      hlock G (by simp)
    cases G with
    | leaf g =>
      have hval : midEvalR g a = midEvalR g p :=
        B5F.midEvalR_congr g a p (fun i hi => hG i hi)
      show dagLookup a gs' (off + 1) (updF f off (midEvalR g a))
          = dagLookup p gs' (off + 1) (updF f' off (midEvalR g p))
      rw [hval, hfeq]
      exact ih (off + 1) _ _ rfl
        (fun GG hGG i hi => hlock GG (by rw [List.mem_cons]; exact Or.inr hGG) i hi)
    | ref j =>
      show dagLookup a gs' (off + 1) (updF f off (f j))
          = dagLookup p gs' (off + 1) (updF f' off (f' j))
      rw [hfeq]
      exact ih (off + 1) _ _ rfl
        (fun GG hGG i hi => hlock GG (by rw [List.mem_cons]; exact Or.inr hGG) i hi)

/-- **THE GATE-WIRE TRANSFER ENGINE AT THE DAG, PROVEN (the sharing's
congruence, `evalRich_congr_head`'s DAG mirror):** a DAG circuit whose every
LEAF gate reads only wires `< h` evaluates identically on two inputs
agreeing on the first `h` bits — agreement on the input wires forces
agreement on each leaf's output, hence (through the sharing edges, the
accumulator) on every ref's resolution, hence on the top OR. THE S3-D2
STATEMENT'S ENGINE HALF, BANKED: the congruence survives the fan-out
sharing. -/
theorem evalDag_congr_leaf (h : Nat) (a p : List Bool) (c : Ac0Dag)
    (hagree : ∀ i : Nat, i < h → a.getD i false = p.getD i false)
    (hlock : ∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < h) :
    evalDag c a = evalDag c p := by
  cases c with
  | mk gs outs hb hw =>
    have hlook : dagLookup p gs 0 (fun _ => false) = dagLookup a gs 0 (fun _ => false) :=
      (dagLookup_congr a p gs 0 _ _ rfl
        (fun G hG i hi => hagree _ (hlock G hG i hi))).symm
    show outs.any (fun j => dagGateVal (atIdx gs j) a (dagLookup a gs 0 (fun _ => false)))
        = outs.any (fun j => dagGateVal (atIdx gs j) p (dagLookup p gs 0 (fun _ => false)))
    rw [hlook]
    refine B5G.any_congr (fun j => dagGateVal (atIdx gs j) a (dagLookup a gs 0 (fun _ => false)))
      (fun j => dagGateVal (atIdx gs j) p (dagLookup a gs 0 (fun _ => false))) outs ?_
    intro j hj
    have hbnd : j < gs.length := hb j hj
    have hmem : atIdx gs j ∈ gs := atIdx_mem gs j hbnd
    cases hG : atIdx gs j with
    | leaf g =>
      have hgm : DagGate.leaf g ∈ gs := by rw [← hG]; exact hmem
      have hlk : ∀ i ∈ g.wires, i < h := hlock (DagGate.leaf g) hgm
      show midEvalR g a = midEvalR g p
      exact B5F.midEvalR_congr g a p (fun i hi => hagree _ (hlk i hi))
    | ref k => rfl

/-! ### 2. THE CONS FORM AT THE DAG (the S2 decomposition's honest
translation) AND THE NO-CONS-DECOMPOSITION THEOREM -/

/-- **THE DAG CONS FORM** (the honest translation of `rich_decomp`'s
`g :::: rest`): the head gate sits at index 0; the rest's gates carry the
SHIFT (`shiftDag` — prepending the head shifts every absolute index one
later, so the rest's refs re-target its own gates); the outs = the head
(index 0 — at S2 the head IS a top disjunct) plus the rest's outs shifted.
THE HEAD'S FORM: well-formedness would force a `ref`-head to dangle (a ref
at index 0 has no earlier gate to read), so the honest head is the leaf —
the new truth-table gate, exactly as at S2 the (F)-pair's gadget is a fresh
`MidRich`; the theorem below states the form for an ARBITRARY head gate
(the honest maximal statement) and the refutation covers all heads at
once, because the equation itself forces the head to be the exhibit's
leaf. -/
def ConsFormDag (c : Ac0Dag) (s : Nat) (G : DagGate) (rest : Ac0Dag) : Prop :=
  dagSize rest = s ∧
  c.gates = G :: rest.gates.map shiftDag ∧
  c.outs = 0 :: rest.outs.map (fun j => j + 1)

/-- The shift's image never contains a `ref 0`: a shifted gate is a leaf or
a `ref` with index ≥ 1 — the list-structural fact the no-cons theorem
consumes. -/
theorem shiftDag_ne_ref0 : ∀ (G : DagGate), shiftDag G ≠ DagGate.ref 0 := by
  intro G
  cases G with
  | leaf _ => intro h; exact DagGate.noConfusion h
  | ref j =>
    intro h
    simp only [shiftDag] at h
    injection h with h'
    omega

theorem shiftImage_no_ref0 : ∀ (gs : List DagGate) (G : DagGate),
    G ∈ gs.map shiftDag → G ≠ DagGate.ref 0 := by
  intro gs G hG h0
  obtain ⟨x, _, hxe⟩ := List.mem_map.mp hG
  rw [← hxe] at h0
  exact shiftDag_ne_ref0 x h0

/-- The exhibit's shared gate: a truth-table gate over wires `[0, 1]` (any
leaf will do — the sharing is topological, not functional). -/
def sharedEx_g0 : MidRich :=
  MidRich.mk [0, 1] [false, true, false, false] (by norm_num) (by simp)

theorem sharedEx_g0_wires : sharedEx_g0.wires = [0, 1] := rfl
theorem sharedEx_g0_tt : sharedEx_g0.tt = [false, true, false, false] := rfl

/-- **THE SHARED EXHIBIT (the crossing's concrete object, kernel-checked):**
three gates — the leaf `g₀` (the SHARED gate), and TWO consumers, each a
`ref 0` into the shared gate — with outs `[1, 2]` (the top OR over the two
consumers). ONE gate's output feeds TWO consumers through the gate-wires;
the shared gate is counted ONCE in the measure (`dagSize sharedEx = 3`). -/
def sharedEx : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0] [1, 2]
    (by
      intro j hj
      have hlen : ([DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0] : List DagGate).length
          = 3 := rfl
      rw [hlen]
      simp at hj
      rcases hj with rfl | rfl <;> omega)
    (by
      intro i hi j hj
      have hlen : ([DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0] : List DagGate).length
          = 3 := rfl
      rw [hlen] at hi
      cases i with
      | zero =>
        rw [show atIdx [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0] 0
            = DagGate.leaf sharedEx_g0 from rfl] at hj
        exact DagGate.noConfusion hj
      | succ i' =>
        cases i' with
        | zero =>
          rw [show atIdx [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0] ((0 : Nat) + 1)
              = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega
        | succ i'' =>
          have hi0 : i'' = 0 := by omega
          subst hi0
          rw [show atIdx [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0]
                ((0 : Nat) + 1 + 1) = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega)

/-- The exhibit IS shared: gate index 0 is referenced by the two consumers. -/
theorem sharedEx_shared : dagSharedWires sharedEx.gates := ⟨0, by rfl⟩

/-- The exhibit's size: the shared gate is counted ONCE — three gates. -/
theorem sharedEx_size : dagSize sharedEx = 3 := rfl

/-- **THE NO-CONS-DECOMPOSITION THEOREM (PROVEN — the crossing's
kernel-checked exhibit, the exact negation of `rich_decomp`'s S2 form):**
the shared exhibit admits NO cons decomposition at ANY rung `s` — for every
head gate `G` and every exactly-s-gate DAG `rest`, `sharedEx` is not of the
cons form. THE MECHANISM: the cons equation forces the exhibit's tail
`[ref 0, ref 0]` to be the shifted image of `rest`'s gates, but a shifted
image never contains `ref 0` — the consumers' resolution chains run THROUGH
the head, so removing the head leaves the sharing edges dangling below the
list. THE SHARING IS EXACTLY WHAT KILLS THE CONS SHAPE. -/
theorem no_cons_decomp : ∃ (c : Ac0Dag), dagSharedWires c.gates ∧
    ∀ (s : Nat) (G : DagGate) (rest : Ac0Dag), dagSize rest = s →
      ¬ ConsFormDag c s G rest := by
  refine ⟨sharedEx, sharedEx_shared, ?_⟩
  intro s G rest hsize hcons
  unfold ConsFormDag at hcons
  obtain ⟨_, hgate, _⟩ := hcons
  -- the gate lists: [leaf g0, ref 0, ref 0] = G :: rest.gates.map shiftDag,
  -- so the tail [ref 0, ref 0] would have to be the shifted image
  injection hgate with _ htail
  have hmem : DagGate.ref 0 ∈ rest.gates.map shiftDag := by
    rw [← htail]
    simp
  exact shiftImage_no_ref0 rest.gates (DagGate.ref 0) hmem rfl

/-! ### 3. THE CUT-FORM CONDITION F (the honest replacement attempt) -/

/-- **THE CUT-RESOLVED LOOKUP (the topological cut's honest reading):**
`dagCutLookup a gs S off f` threads the running lookup through the gates in
order with the CUT gates' values FORCED FALSE, the forcing PROPAGATED
through every consumer's resolution (a consumer of a cut gate reads false
through the lookup). The cut `S` is a set of gate indices (absolute) of the
whole circuit. -/
def dagCutLookup (a : List Bool) :
    List DagGate → List Nat → Nat → (Nat → Bool) → (Nat → Bool)
  | [], _, _, f => f
  | G :: rest, S, off, f =>
    dagCutLookup a rest S (off + 1)
      (updF f off (cond (decide (off ∈ S)) false (dagGateVal G a f)))

/-- A gate's CUT-RESOLVED value: a cut gate reads FALSE (it is removed from
the rest's resolution); a non-cut gate resolves against the cut-lookup —
its consumers' chains through the cut read false. -/
def dagCutValOf (a : List Bool) (gs : List DagGate) (S : List Nat) (i : Nat) : Bool :=
  cond (decide (i ∈ S)) false (dagGateVal (atIdx gs i) a (dagCutLookup a gs S 0 (fun _ => false)))

/-- **THE CUT-RESIDUAL'S EVAL**: the DAG's eval with the cut gates' values
forced false (propagated); cut outs contribute their forced FALSE
automatically. This is "the rest alone", computed IN CONTEXT — the honest
in-context reading of the topological cut (a standalone rest does not
exist: the consumers' wires into the cut dangle, per §2's theorem). -/
def evalDagCut (S : List Nat) (c : Ac0Dag) (a : List Bool) : Bool :=
  c.outs.any (fun j => dagCutValOf a c.gates S j)

/-- **THE CUT'S RESOLVED CONTRIBUTION (the candidate's would-be cover
side):** the OR over the cut gates' TRUE values — at S2 the head's own
`midEvalR g a`; at the DAG the cut is a set, so the contribution is the OR
over the cut gates' own values. THE STATUS: this is the candidate's honest
guess at what plays the head's role; §4's exhibit shows the guess FAILS the
S2 transfer (the cut's value can be unwired to the top). -/
def cutPartVal (S : List Nat) (c : Ac0Dag) (a : List Bool) : Bool :=
  S.any (fun j => dagValOf a c.gates j)

/-- **THE DAG ERRS-SET OF THE CUT-RESIDUAL** (`errsSetAC0`'s cut-form mirror):
the points of cert where the cut-residual's evaluation disagrees with the
point's label. -/
def errsSetDagCut (S : List Nat) (c : Ac0Dag) (cert : List (List Bool)) :
    List (List Bool) :=
  cert.filter (fun a => evalDagCut S c a != satOfBits a)

/-- Errs-set membership, forward (mechanical mirror of `mem_errsSetAC0`). -/
theorem mem_errsSetDagCut {S : List Nat} {c : Ac0Dag} {cert : List (List Bool)}
    {a : List Bool} (ha : a ∈ cert) (herr : evalDagCut S c a ≠ satOfBits a) :
    a ∈ errsSetDagCut S c cert := by
  refine List.mem_filter.mpr ⟨ha, ?_⟩
  show (evalDagCut S c a != satOfBits a) = true
  cases hb : evalDagCut S c a <;> cases hc : satOfBits a
  · rw [hb, hc] at herr; exact absurd rfl herr
  · rfl
  · rfl
  · rw [hb, hc] at herr; exact absurd rfl herr

/-- Errs-set membership, backward (mechanical mirror). -/
theorem errsSetDagCut_mem {S : List Nat} {c : Ac0Dag} {cert : List (List Bool)}
    {a : List Bool} (h : a ∈ errsSetDagCut S c cert) :
    a ∈ cert ∧ evalDagCut S c a ≠ satOfBits a := by
  have hmem := List.mem_filter.mp h
  refine ⟨hmem.1, fun he => ?_⟩
  have hpb : (evalDagCut S c a != satOfBits a) = true := hmem.2
  rw [he] at hpb
  cases hc : satOfBits a <;> rw [hc] at hpb <;> exact absurd hpb (by simp)

/-- **THE CUT-FORM LABEL-COVER (the candidate's `coversE3` mirror):** the
cut's resolved contribution label-covers the cut-residual's errs-set — at
every point where the residual errs, the cut's own values FIRE exactly to
the point's label. THE HONEST TEST'S OBJECT: does this S2 cover form
transfer to the cut-resolved eval? §4's exhibit answers NO. -/
def coversEdag (S : List Nat) (c : Ac0Dag) (cert : List (List Bool)) : Prop :=
  ∀ a ∈ errsSetDagCut S c cert, cutPartVal S c a = satOfBits a

/-- **THE CUT-FORM SIZE BOOKKEEPING** (the candidate's `richSize rest = s`
mirror): the number of NON-cut gates is exactly `s` — the cut's gates are
the would-be new gates, the rest is what remains. -/
def cutRestSize (S : List Nat) (c : Ac0Dag) : Nat :=
  (List.range c.gates.length).filter (fun i => !decide (i ∈ S)) |>.length

/-- **defPairFdag — THE CUT-FORM CONDITION F (THE CANDIDATE, stated never
claimed):** the cut `S` (a set of gate indices — the would-be new gates),
the whole DAG `c`, the rung `s`: the non-cut gates number exactly `s` (the
size bookkeeping), and the whole circuit DEFEATS cert. This is the honest
attempt at the topological-cut replacement the pricing named — the pair
form without the cons shape. -/
def defPairFdag (cert : List (List Bool)) (s : Nat) (S : List Nat) (c : Ac0Dag) : Prop :=
  cutRestSize S c = s ∧ ∀ a ∈ cert, evalDag c a = satOfBits a

/-! ### 4. THE CROSSING'S TEST, PART 2: THE CUT-FORM TRANSFER'S REFUTATION
(the honest test's outcome, kernel-checked) -/

/-!
THE S2 BACKWARD DIRECTION (`B5F.coversE3_defeats_of_noOver`): cover + the two
glosses → the pair defeats cert. Its proof rides the POINTWISE IDENTITY
`evalRich_pairCirc` — the pair's eval = the head's value OR the rest's value,
TWO INDEPENDENT evals — plus the dichotomy at each point: the head fires to
the label, or the rest was already correct.

THE DAG CUT-FORM ATTEMPT: does `coversEdag S c cert` + the two glosses
(no over-coverage on the FALSE points where the residual is already false;
no unrepairable OFF-err in the residual's errs-set) imply `defPairFdag`'s
defeats clause (`∀ a ∈ cert, evalDag c a = satOfBits a`)?

THE OUTCOME (banked below, kernel-checked): NO. The exhibit: the cut's gate
is NOT WIRED to the top — its value reaches the top only through consumers'
chains, and in the exhibit through NONE — so the cut FIRES on the
certificate's ON point while the circuit says FALSE. Cover holds (the cut's
value = the point's label), both glosses hold (the cert's only point has a
TRUE label, so the no-over gloss is vacuous, and the errs-set's only member
is that same ON point), and the defeats clause FAILS. WHAT BREAKS, NAMED:
the S2 identity's two-sidedness has no cut analogue — the cut's contribution
reaches the top only THROUGH THE TOPOLOGY, so the transfer needs a
wiring/reachability side condition with NO S2 counterpart. THE OPEN ITEM
CARRIED (the resistance side, never claimed): whether the witness-set
certificate survives a REPAIRED cut form (cut + wiring) is the pricing's
Route B open question.
-/

/-- The exhibit's cut-side leaf: the constant-TRUE truth-table gate (the
cut's gate, fired by the ref-consumer). -/
def cutEx_true : MidRich :=
  MidRich.mk [] [true] (by norm_num) (by simp)

/-- The exhibit's top leaf: the constant-FALSE truth-table gate. -/
def cutEx_false : MidRich :=
  MidRich.mk [] [false] (by norm_num) (by simp)

/-- **THE CUT-TRANSFER EXHIBIT**: gates `[leaf TRUE, ref 0, leaf FALSE]`,
outs `[2]` — the cut's gate (index 0) feeds the INTERNAL consumer
(index 1, a `ref`), and THE INTERNAL CONSUMER FEEDS NOTHING: the cut's
value is unwired to the top. The cut `S = [0]`. -/
def cutEx : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] [2]
    (by
      intro j hj
      have hlen : ([DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] :
          List DagGate).length = 3 := rfl
      rw [hlen]
      simp at hj
      rcases hj with rfl
      omega)
    (by
      intro i hi j hj
      have hlen : ([DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] :
          List DagGate).length = 3 := rfl
      rw [hlen] at hi
      cases i with
      | zero =>
        rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] 0
            = DagGate.leaf cutEx_true from rfl] at hj
        exact DagGate.noConfusion hj
      | succ i' =>
        cases i' with
        | zero =>
          rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false]
                ((0 : Nat) + 1) = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega
        | succ i'' =>
          have hi0 : i'' = 0 := by omega
          subst hi0
          rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false]
                ((0 : Nat) + 1 + 1) = DagGate.leaf cutEx_false from rfl] at hj
          exact DagGate.noConfusion hj)

/-- The exhibit's cut: gate index 0 (the constant-TRUE leaf). -/
def cutEx_S : List Nat := [0]

/-- The exhibit's certificate: the banked A5 ON point — the toy language's
label is TRUE there (`a5_head_on`). -/
def cutEx_cert : List (List Bool) := [false :: true :: List.replicate 6 false]

theorem cutEx_cert_mem : false :: true :: List.replicate 6 false ∈ cutEx_cert := by
  simp [cutEx_cert]

theorem cutEx_cert_on : satOfBits (false :: true :: List.replicate 6 false) = true :=
  a5_head_on

/-- The exhibit's full eval on the ON point: FALSE — the top OR reads only
the constant-FALSE leaf (out index 2); the cut's gate and its internal
consumer are unwired to the top. -/
theorem cutEx_eval : evalDag cutEx (false :: true :: List.replicate 6 false) = false := rfl

/-- The exhibit's cut-residual eval on the ON point: FALSE as well — the
residual agrees with the full eval here (the cut's gate was never wired). -/
theorem cutEx_evalCut :
    evalDagCut cutEx_S cutEx (false :: true :: List.replicate 6 false) = false := rfl

/-- The exhibit's cut contribution on the ON point: TRUE — the cut's gate
(the constant-TRUE leaf) FIRES. -/
theorem cutEx_cutPart :
    cutPartVal cutEx_S cutEx (false :: true :: List.replicate 6 false) = true := rfl

/-- The exhibit's size bookkeeping: three gates, cut `{0}` — the non-cut
count is 2. -/
theorem cutEx_restSize : cutRestSize cutEx_S cutEx = 2 := rfl

/-- **THE HONEST TEST'S OUTCOME (PROVEN, the kernel-checked refutation
exhibit):** cover + BOTH glosses hold on the exhibit (with the size
bookkeeping closing), and the cut-form defeats clause FAILS — the S2
backward direction's exact form does NOT transfer to the cut form. THE
BREAKAGE, NAMED: the cut's firing is not the top's gain — the S2 pointwise
identity `evalRich_pairCirc` (two INDEPENDENT evals ORed) has no cut
analogue, because the cut's contribution reaches the top only through the
consumers' chains (the topology); the missing wiring/reachability side
condition has no S2 counterpart. THE OPEN ITEM CARRIED: whether the
certificate survives the REPAIRED cut form (cut + wiring) is Route B's open
question — never claimed here. -/
theorem cutTransfer_breaks :
    ∃ (c : Ac0Dag) (S : List Nat) (cert : List (List Bool)),
      coversEdag S c cert ∧
      (∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
        cutPartVal S c a = false) ∧
      (∀ a ∈ errsSetDagCut S c cert, satOfBits a = true) ∧
      cutRestSize S c = 2 ∧
      ¬ (∀ a ∈ cert, evalDag c a = satOfBits a) := by
  refine ⟨cutEx, cutEx_S, cutEx_cert, ?_, ?_, ?_, ?_, ?_⟩
  · -- coversEdag: the residual errs ONLY on the ON point, and the cut's
    -- value there is TRUE = the point's label
    intro a ha
    obtain ⟨hac, _⟩ := errsSetDagCut_mem ha
    have hp : a = false :: true :: List.replicate 6 false := by
      simpa [cutEx_cert] using hac
    rw [hp, cutEx_cutPart, cutEx_cert_on]
  · -- noOver gloss: vacuous — the cert's only point has a TRUE label
    intro a ha hF _
    have hp : a = false :: true :: List.replicate 6 false := by
      simpa [cutEx_cert] using ha
    rw [hp, cutEx_cert_on] at hF
    exact Bool.noConfusion hF
  · -- hun gloss: the errs-set's members all come from cert, whose only
    -- point is the ON point
    intro a ha
    obtain ⟨hac, _⟩ := errsSetDagCut_mem ha
    have hp : a = false :: true :: List.replicate 6 false := by
      simpa [cutEx_cert] using hac
    rw [hp, cutEx_cert_on]
  · -- the size bookkeeping closes at s = 2
    rfl
  · -- the defeats clause FAILS: the circuit says FALSE on the ON point
    intro hdef
    have h0 := hdef (false :: true :: List.replicate 6 false) cutEx_cert_mem
    rw [cutEx_cert_on] at h0
    rw [cutEx_eval] at h0
    exact Bool.noConfusion h0

/-! ### 5. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE DAG ENCODING (`DagGate`, `gateWires`, `refTargets`, `DagWf`,
  `Ac0Dag`, `dagLookup`/`dagValOf`, `evalDag`, `dagSize` = the gate count —
  shared gates counted ONCE, `sharedEx_size`);
- THE GATE-WIRE TRANSFER ENGINE AT THE DAG (`dagLookup_congr`,
  `evalDag_congr_leaf`): agreement on the input wires forces agreement on
  every leaf's output, hence — through the sharing edges, the accumulator —
  on every ref's resolution, hence on the top OR. THE S3-D2 STATEMENT'S
  ENGINE HALF, BANKED: the congruence survives the fan-out sharing;
- THE NO-CONS-DECOMPOSITION THEOREM (`no_cons_decomp`, with the sharing
  predicate `dagSharedWires` and the shifted-image lemma
  `shiftImage_no_ref0`): the shared exhibit — one gate feeding TWO consumers
  through the gate-wires — admits NO cons decomposition at any rung. THE
  CROSSING'S KERNEL-CHECKED EXHIBIT: `rich_decomp`'s S2 form is FALSE at the
  DAG class, and the mechanism is EXACTLY the sharing (the consumers' chains
  run through the shared gate; removing it leaves the edges dangling);
- THE CUT-FORM CONDITION F's candidate (`dagCutLookup`/`dagCutValOf`,
  `evalDagCut` — the cut-resolved eval with the forcing propagated,
  `errsSetDagCut` + both membership directions, `coversEdag`, `cutRestSize`,
  `defPairFdag`) — the honest attempt at the topological-cut replacement;
- THE HONEST TEST'S OUTCOME (`cutTransfer_breaks`): the S2 backward
  direction's exact form — cover + the two glosses → the pair defeats — is
  REFUTED at the cut form by the kernel-checked exhibit (the cut's gate
  unwired to the top fires on the ON point while the circuit says FALSE).

**WHAT IS NAMED, NOT PROVEN (the carried open items):**

- THE MISSING SIDE CONDITION (what breaks, named): the S2 transfer's
  pointwise identity `evalRich_pairCirc` — the pair's eval = the head's value
  OR the rest's value, two INDEPENDENT evals — has NO cut analogue; the cut's
  contribution reaches the top only THROUGH THE TOPOLOGY, so any repaired cut
  form needs a wiring/reachability side condition with no S2 counterpart;
- THE RESISTANCE SIDE (the pricing's named open question): whether the
  witness-set certificate survives the REPAIRED cut form (cut + wiring) is
  Route B's open question — this session banks the crossing's TEST, not a
  claim;
- the falsifier's shape (the pricing's §2(b)): an (F)-pair-shaped attack at a
  DAG where every gate is shared — the every-gate-shared no-cut case —
  awaits the DAG census (S3-D3's deliverable); this session's exhibit is the
  first shared-gate instance, not a census row.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
schema, measure, predicate and datum above is a FILTER on the receipts and
the rows, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

end B5H
