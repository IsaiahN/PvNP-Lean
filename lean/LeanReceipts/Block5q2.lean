import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5p
import Mathlib.Tactic

/-!
# B5Q2 / S3-D3 (PIECE 2) — THE REPAIRED CUT CONDITION-F'S FULL FORM + THE
DAG-CLASS STEP MACHINERY

The second S3-D3 session (the chain's Pieces 2–3), inheriting session 1's
kernel-checked bank (B5P: `ReachDag` + the computation + the soundness lemma +
`evalDag_cut_account` + `cutTransfer_repaired_closes`) and riding the B5H DAG
encoding (`DagGate`/`Ac0Dag`/`evalDag`/`dagSize`, `no_cons_decomp`,
`cutTransfer_breaks`) and the B5F S2 step machinery (`defPairF3`'s biconditional
shape, `certInvAC0_extend`'s structure, the dichotomy `defeats3_or_witness3`).

## §A. THE REPAIRED CONDITION-F'S FULL FORM (what banks here, Piece 2)

The naive cut-form candidate `defPairFdag` (B5H) is KEPT verbatim (the pair's
shape: the cut's size bookkeeping `cutRestSize S c = s` + the whole circuit
DEFEATS cert). What this session banks is the FULL TWO-SIDED form the B5H
crossing priced:

- **THE FORWARD HALF (unconditional).** The pair's defeating cert DERIVES the
  label-cover (`defPairFDag_coversEdag`) and the no-unrepairable-OFF-err gloss
  (`defPairFDag_hun`) — the localization rides the banked deviation lemma, no
  reachability needed. The noOver gloss is derived ONLY under the reachability
  side condition (`defPairFDag_noOver_of_reach`) — and the reachability side
  condition itself is NOT derivable at all (`defPairFDag_not_reachDerivable`,
  the kernel-checked exhibit `noReachEx`: an unreachable-but-inert cut under a
  constant-TRUE top). These are exactly the two clauses the S2 identity
  `evalRich_pairCirc` derived for free at S2 and the cut form cannot.
- **THE BACKWARD HALF.** cover + the two glosses + the reachability side
  condition → the pair defeats — session 1's `cutTransfer_repaired_closes`
  (the repaired transfer, banked), reassembled here as the biconditional's
  backward leg.
- **THE FULL BICONDITIONAL (`defPairFDag_iff_full`).** `DefPairFDagRep cert s
  S c` (the size bookkeeping + the reachability side condition + the cover +
  the two glosses) ↔ `(∀ j ∈ S, ReachDag c j) ∧ defPairFdag cert s S c`: the
  repaired condition-F is EXACTLY the naive condition-F PLUS the reachability
  side condition. The companion form `defPairFDag_iff_repaired` states the S2
  mirror's shape with the reachability as the standing hypothesis.
- **THE PER-POINT DICHOTOMY (`defeatsDag_pointwise_iff`).** Given the
  reachability, the defeats clause is the pointwise cut-account: at TRUE
  points the residual or the cut's resolved contribution fires; at FALSE
  points neither does — `defeats3_cons_iff`'s honest cut analogue
  (the two-independent-evals identity's replacement).
- **THE BANKED NEGATIVES.** `defPairFDag_not_noOverDerivable` (the B5H
  exhibit `cutEx` with an all-OFF certificate: the pair condition holds, the
  noOver gloss fails — the cut's unwired firing is not the top's gain) and
  `defPairFDag_not_reachDerivable` (the reach conjunct is not derivable in
  the forward direction).

## §B. THE DAG-CLASS STEP (Piece 3)

- **THE DICHOTOMY (`defeatsDag_or_errsOnDag`, PROVEN constructively).** A DAG
  circuit either defeats cert or cert witnesses an error on it — the S2
  dichotomy's class-independent half, found along cert's spine.
- **THE HONEST DECOMPOSITION (`cutReprDag`).** The DAG circuits do NOT
  decompose by cons (`no_cons_decomp` — B5H's kernel-checked negative). The
  step's honest decomposition is the TOPOLOGICAL CUT: a cert-correct
  (s+1)-gate circuit is representable as (the cut S with exactly s non-cut
  gates, all REACHABLE). The falsifier the pricing named is REAL and banked
  kernel-checked (`dichotomy_half_dies`): at the every-gate-shared,
  outs-empty exhibit `noCutEx` the cert-correct 3-gate circuit admits NO cut
  representation at rung 2 — nothing is reachable, so the cut side condition
  is unsatisfiable — the dichotomy's cert-correct half dies exactly there.
- **THE STEP (`certInvDag_extend`, PROVEN, conditional on exactly the
  selection's two loads).** Mirroring `certInvAC0_extend` verbatim in shape:
  uniformity free, separation free (Block4's kernel-checked wiring), and the
  resistance clause by the dichotomy — errs-on-cert witnesses from the old
  certificate (class-independent ✓); cert-correct → the cut representation
  (load 2) + the forward half of the repaired condition-F (cover + glosses
  derivable from the defeats + reach) → the repaired (F)-pair → the
  misclassification clause (load 1) makes p the witness. The support/width
  side conditions are NOT consumed by the transfer (the honest pin, as at
  S2).
- **THE PACKAGING (`SelDag`, `SelDagObl`, the bridges, the bases, the
  conditional closures).** `SelDag` = the ∀-form of the two loads. The BASES
  ARE BANKED (an upgrade over the S2 session's honest-status note): rung 0 is
  the empty-DAG base (the only 0-gate DAG is the constant-FALSE top — A5's ON
  point errs), and rung 1 rides BridgeAc0R's banked `a5_rich_resists` through
  the 1-gate DAG's honest leaf form (a `ref` at index 0 would dangle, so the
  single gate IS a leaf). The closures `trackInvDag_all_conditional` /
  `trackInvDag_all_from_one_conditional` are the Nat.rec mirrors, one line
  per step. The discharge of `SelDag` stays OPEN (the certificate's survival
  under the repaired form is Route B's carried item) — never claimed here.

## §C. THE HONESTY

Every definition below is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. There is NO P = NP claim and NO P != NP claim of
any kind here or downstream. The step's conditionality (the `SelDag`
obligation) mirrors the S2's `hF` — the same honesty; the decomposition's
hard part (no cons) is carried as the cut-form's obligation, and the
falsifier showing that obligation is non-vacuous is banked kernel-checked. A
rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5Q2

open B5H B5P

/-! ### 0. Small helpers -/

/-- The `any` of a nonempty list whose members all carry the value `v`
(the cons unfolding, the `B5G.any_singleton` style). -/
theorem any_const_of_all {α : Type} {v : Bool} (f : α → Bool) :
    ∀ (l : List α), l ≠ [] → (∀ x ∈ l, f x = v) → l.any f = v := by
  intro l
  induction l with
  | nil => intro hne _; exact absurd rfl hne
  | cons x xs ih =>
    intro _ hall
    show (f x || xs.any f) = v
    by_cases hxs : xs = []
    · subst hxs
      rw [hall x (by simp)]
      simp
    · rw [hall x (by simp),
        ih hxs (fun y hy => hall y (by rw [List.mem_cons]; exact Or.inr hy)),
        Bool.or_self]

/-! ### 1. THE REPAIRED CONDITION-F: the forward half, the backward half,
the full biconditional -/

/-- **THE FORWARD DIRECTION, UNCONDITIONAL (`defPairF3_coversE3`'s mirror):**
the pair's defeating cert label-covers the cut-residual's errs-set — the
localization rides the banked deviation lemma (`dagDeviation_aux`), which
needs NO reachability. THE HONEST ASYMMETRY: the noOver gloss and the
reachability side condition are NOT derivable in this direction (banked
below as `defPairFDag_not_noOverDerivable` / `defPairFDag_not_reachDerivable`
— exactly the two clauses the S2 identity `evalRich_pairCirc` derived for
free and the cut form cannot). -/
theorem defPairFDag_coversEdag {cert : List (List Bool)} {s : Nat} {S : List Nat}
    {c : Ac0Dag} (h : defPairFdag cert s S c) : coversEdag S c cert := by
  intro a ha
  obtain ⟨hac, herr⟩ := errsSetDagCut_mem ha
  have hdef : evalDag c a = satOfBits a := h.2 a hac
  cases hlab : satOfBits a
  · -- the label is FALSE: the residual cannot err (evalDagCut true would
    -- force evalDag true, contradicting the defeats clause)
    exfalso
    rw [hlab] at herr hdef
    cases hr : evalDagCut S c a
    · exact absurd hr herr
    · rw [evalDagCut_true S c a hr] at hdef
      exact Bool.noConfusion hdef
  · -- the label is TRUE: localize the deviation to a cut gate (no reach
    -- needed — the first index where the forcing bites)
    rw [hlab] at herr hdef
    have hb : evalDag c a = true := hdef
    have hc : evalDagCut S c a = false := by
      cases hr : evalDagCut S c a with
      | false => rfl
      | true => rw [hr] at herr; exact absurd rfl herr
    have hany : c.outs.any (fun j => dagValOf a c.gates j) = true := hb
    obtain ⟨o, ho, hov⟩ := List.any_eq_true.mp hany
    have hany' : c.outs.any (fun j => dagCutValOf a c.gates S j) = false := hc
    have hco : dagCutValOf a c.gates S o = false := any_false_mem hany' ho
    have hob : o < c.gates.length := c.houtb o ho
    by_cases hoS : o ∈ S
    · -- the out itself is a cut gate: the cut's contribution fires
      exact List.any_eq_true.mpr ⟨o, hoS, hov⟩
    · -- the deviation lemma: some cut gate m ≤ o carries the plain TRUE
      have hCo : dagCutLookup a c.gates S 0 (fun _ => false) o = false := by
        rw [dagCutLookup_coherent a c.gates S c.hwf o hob]
        exact hco
      have hL : dagLookup a c.gates 0 (fun _ => false) o = true := by
        rw [dagLookup_coherent a c.gates c.hwf o hob]
        exact hov
      obtain ⟨m, _, hm2, hm3, hm4⟩ :=
        dagDeviation_aux a c.gates S 0 (fun _ => false) (fun _ => false)
          (fun k => rfl) o (Nat.zero_le o) (by omega) hL hCo
      refine List.any_eq_true.mpr ⟨m, hm3, ?_⟩
      rw [← dagLookup_coherent a c.gates c.hwf m (by omega)]
      exact hm4

/-- **THE FORWARD DIRECTION'S SECOND UNCONDITIONAL HALF:** the pair's
defeating cert leaves NO unrepairable OFF-err in the residual's errs-set (a
residual TRUE over a FALSE label would force the full eval TRUE — the
residual never exceeds the full, `evalDagCut_true`). -/
theorem defPairFDag_hun {cert : List (List Bool)} {s : Nat} {S : List Nat}
    {c : Ac0Dag} (h : defPairFdag cert s S c) :
    ∀ a ∈ errsSetDagCut S c cert, satOfBits a = true := by
  intro a ha
  obtain ⟨hac, herr⟩ := errsSetDagCut_mem ha
  have hdef : evalDag c a = satOfBits a := h.2 a hac
  cases hlab : satOfBits a
  · exfalso
    rw [hlab] at herr hdef
    cases hr : evalDagCut S c a
    · exact absurd hr herr
    · rw [evalDagCut_true S c a hr] at hdef
      exact Bool.noConfusion hdef
  · rfl

/-- **THE FORWARD DIRECTION'S noOver GLOSS, CONDITIONAL ON THE
REACHABILITY:** under the side condition `∀ j ∈ S, ReachDag c j`, the pair's
defeating cert also closes the no-over-coverage gloss — a cut firing on a
FALSE-labeled point where the residual is already false would be a reachable
gain the top does not have (`cutPart_reachable_fires`), contradicting the
defeats clause. Without the side condition this FAILS (the exhibit
`defPairFDag_not_noOverDerivable`). -/
theorem defPairFDag_noOver_of_reach {cert : List (List Bool)} {s : Nat}
    {S : List Nat} {c : Ac0Dag} (hreach : ∀ j ∈ S, ReachDag c j)
    (h : defPairFdag cert s S c) :
    ∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
      cutPartVal S c a = false := by
  intro a ha hlab hc
  by_contra hcon
  have hT : cutPartVal S c a = true := by
    cases hp : cutPartVal S c a with
    | true => rfl
    | false => exact absurd hp hcon
  have hE : evalDag c a = true := cutPart_reachable_fires c S a hreach hT
  rw [h.2 a ha, hlab] at hE
  exact Bool.noConfusion hE

/-- **THE FULL BICONDITIONAL'S S2-MIRROR SHAPE (with the reachability as the
standing hypothesis):** given the side condition `∀ j ∈ S, ReachDag c j`, the
naive condition F holds iff the size bookkeeping + the label-cover + the two
glosses hold — `defPairF3_iff`'s structure, with the reachability playing the
role the S2 pointwise identity `evalRich_pairCirc` played for free. -/
theorem defPairFDag_iff_repaired (cert : List (List Bool)) (s : Nat)
    (S : List Nat) (c : Ac0Dag) (hreach : ∀ j ∈ S, ReachDag c j) :
    defPairFdag cert s S c ↔
      cutRestSize S c = s ∧ coversEdag S c cert ∧
      (∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
        cutPartVal S c a = false) ∧
      (∀ a ∈ errsSetDagCut S c cert, satOfBits a = true) := by
  constructor
  · intro h
    exact ⟨h.1, defPairFDag_coversEdag h, defPairFDag_noOver_of_reach hreach h,
      defPairFDag_hun h⟩
  · rintro ⟨hsize, hcov, hno, hhun⟩
    exact ⟨hsize, cutTransfer_repaired_closes c S cert hreach hcov hno hhun⟩

/-- **THE REPAIRED (F)-PAIR (the full form, packaged):** the size bookkeeping,
THE REACHABILITY SIDE CONDITION, the label-cover, and the two glosses — the
selection obligation's object at the DAG class. -/
def DefPairFDagRep (cert : List (List Bool)) (s : Nat) (S : List Nat)
    (c : Ac0Dag) : Prop :=
  cutRestSize S c = s ∧ (∀ j ∈ S, ReachDag c j) ∧ coversEdag S c cert ∧
    (∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
      cutPartVal S c a = false) ∧
    (∀ a ∈ errsSetDagCut S c cert, satOfBits a = true)

/-- **THE FULL BICONDITIONAL (PROVEN — the session's Piece-2 headline):** the
repaired condition F (cover + glosses + reachability + size) holds iff the
reachability side condition holds AND the naive condition F holds. Both
directions close: the backward leg is session 1's repaired transfer
(`cutTransfer_repaired_closes`); the forward leg derives the cover and the
hun gloss unconditionally and the noOver gloss from the reachability. THE
HONEST SHAPE: the reach conjunct is carried on BOTH sides — it is NOT
derivable from the naive condition F alone (`defPairFDag_not_reachDerivable`
below), which is precisely the S2-for-free clause the cut topology prices. -/
theorem defPairFDag_iff_full (cert : List (List Bool)) (s : Nat) (S : List Nat)
    (c : Ac0Dag) :
    DefPairFDagRep cert s S c ↔ (∀ j ∈ S, ReachDag c j) ∧ defPairFdag cert s S c := by
  constructor
  · rintro ⟨hsize, hreach, hcov, hno, hhun⟩
    exact ⟨hreach, hsize, cutTransfer_repaired_closes c S cert hreach hcov hno hhun⟩
  · rintro ⟨hreach, hsize, hdef⟩
    have hF : defPairFdag cert s S c := ⟨hsize, hdef⟩
    exact ⟨hsize, hreach, defPairFDag_coversEdag hF,
      defPairFDag_noOver_of_reach hreach hF, defPairFDag_hun hF⟩

/-- **THE PER-POINT DICHOTOMY (PROVEN, `defeats3_cons_iff`'s honest cut
analogue):** given the reachability, the defeats clause is the pointwise
cut-account — at every cert point, either the label is TRUE and the residual
or the cut's resolved contribution fires (`evalDag_cut_account`'s right
leg), or the label is FALSE and NEITHER does. This replaces the S2
two-independent-evals identity the cut form lacks. -/
theorem defeatsDag_pointwise_iff (c : Ac0Dag) (S : List Nat)
    (cert : List (List Bool)) (hreach : ∀ j ∈ S, ReachDag c j) :
    (∀ a ∈ cert, evalDag c a = satOfBits a) ↔
      ∀ a ∈ cert,
        (satOfBits a = true ∧ (evalDagCut S c a = true ∨ cutPartVal S c a = true)) ∨
        (satOfBits a = false ∧ evalDagCut S c a = false ∧ cutPartVal S c a = false) := by
  constructor
  · intro h a ha
    have hdef : evalDag c a = satOfBits a := h a ha
    cases hlab : satOfBits a
    · have hdef' : evalDag c a = false := by rw [hdef, hlab]
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · -- the residual is false: evalDagCut true would exceed the full
        cases hr : evalDagCut S c a with
        | false => rfl
        | true => rw [evalDagCut_true S c a hr] at hdef'; exact Bool.noConfusion hdef'
      · -- the cut's contribution is false: a reachable firing would be a gain
        cases hp : cutPartVal S c a with
        | false => rfl
        | true => rw [cutPart_reachable_fires c S a hreach hp] at hdef'; exact Bool.noConfusion hdef'
    · refine Or.inl ⟨rfl, ?_⟩
      rw [hlab] at hdef
      exact (evalDag_cut_account c S a hreach).mp hdef
  · intro h a ha
    rcases h a ha with ⟨hlab, hr⟩ | ⟨hlab, hres, hcp⟩
    · rw [hlab]
      exact (evalDag_cut_account c S a hreach).mpr hr
    · rw [hlab]
      cases hb : evalDag c a with
      | false => rfl
      | true =>
        exfalso
        rcases (evalDag_cut_account c S a hreach).mp hb with h1 | h2
        · rw [h1] at hres
          exact Bool.noConfusion hres
        · rw [h2] at hcp
          exact Bool.noConfusion hcp

/-! #### The exhibits: what the forward half does NOT derive -/

/-- The exhibit's constant-TRUE top leaf (the cut side's `cutEx_true`,
re-used as the top's own disjunct). -/
def noReachEx : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_true] [2]
    (by
      intro j hj
      have hlen : ([DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_true] :
          List DagGate).length = 3 := rfl
      rw [hlen]
      simp at hj
      rcases hj with rfl
      omega)
    (by
      intro i hi j hj
      have hlen : ([DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_true] :
          List DagGate).length = 3 := rfl
      rw [hlen] at hi
      cases i with
      | zero =>
        rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_true] 0
            = DagGate.leaf cutEx_true from rfl] at hj
        exact DagGate.noConfusion hj
      | succ i' =>
        cases i' with
        | zero =>
          rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_true]
                ((0 : Nat) + 1) = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega
        | succ i'' =>
          have hi0 : i'' = 0 := by omega
          subst hi0
          rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_true]
                ((0 : Nat) + 1 + 1) = DagGate.leaf cutEx_true from rfl] at hj
          exact DagGate.noConfusion hj)

theorem noReachEx_outs : noReachEx.outs = [2] := rfl
theorem noReachEx_len : noReachEx.gates.length = 3 := rfl
theorem noReachEx_gate2 : atIdx noReachEx.gates 2 = DagGate.leaf cutEx_true := rfl

/-- The exhibit's full eval is constant-TRUE (the top's own disjunct is the
constant-TRUE leaf; the cut side's wiring is irrelevant to the top). -/
theorem noReachEx_eval (a : List Bool) : evalDag noReachEx a = true := rfl

/-- The exhibit's size bookkeeping at the cut `[0]`: two non-cut gates. -/
theorem noReachEx_restSize : cutRestSize [0] noReachEx = 2 := rfl

theorem noReachEx_notReach1 : ¬ ReachDag noReachEx 1 := by
  intro h
  rcases reachDag_inv noReachEx 1 h with hout | ⟨i, hji, hilt, href, _⟩
  · rw [noReachEx_outs] at hout
    simp at hout
  · have hi2 : i = 2 := by rw [noReachEx_len] at hilt; omega
    subst hi2
    rw [noReachEx_gate2] at href
    exact DagGate.noConfusion href

theorem noReachEx_notReach0 : ¬ ReachDag noReachEx 0 := by
  intro h
  rcases reachDag_inv noReachEx 0 h with hout | ⟨i, hji, hilt, href, hrec⟩
  · rw [noReachEx_outs] at hout
    simp at hout
  · rw [noReachEx_len] at hilt
    cases i with
    | zero => exact absurd hji (by omega)
    | succ i' =>
      cases i' with
      | zero => exact noReachEx_notReach1 hrec
      | succ i'' =>
        have hi0 : i'' = 0 := by omega
        subst hi0
        rw [noReachEx_gate2] at href
        exact DagGate.noConfusion href

/-- **THE REACH CONJUNCT IS NOT DERIVABLE (PROVEN, the kernel-checked
exhibit):** there is a certificate, a cut and a circuit where the naive
condition F holds and the reachability side condition FAILS — the cut's gate
(unwired to the top) is inert under a constant-TRUE top, so it costs the
defeats clause nothing. This is why `defPairFDag_iff_full` carries the reach
conjunct on BOTH sides: the S2 form needed no such condition only because
the S2 identity `evalRich_pairCirc` made every head-gate firing a top gain. -/
theorem defPairFDag_not_reachDerivable :
    ∃ (cert : List (List Bool)) (s : Nat) (S : List Nat) (c : Ac0Dag),
      defPairFdag cert s S c ∧ ¬ ∀ j ∈ S, ReachDag c j := by
  refine ⟨cutEx_cert, 2, [0], noReachEx, ⟨noReachEx_restSize, ?_⟩, ?_⟩
  · intro a ha
    have hp : a = false :: true :: List.replicate 6 false := by
      simpa [cutEx_cert] using ha
    rw [hp, cutEx_cert_on, noReachEx_eval]
  · intro hall
    exact noReachEx_notReach0 (hall 0 (by simp))

/-- The B5H exhibit's evals at an ARBITRARY point (the top's disjunct is the
constant-FALSE leaf; the cut side's constant-TRUE leaf is unwired). -/
theorem cutEx_eval_any (a : List Bool) : evalDag cutEx a = false := rfl

theorem cutEx_evalCut_any (a : List Bool) :
    evalDagCut cutEx_S cutEx a = false := rfl

theorem cutEx_cutPart_any (a : List Bool) :
    cutPartVal cutEx_S cutEx a = true := rfl

/-- The all-OFF point's label (the toy language's decode of all-zeros fails
to a non-satisfiable constant). -/
theorem sat_zeros8 : satOfBits (zeros 8) = false := by decide

/-- **THE noOver GLOSS IS NOT DERIVABLE (PROVEN, the kernel-checked
exhibit):** the B5H crossing's exhibit with an all-OFF certificate — the
pair condition holds (the circuit says FALSE, the label is FALSE), the
residual is false, and the cut's UNWIRED constant-TRUE gate fires anyway:
the noOver gloss fails. THE MECHANISM: the S2 form derived noOver from the
pair's defeat through the two-independent-evals identity
(`evalRich_pairCirc` forced BOTH the head and the rest false on a FALSE
point); the cut form has no such identity — the cut's firing is not the
top's gain, so the defeat clause cannot see it. Under the reachability side
condition the gloss DOES close (`defPairFDag_noOver_of_reach`). -/
theorem defPairFDag_not_noOverDerivable :
    ∃ (cert : List (List Bool)) (S : List Nat) (c : Ac0Dag),
      defPairFdag cert 2 S c ∧
      ¬ (∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
          cutPartVal S c a = false) := by
  refine ⟨[zeros 8], cutEx_S, cutEx, ⟨cutEx_restSize, ?_⟩, ?_⟩
  · intro a ha
    rw [List.mem_singleton] at ha
    rw [ha, cutEx_eval_any, sat_zeros8]
  · intro hcon
    have h0 := hcon (zeros 8) (List.mem_singleton.mpr rfl) sat_zeros8
      (cutEx_evalCut_any (zeros 8))
    rw [cutEx_cutPart_any (zeros 8)] at h0
    exact Bool.noConfusion h0

/-! ### 2. THE DAG-CLASS DICHOTOMY, THE INVARIANT, AND THE STEP -/

/-- **THE DAG DEFEATS NOTION** (`defeats3`'s mirror at `evalDag`): a DAG
circuit DEFEATS the certificate when it classifies every point of cert
correctly — definitionally the pair condition `defPairFdag`'s second
component. -/
def defeatsDag (cert : List (List Bool)) (c : Ac0Dag) : Prop :=
  ∀ a ∈ cert, evalDag c a = satOfBits a

/-- **THE ERRS-FORM** (`errsOn3`'s mirror, verbatim): the circuit errs on
SOME certificate point — the resistance clause's witness shape. -/
def errsOnDag (cert : List (List Bool)) (c : Ac0Dag) : Prop :=
  ∃ a ∈ cert, evalDag c a ≠ satOfBits a

/-- **THE CONSTRUCTIVE DICHOTOMY (PROVEN, `defeats3_or_witness3`'s mirror —
the S2 dichotomy's CLASS-INDEPENDENT half):** a DAG circuit either defeats
cert or cert witnesses an error on it — the witness is found along cert's
spine, no classical choice, no decidability route needed. -/
theorem defeatsDag_or_errsOnDag (cert : List (List Bool)) (c : Ac0Dag) :
    defeatsDag cert c ∨ errsOnDag cert c := by
  unfold defeatsDag errsOnDag
  induction cert with
  | nil => exact Or.inl fun a ha => by simp at ha
  | cons c' cs ih =>
    by_cases hb : evalDag c c' = satOfBits c'
    · rcases ih with hcor | ⟨a, ha, hne⟩
      · refine Or.inl fun b hb2 => ?_
        rcases List.mem_cons.mp hb2 with rfl | hb2'
        · exact hb
        · exact hcor b hb2'
      · exact Or.inr ⟨a, by simp [ha], hne⟩
    · exact Or.inr ⟨c', by simp, hb⟩

/-- **THE DAG SUPPORT-w FRAGMENT** (`richSupportW`'s mirror at the gate
level): every gate's reading-support has length ≤ w (a leaf reads its
wire-support, a ref reads NOTHING — the sharing's atom is free). -/
def dagSupportW (c : Ac0Dag) (w : Nat) : Prop :=
  ∀ G ∈ c.gates, (gateWires G).length ≤ w

/-- **THE FULL-WIDTH FRAGMENT** (`richWidth`'s mirror): every gate reads
only wires `< n`. -/
def dagWidth (n : Nat) (c : Ac0Dag) : Prop :=
  ∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < n

/-- **THE DAG RESISTANCE CLAUSE** (`ResistsRich`'s mirror at the DAG class):
every DAG circuit of gate-count `s`, support ≤ w, reading only wires `< n`,
errs on SOME certificate point. -/
def ResistsDag (cert : List (List Bool)) (s w n : Nat) : Prop :=
  ∀ c : Ac0Dag, dagSize c = s → dagSupportW c w → dagWidth n c →
    ∃ a ∈ cert, evalDag c a ≠ satOfBits a

/-- **THE DAG-CLASS INVARIANT** (`CertInvAC0`'s mirror, the three clauses
verbatim): uniform length, `MutuallySep`, and the resistance clause at the
DAG class. -/
def CertInvDag (s w n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsDag cert s w n

/-- **THE DAG-CLASS WINDOW FORM** (`TrackInvAC0`'s mirror): there is a
width, a support bound, and a certificate carrying the DAG-class invariant
at rung s. -/
def TrackInvDag (s : Nat) : Prop :=
  ∃ (w : Nat) (n : Nat) (cert : List (List Bool)), CertInvDag s w n cert

/-- **THE CUT REPRESENTATION (the honest decomposition datum):** the
cert-correct (s+1)-gate circuit admits a cut S with exactly s non-cut gates,
ALL REACHABLE — the topological replacement of `rich_decomp`'s cons shape
(`no_cons_decomp` proved the cons form ABSENT at the DAG class: the shared
gate's consumers' chains run through it, so no cons decomposition exists).
The reachability side condition is exactly session 1's repaired transfer's
standing hypothesis, now promoted to the decomposition datum itself. -/
def cutReprDag (s : Nat) (c : Ac0Dag) : Prop :=
  ∃ S, cutRestSize S c = s ∧ ∀ j ∈ S, ReachDag c j

/-- **THE REPAIRED (F)-PAIR'S MISCLASSIFICATION CLAUSE** (the selection's
load, `hF`-form at the DAG class): p errs on EVERY repaired (F)-pair — every
cut `S c` with the size bookkeeping, the reachability side condition, the
cover and the two glosses (the FULL form `DefPairFDagRep`). The width
parameters are carried for signature parity with the S2 window. -/
def misclassDag (s w n : Nat) (cert : List (List Bool)) (p : List Bool) : Prop :=
  ∀ (c : Ac0Dag) (S : List Nat), DefPairFDagRep cert s S c →
    evalDag c p ≠ satOfBits p

/-- **THE STEP'S SELECTION OBLIGATION** (the S2 `hF`-load's DAG form, the
two clauses the honest decomposition needs): (i) the misclassification
clause over the repaired (F)-pairs; (ii) THE CUT REPRESENTABILITY of the
cert-correct (s+1)-gate circuits — the condition `rich_decomp` discharged
for free at S2 and the DAG class cannot (`no_cons_decomp`). -/
def SelDagObl (s w n : Nat) (cert : List (List Bool)) (p : List Bool) : Prop :=
  misclassDag s w n cert p ∧
  (∀ c : Ac0Dag, dagSize c = s + 1 → defeatsDag cert c → cutReprDag s c)

/-- **THE MISCLASSIFICATION CLAUSE'S TWO FORMS ARE INTERCHANGEABLE
(PROVEN):** the repaired-form clause (over `DefPairFDagRep`) gives the
naive-form clause (over `defPairFdag` + reachability) — the forward half of
the repaired condition-F derives the cover and the two glosses from the
defeats (the cover and the hun gloss unconditionally, the noOver gloss under
the reachability). -/
theorem misclassDag_fdag_form {s w n : Nat} {cert : List (List Bool)}
    {p : List Bool} (h : misclassDag s w n cert p) :
    ∀ (c : Ac0Dag) (S : List Nat), cutRestSize S c = s →
      (∀ j ∈ S, ReachDag c j) → defPairFdag cert s S c →
      evalDag c p ≠ satOfBits p := by
  intro c S hrsize hreach hF
  exact h c S ⟨hrsize, hreach, defPairFDag_coversEdag hF,
    defPairFDag_noOver_of_reach hreach hF, defPairFDag_hun hF⟩

/-- The converse bridge: the naive-form clause gives the repaired-form
clause — the backward leg of `defPairFDag_iff_full` (session 1's repaired
transfer) converts the glosses back into the defeats clause. -/
theorem misclassDag_of_fdag_form {s w n : Nat} {cert : List (List Bool)}
    {p : List Bool}
    (h : ∀ (c : Ac0Dag) (S : List Nat), cutRestSize S c = s →
      (∀ j ∈ S, ReachDag c j) → defPairFdag cert s S c →
      evalDag c p ≠ satOfBits p) :
    misclassDag s w n cert p := by
  intro c S hrep
  obtain ⟨hrsize, hreach, hcov, hno, hhun⟩ := hrep
  exact h c S hrsize hreach
    ⟨hrsize, cutTransfer_repaired_closes c S cert hreach hcov hno hhun⟩

/-- **THE ONE-POINT STEP AT THE DAG CLASS, CLOSED GIVEN THE SELECTION
(PROVEN — `certInvAC0_extend`'s DAG mirror, verbatim in shape):** the
extended certificate `cert ++ [p]` carries the DAG-class invariant at rung
s + 1.
- (Uniformity) from cert's clause plus `hplen` — verbatim.
- (Separation, C1) FREE: `Step.offSeparated_of_ne` derives p's OFF-separation
  from mere `p ∉ cert`, and `Step.sep_extend_last` lifts it across the
  append — the kernel-checked Block4 wiring, reused verbatim.
- (Resistance, C2-side) the dichotomy `defeatsDag_or_errsOnDag`: either the
  (s+1)-gate DAG circuit errs on cert (the old certificate witnesses the
  error — class-independent ✓), or it DEFEATS cert — i.e. it is
  cert-correct, and THE HONEST DECOMPOSITION applies: the load's second
  clause (`SelDagObl`'s cut-representability — the condition `rich_decomp`
  discharged for free at S2 and named absent here by `no_cons_decomp`)
  produces the cut (S, reach); the forward half of the repaired condition-F
  (`defPairFDag_coversEdag` / `defPairFDag_hun` unconditional,
  `defPairFDag_noOver_of_reach` under the reachability) promotes the
  cert-correct circuit to a REPAIRED (F)-pair; the load's first clause (the
  misclassification over the repaired pairs) makes p the witness.
THE HONEST PIN (as at S2): the support/width side conditions the resistance
clause quantifies are carried by the quantified circuit and are NOT consumed
by the transfer — the misclassification clause ranges over ALL repaired
(F)-pairs, unconditional on the fragment. -/
theorem certInvDag_extend (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hcert : CertInvDag s w n cert)
    (hp : p ∉ cert) (hplen : p.length = n)
    (hSel : SelDagObl s w n cert p) :
    CertInvDag (s + 1) w n (cert ++ [p]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · rw [List.mem_singleton] at ha
      rw [ha]
      exact hplen
  · refine Step.sep_extend_last cert hcert.2.1 p (fun b hb => ?_)
    refine Step.offSeparated_of_ne (fun he => ?_)
    apply hp
    rw [he]
    exact hb
  · unfold ResistsDag
    intro c hsize _hsupp _hwidth
    rcases defeatsDag_or_errsOnDag cert c with hcor | ⟨a, ha, hne⟩
    · -- the cert-correct half: cut representation + the repaired (F)-pair
      obtain ⟨S, hrsize, hreach⟩ := hSel.2 c hsize hcor
      refine ⟨p, by simp, ?_⟩
      exact hSel.1 c S ⟨hrsize, hreach, defPairFDag_coversEdag ⟨hrsize, hcor⟩,
        defPairFDag_noOver_of_reach hreach ⟨hrsize, hcor⟩,
        defPairFDag_hun ⟨hrsize, hcor⟩⟩
    · -- the errs half: the old certificate witnesses the error
      exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-! ### 3. THE SELDAG PACKAGING AND THE CONDITIONAL CLOSURE -/

/-- **THE DAG-CLASS SELECTION HYPOTHESIS** (`SelAC0`'s mirror at the DAG
class, the ∀-closure of the step's remaining obligation): for every rung
`s`, every support bound `w`, every width `n`, and every certificate `cert`
carrying the DAG-class invariant, exhibit the entering point p with
  (i)   `p ∉ cert` (feeds C1, which is free), and
  (ii)  `p.length = n` (the uniformity datum), and
  (iii) `SelDagObl s w n cert p` — the misclassification clause over the
        repaired (F)-pairs PLUS the cut-representability of the
        cert-correct (s+1)-gate circuits.
This is EXACTLY what the selection argument must provide at the DAG class.
A named HYPOTHESIS, never discharged by construction (the certificate's
survival under the repaired cut form is Route B's carried open item). -/
def SelDag : Prop :=
  ∀ (s w n : Nat) (cert : List (List Bool)), CertInvDag s w n cert →
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ SelDagObl s w n cert p

/-- The packaging pin: `SelDag` is EXACTLY the ∀-closure of the selection
obligation over all `(cert, s, w, n)` instances — no more, no less
(`selAC0_iff_closure`'s mirror). -/
theorem selDag_iff_closure :
    SelDag ↔ ∀ (cert : List (List Bool)) (s w n : Nat), CertInvDag s w n cert →
      ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ SelDagObl s w n cert p := by
  constructor
  · intro hsel cert s w n hcert
    exact hsel s w n cert hcert
  · intro hall s w n cert hcert
    exact hall cert s w n hcert

/-- The one-instance elimination (`selAC0_elim`'s mirror). -/
theorem selDag_elim (hsel : SelDag) (s w n : Nat) (cert : List (List Bool))
    (hcert : CertInvDag s w n cert) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ SelDagObl s w n cert p :=
  hsel s w n cert hcert

/-! #### The banked bases (the DAG class at s = 0 and s = 1) -/

/-- A 0-gate DAG's designated outputs are empty (every out index would have
to be in bounds below 0). -/
theorem outs_nil_of_size_zero (c : Ac0Dag) (h : dagSize c = 0) : c.outs = [] := by
  cases c with
  | mk gs outs hb hw =>
    have hgs : gs = [] := by
      cases gs with
      | nil => rfl
      | cons x xs =>
        exfalso
        have h0 : (x :: xs).length = 0 := h
        have hlen : (x :: xs).length = xs.length + 1 := rfl
        omega
    subst hgs
    cases outs with
    | nil => rfl
    | cons j os =>
      exfalso
      have h0 := hb j (by simp)
      simp at h0

/-- A DAG with no designated outputs evaluates to constant FALSE (the top
OR has no disjuncts). -/
theorem evalDag_false_of_outs_nil (c : Ac0Dag) (a : List Bool)
    (h : c.outs = []) : evalDag c a = false := by
  show c.outs.any (fun j => dagValOf a c.gates j) = false
  rw [h]
  rfl

/-- With no designated outputs NOTHING is reachable (the `mem_out`
constructor has no base to fire from, and every chain ends at an out). -/
theorem notReach_of_noOuts (c : Ac0Dag) (houtnil : c.outs = []) (j : Nat) :
    ¬ ReachDag c j := by
  intro h
  induction h with
  | mem_out j' hj => rw [houtnil] at hj; simp at hj
  | step i j' hji hi href hrec ih => exact ih

/-- **RUNG ZERO of the DAG-class track (PROVEN):** A5 (w = 1, n = 8) carries
the DAG-class invariant at rung 0 — the only 0-gate DAG is the constant-FALSE
top (no outs, no gates), and A5's ON point errs on it. THE BASE'S HONEST
STATUS: banked here (the census's resistance rows at s = 1–3 are the
empirical guide; the s = 0 base itself is cheap and closes). -/
theorem trackInvDag_zero : TrackInvDag 0 := by
  refine ⟨1, 8, A5, a5_uniform, B5F.mutuallySep_A5, ?_⟩
  intro c hsize _hsupp _hwidth
  refine ⟨false :: true :: List.replicate 6 false, a5_a_mem, ?_⟩
  rw [evalDag_false_of_outs_nil c _ (outs_nil_of_size_zero c hsize), a5_head_on]
  exact fun h => Bool.noConfusion h

/-- **THE 1-GATE DAG'S HONEST FORM (PROVEN):** every 1-gate DAG's single
gate IS a leaf — a `ref` at index 0 would dangle below the list (the banked
`hwf` excludes it by form) — and the circuit's eval is that leaf's
`midEvalR` (or constant FALSE when the outs are empty). -/
theorem resistsDag_one_A5 : ResistsDag A5 1 1 8 := by
  intro c hsize hsup hwidth
  cases c with
  | mk gs outs hb hw =>
    obtain ⟨G, hgs⟩ : ∃ G, gs = [G] := by
      cases gs with
      | nil =>
        exfalso
        have h0 : ([] : List DagGate).length = 1 := hsize
        simp at h0
      | cons g gs' =>
        cases gs' with
        | nil => exact ⟨g, rfl⟩
        | cons x xs =>
          exfalso
          have h0 : (g :: x :: xs).length = 1 := hsize
          have h1 : (g :: x :: xs).length = xs.length + 1 + 1 := rfl
          omega
    subst hgs
    obtain ⟨g, hG⟩ : ∃ g : MidRich, G = DagGate.leaf g := by
      cases G with
      | leaf g => exact ⟨g, rfl⟩
      | ref j =>
        exfalso
        have h0 := hw 0 (by simp) j rfl
        omega
    subst hG
    -- every out index is 0 (bounds), and EVERY point's out-value is the
    -- leaf's midEvalR regardless of the resolution lookup
    have houts0 : ∀ (b : List Bool), ∀ k ∈ outs,
        dagValOf b [DagGate.leaf g] k = midEvalR g b := by
      intro b k hk
      have hk0 : k = 0 := by
        have hlt := hb k hk
        simp at hlt
        omega
      rw [hk0]
      rfl
    cases outs with
    | nil =>
      refine ⟨false :: true :: List.replicate 6 false, a5_a_mem, ?_⟩
      rw [evalDag_false_of_outs_nil (Ac0Dag.mk [DagGate.leaf g] [] hb hw)
        (false :: true :: List.replicate 6 false) rfl, a5_head_on]
      exact fun h => Bool.noConfusion h
    | cons j os =>
      obtain ⟨a, ha, hne⟩ := a5_rich_resists (Ac0Rich.mk [g]) rfl
        (fun g' hg' => by
          have hg1 : g' ∈ [g] := hg'
          rw [List.mem_singleton] at hg1
          subst hg1
          exact hsup (DagGate.leaf g') (by simp))
        (fun g' hg' i hi => by
          have hg1 : g' ∈ [g] := hg'
          rw [List.mem_singleton] at hg1
          subst hg1
          exact hwidth (DagGate.leaf g') (by simp) i hi)
      refine ⟨a, ha, ?_⟩
      have hany : evalDag (Ac0Dag.mk [DagGate.leaf g] (j :: os) hb hw) a
          = midEvalR g a := by
        show (j :: os).any (fun k => dagValOf a [DagGate.leaf g] k) = midEvalR g a
        exact any_const_of_all _ (j :: os) (by simp) (houts0 a)
      have hER : evalRich (Ac0Rich.mk [g]) a = midEvalR g a := by
        rw [evalRich_mk, B5G.any_singleton]
      rw [hany, ← hER]
      exact hne

/-- **RUNG ONE of the DAG-class track (PROVEN, from the BANKED
consumption):** A5 resists every 1-gate DAG on the support-1 full-width
fragment at width 8 — the single gate is a leaf (a `ref` at index 0 would
dangle), so BridgeAc0R's banked `a5_rich_resists` applies to it verbatim.
THE BASE'S HONEST STATUS: banked here, riding the S2 session's own base
receipt — the singleton-certificate's resistance at the DAG class closes
through the leaf form. -/
theorem trackInvDag_one : TrackInvDag 1 :=
  ⟨1, 8, A5, a5_uniform, B5F.mutuallySep_A5, resistsDag_one_A5⟩

/-! #### THE PIECE-3 FALSIFIER, KERNEL-CHECKED: the dichotomy half dying at
the every-gate-shared DAG -/

/-- **THE EVERY-GATE-SHARED, OUTS-EMPTY EXHIBIT:** the shared exhibit's gate
list (the leaf `g₀` consumed by TWO `ref 0` consumers) with NO designated
outputs — every consumer chain is rooted at nothing, nothing is reachable,
and the circuit is the constant-FALSE top. -/
def noCutEx : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0] []
    (by
      intro j hj
      simp at hj)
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
          rw [show atIdx [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0]
                ((0 : Nat) + 1) = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega
        | succ i'' =>
          have hi0 : i'' = 0 := by omega
          subst hi0
          rw [show atIdx [DagGate.leaf sharedEx_g0, DagGate.ref 0, DagGate.ref 0]
                ((0 : Nat) + 1 + 1) = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega)

theorem noCutEx_size : dagSize noCutEx = 3 := rfl

theorem noCutEx_shared : dagSharedWires noCutEx.gates := ⟨0, by rfl⟩

theorem noCutEx_eval (a : List Bool) : evalDag noCutEx a = false := rfl

theorem noCutEx_notReach (j : Nat) : ¬ ReachDag noCutEx j :=
  notReach_of_noOuts noCutEx rfl j

/-- **THE CUT REPRESENTATION DIES (PROVEN):** at the outs-empty exhibit, NO
cut with exactly 2 non-cut gates has all its gates reachable — a cut of size
2 out of 3 gates must contain an in-range gate index, and NOTHING is
reachable (the `mem_out` constructor has no base). -/
theorem noCutEx_no_repr : ¬ cutReprDag 2 noCutEx := by
  rintro ⟨S, hsize, hreach⟩
  have h1 : ((List.range 3).filter (fun i => !decide (i ∈ S))).length = 2 := hsize
  have hall : ∀ i ∈ List.range 3, !decide (i ∈ S) = true := by
    intro i hi
    by_cases hS : i ∈ S
    · exact absurd (hreach i hS) (notReach_of_noOuts noCutEx rfl i)
    · simp [hS]
  have hself : (List.range 3).filter (fun i => !decide (i ∈ S)) = List.range 3 :=
    List.filter_eq_self.mpr hall
  rw [hself] at h1
  simp at h1

/-- **THE PIECE-3 FALSIFIER, REALIZED (PROVEN, kernel-checked):** there is a
certificate, a width pair and a 3-gate every-gate-shared DAG circuit that is
CERT-CORRECT on it (the circuit is the constant-FALSE top and the cert's
single point is OFF-labeled), and the circuit admits NO cut representation at
rung 2 — the dichotomy's cert-correct half has NO decomposition to carry it,
so the step's selection load is NON-VACUOUS: its failure mode is real, at
exactly the every-gate-shared DAG the pricing named. -/
theorem dichotomy_half_dies :
    ∃ (cert : List (List Bool)) (w n : Nat) (c : Ac0Dag),
      dagSize c = 3 ∧ dagSharedWires c.gates ∧
      (∀ a ∈ cert, evalDag c a = satOfBits a) ∧
      ¬ cutReprDag 2 c := by
  refine ⟨[zeros 8], 1, 8, noCutEx, noCutEx_size, noCutEx_shared, ?_, noCutEx_no_repr⟩
  intro a ha
  rw [List.mem_singleton] at ha
  rw [ha, noCutEx_eval, sat_zeros8]

/-! #### The conditional closures -/

/-- **THE ONE-RUNG STEP OF THE TRACK (PROVEN):** a window at rung s plus the
selection obligation AT THAT INSTANCE yields the window at rung s + 1 —
`certInvAC0_extend`'s packaging mirror, one line per step. -/
theorem trackInvDag_step (s : Nat) (h : TrackInvDag s)
    (hsel : ∀ (w n : Nat) (cert : List (List Bool)), CertInvDag s w n cert →
      ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ SelDagObl s w n cert p) :
    TrackInvDag (s + 1) := by
  obtain ⟨w, n, cert, hcert⟩ := h
  obtain ⟨p, hp, hplen, hobl⟩ := hsel w n cert hcert
  exact ⟨w, n, cert ++ [p], certInvDag_extend cert s w n p hcert hp hplen hobl⟩

/-- **THE CONDITIONAL CLOSURE (PROVEN, `trackInvAC0_all_conditional`'s
mirror):** given the selection hypothesis `SelDag`, the DAG-class invariant
holds at EVERY rung — by induction on s (the `Nat.rec` from the banked base
`trackInvDag_zero`): the step takes the certificate from the induction
hypothesis, `SelDag` at that instance produces the entering point p with its
two loads, and `certInvDag_extend` concludes rung s + 1. The theorem's value
is exactly that the selection argument instantiates `hSel`; nothing here
discharges it. -/
theorem trackInvDag_all_conditional (hSel : SelDag) : ∀ s : Nat, TrackInvDag s := by
  intro s
  induction s with
  | zero => exact trackInvDag_zero
  | succ s ih =>
    exact trackInvDag_step s ih (fun w n cert hcert => hSel s w n cert hcert)

/-- **THE FROM-ONE VARIANT (PROVEN):** the same closure with the induction
started at the banked base `trackInvDag_one` (A5 at rung 1, riding
BridgeAc0R's banked `a5_rich_resists` through the 1-gate DAG's honest leaf
form) — the 0-case is not needed here. -/
theorem trackInvDag_all_from_one_conditional (hSel : SelDag) :
    ∀ s : Nat, 1 ≤ s → TrackInvDag s := by
  have step : ∀ s : Nat, TrackInvDag s → TrackInvDag (s + 1) := fun s ih =>
    trackInvDag_step s ih (fun w n cert hcert => hSel s w n cert hcert)
  intro s hs
  induction s with
  | zero => exact absurd hs (by omega)
  | succ s ih =>
    cases s with
    | zero => exact trackInvDag_one
    | succ s' => exact step (s' + 1) (ih (by omega))

/-! ### 4. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE REPAIRED CONDITION-F'S FULL FORM: the forward half
  (`defPairFDag_coversEdag` — the label-cover, unconditional;
  `defPairFDag_hun` — the no-unrepairable-OFF-err gloss, unconditional;
  `defPairFDag_noOver_of_reach` — the no-over-coverage gloss, under the
  reachability); the S2-mirror biconditional
  (`defPairFDag_iff_repaired`, reachability as the standing hypothesis); the
  FULL packaged biconditional (`defPairFDag_iff_full`: the repaired
  condition F = the naive condition F PLUS the reachability side condition,
  both directions); the per-point cut dichotomy
  (`defeatsDag_pointwise_iff`) — `defeats3_cons_iff`'s honest cut analogue;
- THE BANKED NEGATIVES on the forward half:
  `defPairFDag_not_reachDerivable` (the reach conjunct is not derivable —
  exhibit `noReachEx`, an inert unreachable cut under a constant-TRUE top)
  and `defPairFDag_not_noOverDerivable` (the noOver gloss is not derivable —
  the B5H exhibit `cutEx` with an all-OFF certificate: the unwired cut fires
  while the circuit says FALSE);
- THE DICHOTOMY'S DAG FORM (`defeatsDag`, `errsOnDag`,
  `defeatsDag_or_errsOnDag`, constructively — the class-independent half);
- THE INVARIANT + THE STEP (`dagSupportW`/`dagWidth`/`ResistsDag`,
  `CertInvDag`, `TrackInvDag`, `cutReprDag`, `misclassDag`, `SelDagObl` with
  the two-form bridges `misclassDag_fdag_form` / `misclassDag_of_fdag_form`,
  and `certInvDag_extend` — closed, conditional on exactly the selection's
  two loads; decomposition: the CUT REPRESENTATION, since `rich_decomp`'s
  cons form is absent (`no_cons_decomp`));
- THE PACKAGING (`SelDag`, `selDag_iff_closure`, `selDag_elim`) and BOTH
  BANKED BASES (`trackInvDag_zero` — the empty-DAG base, A5's ON point errs
  on the constant-FALSE top; `trackInvDag_one` — riding BridgeAc0R's banked
  `a5_rich_resists` through the 1-gate DAG's honest leaf form: a `ref` at
  index 0 would dangle, so the single gate IS a leaf) and the conditional
  closures (`trackInvDag_step`, `trackInvDag_all_conditional`,
  `trackInvDag_all_from_one_conditional`).

**THE FALSIFIER, REALIZED (`dichotomy_half_dies`, kernel-checked):** the
pricing's Piece-3 falsifier — "the dichotomy half dying at the
every-gate-shared DAG" — is a THEOREM here: the every-gate-shared,
outs-empty exhibit `noCutEx` is cert-correct on the all-OFF certificate and
admits NO cut representation at rung 2 (nothing is reachable, so the cut's
side condition is unsatisfiable). The selection load's second clause
(cut-representability) is therefore NON-VACUOUS, and its failure mode is
real — carried, never claimed.

**WHAT STAYS OPEN (carried, never claimed):**

- `SelDag`'s DISCHARGE — the selection obligation at the DAG class: whether
  the witness-set certificate survives the repaired cut form (Route B's open
  question, untouched here);
- the cut-representability load's general form: which cert-correct
  (s+1)-gate DAG circuits DO admit a reachable cut (the outs-empty and
  all-dangling territory is excluded; the positive census is future work);
- the support/width side conditions ride the invariant unused by the step's
  transfer (the honest pin, as at S2) — their interaction with the DAG
  class's fragment pricing is not consumed here.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
schema, measure, predicate and datum above is a FILTER on the receipts and
the rows, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

end B5Q2
