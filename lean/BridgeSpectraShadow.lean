import SlotIIAtom

/-!
# Bridge spectra shadow: attainability/separation for three circuit betas

Attribution and scope. At the time of checking, the sister
bridge-instantiation room's `lean/BridgeInstShadow.lean` had NOT
landed in tree (checked by listing `lean/`; HEAD was the
product-candidate commit). Per instructions this file therefore
defines its own minimal gate-evaluation circuit datatype, marked
here as a local stand-in: tree circuits with const/input leaf
gates, NOT/AND/OR, an oracle leaf gate, an oracle-of-subcircuit
gate, and a lazy IF gate. It is kept compatible with the expected
bridge shape (gates AND/OR/NOT/const/inputs, oracle gates answered
by a mask `O : Nat -> Bool`) so the verdicts port if the sister
datatype lands with the same eval/query/step accounting. If the
sister evaluator instead evaluates both IF branches, or counts
steps/size differently, the B-consumed witness below must be
rechecked; B-size and B-steps gadgets use only always-evaluated
gates and are robust to that choice.

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. Every concrete check is kernel `decide`/`rfl` over the
structural evaluator `evalC`; there is no `native_decide` in this
file, so the axiom audit below itemizes no native chunk.

## Objects and the three betas

An object is `p = (c, a)` with `c : Circ` and assignment
`a : Nat -> Bool`. `evalC O a c = (value, queries, steps)` counts
oracle-gate evaluations as queries and evaluated gate nodes as
steps; the IF gate evaluates only the taken branch (this laziness
is exactly what makes consumed-style branching possible, as with
`rfind'` in SlotIIAtom section 38).

- (B-size) `κsize p = size p.1`: code-only (circuit-only), so the
  CodeClockShadow boundary applies in circuit form (replayed and
  proved generically below for any `κ : Obj -> Nat`).
  Cost: `(κsize p, queries O p)`.
- (B-steps) run-measured, TM2-steps analogue (SlotIIAtom section
  38 / loop_tm2slot_01 cost convention): the pair under oracle `O`
  is `(steps O p, queries O p)`, both coordinates measured on the
  same run. This is NOT of the frozen-`κ` form, so RichPad does
  not literally apply; a direct step-padding derivation is proved.
- (B-consumed) frozen-empty, P-N4* analogue:
  `κcons p = steps (fun _ => false) p`, cost under `O` is
  `(κcons p, queries O p)`, exactly the `clockFun` shape of
  SlotIIAtom section 38 with circuit steps for evalB2 steps.

## Headline verdicts (kernel-checked below)

- B-size: breaking-attainable, not separated, not full/spectrum
  rich. Oracle-attained `q` at size `K` satisfies `q ≤ K`
  (`queries_le_size`), and every `q ≤ K` is empty-attained in the
  size-`K` fiber by an oracle chain padded with NOTs
  (`exists_empty_size_queries`). Full richness fails at `(1, 2)`.
  So the code-only iff fires: `¬SeparatedκC κsize`, and spectrum
  richness fails. Pump-style RichPadC (all `q`, any fiber) is
  false for size, as in the OCode size clock: breaking
  attainability here is the restricted form, not RichPad.
- B-steps: breaking-attainable, derived by NOT step-padding:
  every pair `(t, q)` with `1 ≤ t` and `q ≤ t` is empty-attained
  (`exists_empty_steps`), and every oracle pair lies in that
  region (`queries_le_steps`, `steps_pos`). No gap at any tested
  size; in fact at all sizes, for this evaluator.
- B-consumed: SEPARATED. Witness `branchCirc`: empty run takes
  the lazy else branch (consumed `3`, queries `1`), while the
  always-true oracle takes the then branch (`oracleChain 4`) for
  `6` queries at frozen beta `3`. Every circuit with empty steps
  `3` has empty queries at most `3` (`queries_le_steps`), so
  `(3, 6)` is oracle-attained and empty-unattainable in its
  fiber (`consumed_separated`). By the replayed iff this kills
  breaking and full attainability, and RichPadC for `κcons`
  (which would imply attainability) is false.
-/

namespace BridgeSpectraShadow

open SlotIIAtom

/-! ## Circuit datatype (local stand-in, see header attribution) -/

inductive Circ where
  | constF : Circ
  | constT : Circ
  | input (i : Nat) : Circ
  | oracleLeaf (k : Nat) : Circ
  | notC (c : Circ) : Circ
  | andC (a b : Circ) : Circ
  | orC (a b : Circ) : Circ
  | oracleOf (c : Circ) : Circ
  | iteC (cond a b : Circ) : Circ
deriving DecidableEq, Repr

/-- Structural evaluator: returns (value, queries, steps).
AND/OR/NOT/oracleOf always evaluate their subcircuits; `iteC` is
lazy and evaluates only the taken branch. -/
def evalC (O a : Nat -> Bool) : Circ -> Bool × Nat × Nat
  | .constF => (false, 0, 1)
  | .constT => (true, 0, 1)
  | .input i => (a i, 0, 1)
  | .oracleLeaf k => (O k, 1, 1)
  | .notC c =>
    let r := evalC O a c
    (!r.1, r.2.1, r.2.2 + 1)
  | .andC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 && r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .orC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 || r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .oracleOf c =>
    let r := evalC O a c
    (O (if r.1 then 1 else 0), r.2.1 + 1, r.2.2 + 1)
  | .iteC cond x y =>
    let r := evalC O a cond
    let r2 := if r.1 then evalC O a x else evalC O a y
    (r2.1, r.2.1 + r2.2.1, r.2.2 + r2.2.2 + 1)

def queriesOf (O a : Nat -> Bool) (c : Circ) : Nat := (evalC O a c).2.1

def stepsOf (O a : Nat -> Bool) (c : Circ) : Nat := (evalC O a c).2.2

def sizeC : Circ -> Nat
  | .constF => 1
  | .constT => 1
  | .input _ => 1
  | .oracleLeaf _ => 1
  | .notC c => 1 + sizeC c
  | .andC x y => 1 + sizeC x + sizeC y
  | .orC x y => 1 + sizeC x + sizeC y
  | .oracleOf c => 1 + sizeC c
  | .iteC cond x y => 1 + sizeC cond + sizeC x + sizeC y

theorem sizeC_pos : ∀ c : Circ, 1 ≤ sizeC c := by
  intro c
  cases c <;> simp [sizeC] <;> omega

/-- Queries never exceed evaluated steps, for every oracle and
assignment: each query is an evaluated oracle gate. This is the
circuit analogue of `evalB2_queries_le_consumed`. -/
theorem queries_le_steps (O a : Nat -> Bool) :
    ∀ c : Circ, queriesOf O a c ≤ stepsOf O a c := by
  intro c
  induction c with
  | constF => simp [queriesOf, stepsOf, evalC]
  | constT => simp [queriesOf, stepsOf, evalC]
  | input i => simp [queriesOf, stepsOf, evalC]
  | oracleLeaf k => simp [queriesOf, stepsOf, evalC]
  | notC c ih =>
    simp only [queriesOf, stepsOf] at ih
    simp only [queriesOf, stepsOf, evalC]
    omega
  | andC x y ihx ihy =>
    simp only [queriesOf, stepsOf] at ihx ihy
    simp only [queriesOf, stepsOf, evalC]
    omega
  | orC x y ihx ihy =>
    simp only [queriesOf, stepsOf] at ihx ihy
    simp only [queriesOf, stepsOf, evalC]
    omega
  | oracleOf c ih =>
    simp only [queriesOf, stepsOf] at ih
    simp only [queriesOf, stepsOf, evalC]
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [queriesOf, stepsOf] at ihc ihx ihy
    by_cases h : (evalC O a cond).1 = true
    · simp [queriesOf, stepsOf, evalC, h]
      omega
    · have hf : (evalC O a cond).1 = false := by
        cases h2 : (evalC O a cond).1 <;> simp_all
      simp [queriesOf, stepsOf, evalC, hf]
      omega

/-- Queries at any oracle never exceed syntactic size. The load
bearing bound for B-size: fiber spectra at size `K` live in
`q ≤ K` at every oracle, empty included. -/
theorem queries_le_size (O a : Nat -> Bool) :
    ∀ c : Circ, queriesOf O a c ≤ sizeC c := by
  intro c
  induction c with
  | constF => simp [queriesOf, sizeC, evalC]
  | constT => simp [queriesOf, sizeC, evalC]
  | input i => simp [queriesOf, sizeC, evalC]
  | oracleLeaf k => simp [queriesOf, sizeC, evalC]
  | notC c ih =>
    simp only [queriesOf] at ih
    simp only [queriesOf, sizeC, evalC]
    omega
  | andC x y ihx ihy =>
    simp only [queriesOf] at ihx ihy
    simp only [queriesOf, sizeC, evalC]
    omega
  | orC x y ihx ihy =>
    simp only [queriesOf] at ihx ihy
    simp only [queriesOf, sizeC, evalC]
    omega
  | oracleOf c ih =>
    simp only [queriesOf] at ih
    simp only [queriesOf, sizeC, evalC]
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [queriesOf] at ihc ihx ihy
    by_cases h : (evalC O a cond).1 = true
    · simp [queriesOf, sizeC, evalC, h]
      omega
    · have hf : (evalC O a cond).1 = false := by
        cases h2 : (evalC O a cond).1 <;> simp_all
      simp [queriesOf, sizeC, evalC, hf]
      omega

theorem steps_pos (O a : Nat -> Bool) :
    ∀ c : Circ, 1 ≤ stepsOf O a c := by
  intro c
  induction c with
  | constF => simp [stepsOf, evalC]
  | constT => simp [stepsOf, evalC]
  | input i => simp [stepsOf, evalC]
  | oracleLeaf k => simp [stepsOf, evalC]
  | notC c ih =>
    simp only [stepsOf] at ih
    simp only [stepsOf, evalC]
    omega
  | andC x y ihx ihy =>
    simp only [stepsOf] at ihx ihy
    simp only [stepsOf, evalC]
    omega
  | orC x y ihx ihy =>
    simp only [stepsOf] at ihx ihy
    simp only [stepsOf, evalC]
    omega
  | oracleOf c ih =>
    simp only [stepsOf] at ih
    simp only [stepsOf, evalC]
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [stepsOf] at ihc ihx ihy
    by_cases h : (evalC O a cond).1 = true
    · simp [stepsOf, evalC, h]
    · have hf : (evalC O a cond).1 = false := by
        cases h2 : (evalC O a cond).1 <;> simp_all
      simp [stepsOf, evalC, hf]

/-! ## Gadgets: oracle chain pump and NOT padding -/

/-- Oracle chain: `n` oracle-of nodes over an oracle leaf.
Size, steps and queries are all `n + 1`, at every oracle and
every assignment (answers vary, counts do not). -/
def oracleChain : Nat -> Circ
  | 0 => .oracleLeaf 0
  | n + 1 => .oracleOf (oracleChain n)

theorem oracleChain_size : ∀ n, sizeC (oracleChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [oracleChain, sizeC, ih]; omega

theorem oracleChain_queries (O a : Nat -> Bool) :
    ∀ n, queriesOf O a (oracleChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [queriesOf] at ih
    simp only [oracleChain, queriesOf, evalC]
    omega

theorem oracleChain_steps (O a : Nat -> Bool) :
    ∀ n, stepsOf O a (oracleChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stepsOf] at ih
    simp only [oracleChain, stepsOf, evalC]
    omega

/-- Query pump for every count `q`: empty queries exactly `q`. -/
def pumpCirc : Nat -> Circ
  | 0 => .constF
  | q + 1 => oracleChain q

theorem pumpCirc_queries (O a : Nat -> Bool) :
    ∀ q, queriesOf O a (pumpCirc q) = q := by
  intro q
  cases q with
  | zero => rfl
  | succ q => simp [pumpCirc, oracleChain_queries]

theorem pumpCirc_size_le : ∀ q, sizeC (pumpCirc q) ≤ q + 1 := by
  intro q
  cases q with
  | zero => simp [pumpCirc, sizeC]
  | succ q => simp [pumpCirc, oracleChain_size]

/-- NOT padding: adds one evaluated node (one size unit, one
step) and no queries. The circuit analogue of padPair, except
that here padding deliberately raises size and steps. -/
def notChain : Nat -> Circ -> Circ
  | 0, c => c
  | n + 1, c => .notC (notChain n c)

theorem notChain_size (n : Nat) (c : Circ) :
    sizeC (notChain n c) = sizeC c + n := by
  induction n generalizing c with
  | zero => simp [notChain]
  | succ n ih => simp [notChain, sizeC, ih]; omega

theorem notChain_queries (O a : Nat -> Bool) (n : Nat) (c : Circ) :
    queriesOf O a (notChain n c) = queriesOf O a c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := ih c
    simp only [queriesOf] at h
    simp only [notChain, queriesOf, evalC]
    exact h

theorem notChain_steps (O a : Nat -> Bool) (n : Nat) (c : Circ) :
    stepsOf O a (notChain n c) = stepsOf O a c + n := by
  induction n generalizing c with
  | zero => simp [notChain]
  | succ n ih =>
    have h := ih c
    simp only [stepsOf] at h
    simp only [notChain, stepsOf, evalC]
    omega

def emptyO : Nat -> Bool := fun _ => false

def falseA : Nat -> Bool := fun _ => false

/-! ## (B-size) gadget spectrum: every `q ≤ K` at size `K`, empty -/

theorem exists_empty_size_queries {K q : Nat} (hK : 1 ≤ K) (hq : q ≤ K) :
    ∃ c, sizeC c = K ∧ queriesOf emptyO falseA c = q := by
  cases q with
  | zero =>
    refine ⟨notChain (K - 1) .constF, ?_, ?_⟩
    · rw [notChain_size]; simp [sizeC]; omega
    · rw [notChain_queries]; rfl
  | succ q =>
    -- q+1 ≤ K, so K ≥ 1; pad oracleChain q (size q+1, queries q+1)
    -- with K-(q+1) NOTs. Here the target count is q+1.
    refine ⟨notChain (K - (q + 1)) (oracleChain q), ?_, ?_⟩
    · rw [notChain_size, oracleChain_size]; omega
    · rw [notChain_queries, oracleChain_queries]

/-- (B-steps) gadget spectrum: every `(t, q)` with `1 ≤ t`,
`q ≤ t` is attained at the empty oracle. -/
theorem exists_empty_steps {t q : Nat} (ht : 1 ≤ t) (hq : q ≤ t) :
    ∃ c, stepsOf emptyO falseA c = t ∧ queriesOf emptyO falseA c = q := by
  cases q with
  | zero =>
    refine ⟨notChain (t - 1) .constF, ?_, ?_⟩
    · rw [notChain_steps]; simp [stepsOf, evalC]; omega
    · rw [notChain_queries]; rfl
  | succ q =>
    refine ⟨notChain (t - (q + 1)) (oracleChain q), ?_, ?_⟩
    · rw [notChain_steps, oracleChain_steps]; omega
    · rw [notChain_queries, oracleChain_queries]

/-! ## Generic frozen-clock attainability (CodeClockShadow replay)

For any `κ : Obj -> Nat` with `Obj = Circ × (Nat -> Bool)` and
cost `(κ p, queries O p)`, separation is exactly the failure of
breaking attainability, and spectrum-richness is exactly full
attainability. Proofs are the CodeClockShadow proofs with
`tmCost` replaced by `queriesOf`; attribution in the header. -/

abbrev Obj := Circ × (Nat -> Bool)

def costκ (κ : Obj -> Nat) (O : Nat -> Bool) (p : Obj) : Nat × Nat :=
  (κ p, queriesOf O p.2 p.1)

def AttainableκC (κ : Obj -> Nat) : Prop :=
  ∀ (p : Obj) (q : Nat), ∃ p', κ p' = κ p
    ∧ queriesOf emptyO p'.2 p'.1 = q

def AttainableBreakingκC (κ : Obj -> Nat) : Prop :=
  ∀ (p : Obj) (q : Nat),
    (∃ O, queriesOf O p.2 p.1 = q) ->
    ∃ p', κ p' = κ p ∧ queriesOf emptyO p'.2 p'.1 = q

def SeparatedκC (κ : Obj -> Nat) : Prop :=
  ∃ (p : Obj) (q : Nat),
    (∃ O, queriesOf O p.2 p.1 = q)
    ∧ (∀ p', κ p' = κ p -> queriesOf emptyO p'.2 p'.1 ≠ q)

def SpectrumRichκC (κ : Obj -> Nat) : Prop :=
  ∀ (c q : Nat), (∃ p, κ p = c) ->
    ∃ p, κ p = c ∧ queriesOf emptyO p.2 p.1 = q

theorem not_attainable_of_separatedC {κ : Obj -> Nat}
    (hS : SeparatedκC κ) : ¬ AttainableκC κ := by
  obtain ⟨p, q, _hor, hsep⟩ := hS
  intro hA
  obtain ⟨p', hκ, hcost⟩ := hA p q
  exact hsep p' hκ hcost

theorem not_attainableBreaking_of_separatedC {κ : Obj -> Nat}
    (hS : SeparatedκC κ) : ¬ AttainableBreakingκC κ := by
  obtain ⟨p, q, hor, hsep⟩ := hS
  intro hA
  obtain ⟨p', hκ, hcost⟩ := hA p q hor
  exact hsep p' hκ hcost

/-- REPLAYED boundary (breaking form): separation is exactly the
failure of breaking attainability, for circuit frozen clocks. -/
theorem attainableBreaking_iff_not_separatedC {κ : Obj -> Nat} :
    AttainableBreakingκC κ ↔ ¬ SeparatedκC κ := by
  classical
  constructor
  · intro hB hS
    exact not_attainableBreaking_of_separatedC hS hB
  · intro hnot p q hor
    by_cases hex : ∃ p', κ p' = κ p
        ∧ queriesOf emptyO p'.2 p'.1 = q
    · exact hex
    · exfalso
      apply hnot
      refine ⟨p, q, hor, ?_⟩
      intro p' hκ hcost
      exact hex ⟨p', hκ, hcost⟩

/-- REPLAYED boundary (full form): spectrum-richness is exactly
full attainability, for circuit frozen clocks. -/
theorem spectrumRich_iff_attainableC {κ : Obj -> Nat} :
    SpectrumRichκC κ ↔ AttainableκC κ := by
  constructor
  · intro hR p q
    obtain ⟨p', hκ, hcost⟩ := hR (κ p) q ⟨p, rfl⟩
    exact ⟨p', hκ, hcost⟩
  · intro hA c q ⟨p, hp⟩
    obtain ⟨p', hκ, hcost⟩ := hA p q
    refine ⟨p', by rw [hκ, hp], ?_⟩
    exact hcost

theorem attainableBreaking_of_attainableC {κ : Obj -> Nat}
    (hA : AttainableκC κ) : AttainableBreakingκC κ :=
  fun _p _q _hor => hA _p _q

/-! ## RichPadC: circuit padded-pump richness (RichnessShadow replay)

`RichPadC κ`: for every object `p` and count `q`, some NOT-padded
query pump (at some assignment) has empty queries `q` and the
same `κ` value as `p`. It implies breaking attainability (same
proof shape as `attainableBreakingClock_of_richPad`). It is
sufficient, not necessary: B-size below is breaking-attainable
while RichPadC fails, because RichPadC demands every `q` in
every fiber, including `q > K`. -/

def RichPadC (κ : Obj -> Nat) : Prop :=
  ∀ (p : Obj) (q : Nat), ∃ k a',
    κ (notChain k (pumpCirc q), a') = κ p

theorem richPadC_imp_attainableBreaking {κ : Obj -> Nat}
    (hR : RichPadC κ) : AttainableBreakingκC κ := by
  intro p q _hor
  obtain ⟨k, a', hκ⟩ := hR p q
  refine ⟨(notChain k (pumpCirc q), a'), hκ, ?_⟩
  rw [notChain_queries, pumpCirc_queries]

/-! ## (B-size) verdict -/

def κsize (p : Obj) : Nat := sizeC p.1

/-- B-size is breaking-attainable: an oracle-attained count at
size `K` is at most `K`, and the gadget spectrum attains every
such count at the empty oracle in the same size fiber. -/
theorem size_attainableBreaking : AttainableBreakingκC κsize := by
  intro p q hor
  obtain ⟨O, hO⟩ := hor
  have hq : q ≤ κsize p := by
    rw [← hO]
    exact queries_le_size O p.2 p.1
  have hK : 1 ≤ κsize p := sizeC_pos p.1
  obtain ⟨c', hsize, hq'⟩ := exists_empty_size_queries hK hq
  exact ⟨(c', falseA), hsize, hq'⟩

theorem size_not_separated : ¬ SeparatedκC κsize :=
  attainableBreaking_iff_not_separatedC.mp size_attainableBreaking

/-- B-size is not full-attainable / not spectrum-rich: fiber
`K = 1` at count `2` is empty-empty, since empty queries at
size 1 are at most 1. Breaking versus full differ here exactly
as in the CodeClockShadow middle clock. -/
theorem size_not_spectrumRich : ¬ SpectrumRichκC κsize := by
  intro hR
  obtain ⟨p', hκ, hq⟩ := hR 1 2 ⟨(.constF, falseA), rfl⟩
  have hle := queries_le_size emptyO p'.2 p'.1
  rw [show κsize p' = sizeC p'.1 from rfl] at hκ
  omega

theorem size_not_attainable : ¬ AttainableκC κsize :=
  fun hA => size_not_spectrumRich (spectrumRich_iff_attainableC.mpr hA)

/-- RichPadC fails for B-size (pump for `q = 2` already has
size at least 2 in every NOT padding, so it cannot sit in the
size-1 fiber), yet breaking attainability holds above: RichPadC
is sufficient, not necessary, in circuit form too. -/
theorem size_not_richPadC : ¬ RichPadC κsize := by
  intro hR
  obtain ⟨k, _a', hκ⟩ := hR (.constF, falseA) 2
  have h1 : sizeC (notChain k (pumpCirc 2)) ≥ 2 := by
    have hq := queries_le_size emptyO _a' (notChain k (pumpCirc 2))
    rw [notChain_queries, pumpCirc_queries] at hq
    omega
  simp only [κsize] at hκ
  have hc1 : sizeC Circ.constF = 1 := rfl
  omega

/-! ## (B-steps) verdict: run-measured pairs, derived -/

def costSteps (O : Nat -> Bool) (p : Obj) : Nat × Nat :=
  (stepsOf O p.2 p.1, queriesOf O p.2 p.1)

/-- Every oracle steps-pair is empty-attained: oracle pairs lie
in the region `1 ≤ t`, `q ≤ t`, and the gadget spectrum covers
that whole region at the empty oracle. This is the TM2-steps
derivation in circuit form: NOT chains pad steps exactly as
pop/chain_stmt padding pads TM2 steps, and oracle chains vary
queries independently. No separation hypothesis is available:
steps and queries are measured on the same run. -/
theorem steps_attainableBreaking :
    ∀ (p : Obj) (O : Nat -> Bool), ∃ p',
      costSteps emptyO p' = costSteps O p := by
  intro p O
  have ht : 1 ≤ stepsOf O p.2 p.1 := steps_pos O p.2 p.1
  have hq : queriesOf O p.2 p.1 ≤ stepsOf O p.2 p.1 :=
    queries_le_steps O p.2 p.1
  obtain ⟨c', hsteps, hqueries⟩ := exists_empty_steps ht hq
  exact ⟨(c', falseA), Prod.ext hsteps hqueries⟩

/-- Region exactness for B-steps (empty side): no empty pair
with `q > t` exists either, so the gadget region is the whole
empty spectrum shape, not an artefact of a restricted pump. -/
theorem steps_empty_region {t q : Nat} (p : Obj)
    (h : costSteps emptyO p = (t, q)) : 1 ≤ t ∧ q ≤ t := by
  have h1 := steps_pos emptyO p.2 p.1
  have h2 := queries_le_steps emptyO p.2 p.1
  have ht : stepsOf emptyO p.2 p.1 = t := congrArg Prod.fst h
  have hq : queriesOf emptyO p.2 p.1 = q := congrArg Prod.snd h
  omega

/-! ## (B-consumed) verdict: separated by lazy branching -/

def κcons (p : Obj) : Nat := stepsOf emptyO p.2 p.1

/-- Branching witness: lazy IF on oracle leaf 0; the then branch
is a 5-query oracle chain, the else branch is a constant.
Empty run: steps 3, queries 1. Always-true oracle: queries 6 at
the same frozen empty beta 3. -/
def branchCirc : Circ := .iteC (.oracleLeaf 0) (oracleChain 4) .constF

theorem branchCirc_empty_steps : stepsOf emptyO falseA branchCirc = 3 := by
  decide

theorem branchCirc_empty_queries : queriesOf emptyO falseA branchCirc = 1 := by
  decide

theorem branchCirc_oracle_queries :
    queriesOf (fun _ => true) falseA branchCirc = 6 := by
  decide

theorem branchCirc_oracle_steps :
    stepsOf (fun _ => true) falseA branchCirc = 7 := by
  decide

theorem branchCirc_size : sizeC branchCirc = 8 := by
  decide

/-- SEPARATION for B-consumed at the witness pair `(3, 6)`: the
always-true oracle attains 6 queries at frozen beta 3, while
every object in the beta-3 fiber has empty queries at most 3
by `queries_le_steps` at the empty oracle. Kernel-checked
witness, not a probe. -/
theorem consumed_separated : SeparatedκC κcons := by
  refine ⟨(branchCirc, falseA), 6, ?_, ?_⟩
  · exact ⟨fun _ => true, branchCirc_oracle_queries⟩
  · intro p' hκ hq
    have hle : queriesOf emptyO p'.2 p'.1 ≤ stepsOf emptyO p'.2 p'.1 :=
      queries_le_steps emptyO p'.2 p'.1
    have hκ3 : κcons p' = 3 := by
      rw [hκ]
      exact branchCirc_empty_steps
    rw [hq] at hle
    simp only [κcons] at hκ3
    omega

theorem consumed_not_attainableBreaking :
    ¬ AttainableBreakingκC κcons :=
  not_attainableBreaking_of_separatedC consumed_separated

theorem consumed_not_attainable : ¬ AttainableκC κcons :=
  not_attainable_of_separatedC consumed_separated

theorem consumed_not_spectrumRich : ¬ SpectrumRichκC κcons :=
  fun hR => consumed_not_attainable (spectrumRich_iff_attainableC.mp hR)

/-- RichPadC transfer contrapositive for B-consumed: RichPadC
would imply breaking attainability (`richPadC_imp_attainableBreaking`),
which separation kills, so RichPadC is false at `κcons`. Directly:
a padded pump with 6 empty queries has empty steps at least 6,
so it cannot sit in the beta-3 fiber. -/
theorem consumed_not_richPadC : ¬ RichPadC κcons := by
  intro hR
  exact consumed_not_attainableBreaking
    (richPadC_imp_attainableBreaking hR)

/-! ## Finite spectra over an explicit small list (PROBE label)

The list below is explicit and not claimed exhaustive. Membership
and non-membership over this list are kernel `decide` checks and
are labelled probe in the loop record; the separation and
attainability theorems above are the load-bearing claims and do
not depend on this list. -/

def smallCircuits : List Circ :=
  [.constF, .constT, .input 0, .oracleLeaf 0,
   .notC .constF, .oracleOf .constF,
   oracleChain 1, oracleChain 2, oracleChain 3,
   .andC (.oracleLeaf 0) (.oracleLeaf 1),
   .iteC (.oracleLeaf 0) (oracleChain 2) .constF,
   branchCirc,
   notChain 2 .constF]

def smallAssigns : List (Nat -> Bool) := [falseA, fun _ => true]

/-- Empty size-fiber spectra over the explicit list. -/
def sizeSpectrum (K : Nat) : List (Nat × Nat) :=
  smallCircuits.flatMap fun c =>
    if sizeC c = K then
      smallAssigns.map fun a => (K, queriesOf emptyO a c)
    else []

/-- Empty consumed-fiber spectra over the explicit list. -/
def consumedSpectrum (K : Nat) : List (Nat × Nat) :=
  smallCircuits.flatMap fun c =>
    smallAssigns.filterMap fun a =>
      if stepsOf emptyO a c = K then some (K, queriesOf emptyO a c)
      else none

/-- PROBE (explicit list only, kernel decide): size-3 fiber over
the list contains counts 0 and 2, size-4 fiber contains (4,4)
(oracleChain 3); count 5 at size 4 is absent from the list,
consistent with the theorem bound `queries_le_size` (which is
what proves full richness fails). -/
theorem size_spectrum_probe :
    (3, 0) ∈ sizeSpectrum 3 ∧ (3, 2) ∈ sizeSpectrum 3
    ∧ (4, 4) ∈ sizeSpectrum 4 ∧ (4, 5) ∉ sizeSpectrum 4 := by
  decide

/-- PROBE (explicit list only, kernel decide): consumed fiber 3
over the list contains (3,1) (branchCirc empty) and (3,3)
(oracleChain 2), and not (3,6). The theorem above proves (3,6)
absent from the whole fiber, not just this list. -/
theorem consumed_spectrum_probe :
    (3, 1) ∈ consumedSpectrum 3 ∧ (3, 3) ∈ consumedSpectrum 3
    ∧ (3, 6) ∉ consumedSpectrum 3 := by
  decide

/-- PROBE (explicit list only, kernel decide): steps pairs over
the list include (3,1) empty branch and (7,6) under the
always-true oracle for branchCirc, illustrating run-measured
steps moving together with the branch taken. -/
theorem steps_probe :
    stepsOf emptyO falseA branchCirc = 3
    ∧ queriesOf emptyO falseA branchCirc = 1
    ∧ stepsOf (fun _ => true) falseA branchCirc = 7
    ∧ queriesOf (fun _ => true) falseA branchCirc = 6 := by
  decide

#print axioms queries_le_steps
#print axioms queries_le_size
#print axioms oracleChain_queries
#print axioms notChain_steps
#print axioms exists_empty_size_queries
#print axioms exists_empty_steps
#print axioms attainableBreaking_iff_not_separatedC
#print axioms spectrumRich_iff_attainableC
#print axioms richPadC_imp_attainableBreaking
#print axioms size_attainableBreaking
#print axioms size_not_separated
#print axioms size_not_spectrumRich
#print axioms size_not_attainable
#print axioms size_not_richPadC
#print axioms steps_attainableBreaking
#print axioms branchCirc_empty_steps
#print axioms branchCirc_oracle_queries
#print axioms consumed_separated
#print axioms consumed_not_attainableBreaking
#print axioms consumed_not_richPadC
#print axioms size_spectrum_probe
#print axioms consumed_spectrum_probe

end BridgeSpectraShadow
