import SlotIIAtom

/-!
# Bridge coding shadow (loop_bridgecoding_01): B0 coding + B1 grounding attempt

Standalone shadow file (`import SlotIIAtom` only). Sister files
`BridgeInstShadow.lean` / `BridgeTransferShadow.lean` are read-only
references; the `Circ`/`evalC` objects below are REPLAYED from
`BridgeInstShadow.lean` (attribution per section), not imported.
No P=NP claim, no P!=NP claim, no circuit lower-bound claim. The
STOC 2026 / cslib-frontier items in section 6 are CONDITIONAL-EXTERNAL
skeleton fields only (named shapes, no proof), in the
`WilliamsSourceNotes.lean` pattern.

## Route chosen for B0: (a) Nat coding + primitive-recursive evalNum + code

Route (b) (embedding into the upstream SymAnd circuit datatype) was NOT
taken: the upstream clone (`cslib-frontier-latest`, commit recorded in
`papers/loop_bridgecoding_01.md`) is not a lake dependency of this
repo, and its `RealAccThrCircuit`/`AccThrCircuit` fragment has no
analogue for the two BridgeInst-specific gate forms: `oracleLeaf` /
`oracleOf` (oracle-query gates counted during evaluation) and lazy
`iteC` (only the taken branch is evaluated/counted). Those fragments
stay BridgeInst-local in every coding below; the oracle-free fragment
(oracleFree, section 5) is the fragment for which the TM-grade
discharge is proved.

B0 programme (section 2-4), all kernel-checked:

- `encode : Circ → Nat` (tag/payload `Nat.pair` tree code) and a
  fuel-bounded `decodeAux`/`decode : Nat → Circ` with the coding
  retraction `decode_encode : decode (encode c) = c` (kernel), hence
  `encode` injective. This is the `decode ∘ encode = id` direction
  asked for in B0; the reverse `BridgeData.encode_decode` direction
  (surjectivity onto ALL of `OCode × Nat`) is NOT claimed.
- `evalNum acode ocode c : Nat` (packed `pair value (pair queries
  steps)`, bit extraction `(a / 2^i) % 2`), proved equal to the
  packed `evalC` triple at the coded oracle `fun k => testBit ocode k`
  and coded assignment `assign acode` (`evalNum_correct`).
- `primrec_evalNumFun`: for every circuit `c`, the packed-input
  function `fun n => evalNum n.unpair.1 n.unpair.2 c` is primitive
  recursive (induction on `c`, Mathlib `Primrec` combinators,
  `Primrec.nat_div`/`nat_mod`/`nat_add`/`nat_mul`/`nat_sub`).
- `exists_evalCode`: hence a `Nat.Partrec.Code` computing the packed
  eval triple from packed `(assignment code, oracle code)`
  (`Nat.Partrec.of_primrec` + `Nat.Partrec.Code.exists_code`), and
  `evalCodecorrect` restating it at `Nat.pair acode ocode`.
- `evalCode_tm2`: via the code, SlotIIAtom §28
  `tm2_execute_translateCodeExt` gives a TM2 execution halting with
  `[evalNum acode ocode c]` (value/queries/steps as data in the
  output word). This grounds the VALUE (with the triple as data),
  not the `tmCost` query currency (see B1 below).

## B1 verdict (section 5), per fragment

BridgeData B1 (`tm_grounded`, BridgeTransferShadow) in its tmCost
form is: `costO O A = tmCost O' (beta (encode A)) (encode A).1
(encode A).2`. At BridgeInst grade (`oracleCostBridge`, frozen empty
`bridgeBeta`), the discharge status proved here is:

- consumed frozen shape (`bridgeBeta`): PROVED by definition
  (`oracleCostBridge_frozen`, rfl form).
- size frozen shape (`circSize`): PROVED by definition
  (`sizeCost_frozen`, rfl form).
- steps run-measured frozen form: FALSE
  (`steps_not_frozen_bridge`): `branchCirc` has empty steps 3 and
  always-true-oracle steps 7, so no frozen `beta` represents the
  run-measured steps cost. (Replay/extension of
  BridgeTransferShadow `b1_steps_not_frozen` at BridgeInst Alg grade.)
- tmCost form, oracle-free fragment: DISCHARGED
  (`b1_oracleFree_discharged`): for `oracleFree c`, queries are 0
  under every oracle, and the query-free embedded code
  `OCode.embed code_c` has `tmCost O' (bridgeBeta p) (embed code_c) x
  = (bridgeBeta p, 0)` at every fuel/oracle/input (embed query count
  is 0 on success, `(fuel, 0)` on failure), which is exactly
  `oracleCostBridge O p`.
- tmCost form, oracle fragment (route (a) coding): GAP stands, with
  a concrete mismatch for THIS coding (`b1_oracle_fragment_gap`):
  `branchCirc` at the always-true oracle has
  `oracleCostBridge = (3, 6)`, while every query-free embedded code
  has `tmCost = (3, 0)` at fuel 3. This is not an impossibility proof
  for all codings (a query-counting OCode coding is not ruled out);
  it shows the (a)-route embed coding does not discharge B1 outside
  the oracle-free fragment. `GAP_CIRCUIT_TM_GROUNDING` therefore
  stands for the oracle and run-steps fragments, with the exact
  fragment list above.

## Section 6 (STOC 2026 skeleton)

`Stoc2026Thm11Hyp` / `Stoc2026Thm12Hyp`: CONDITIONAL-EXTERNAL named
fields with arithmetic SHADOW shapes (ours, not the external
statements). Caveats recorded in the section header: Thm 1.1 has the
`f ∈ E^NP` hypothesis and the `THR∘THR` / `SYM∘THR` classes are not
defined here; Thm 1.2 is the CAPP algorithm existence. No proof claim.
The cslib-frontier PR #15860 endpoint inventory (verified in the
clone at the recorded commit) is in the loop record, cited there as
external conditional inputs only.
-/

namespace BridgeCodingShadow

open SlotIIAtom

/-! ## 1. Replay block: BridgeInstShadow Circ/evalC accounting (read-only sister)

Replayed verbatim in shape from `BridgeInstShadow.lean` sections 1, 3, 4
(`Circ`, `assign`, `evalC`, `circSize`, `oChain`, `Alg`, `bridgeBeta`,
`oracleCostBridge`, `QbBridge`, `branchCirc`), with attribution. The
sister file is not imported (shadow files are not libraries in this
repo) and not edited. -/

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

/-- Assignment from a Nat code: bit `i` of the code (replayed). -/
def assign (code : Nat) (i : Nat) : Bool := Nat.testBit code i

/-- Structural evaluator `(value, queries, steps)` (replayed). -/
def evalC (O a : Nat → Bool) : Circ → Bool × Nat × Nat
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

/-- Node count (replayed). -/
def circSize : Circ → Nat
  | .constF => 1
  | .constT => 1
  | .input _ => 1
  | .oracleLeaf _ => 1
  | .notC c => 1 + circSize c
  | .andC a b => 1 + circSize a + circSize b
  | .orC a b => 1 + circSize a + circSize b
  | .oracleOf c => 1 + circSize c
  | .iteC cond a b => 1 + circSize cond + circSize a + circSize b

/-- Oracle chain on `oracleLeaf 0` (replayed from sister section 3). -/
def oChain : Nat → Circ
  | 0 => .oracleLeaf 0
  | n + 1 => .oracleOf (oChain n)

/-- Slot algorithm type (replayed): circuit paired with assignment code. -/
abbrev Alg := Circ × Nat

/-- Frozen-empty beta (replayed): empty-oracle steps of `p`. -/
def bridgeBeta (p : Alg) : Nat :=
  (evalC (fun _ => false) (assign p.2) p.1).2.2

/-- Boolean-oracle cost (replayed): `(empty steps, queries under O)`. -/
def oracleCostBridge (O : Nat → Bool) (p : Alg) : Cost :=
  (bridgeBeta p, (evalC O (assign p.2) p.1).2.1)

/-- Gap circuit (replayed): lazy branch on oracle bit 0. -/
def branchCirc : Circ := .iteC (.oracleLeaf 0) (oChain 4) .constF

theorem branchCirc_empty :
    evalC (fun _ => false) (assign 0) branchCirc = (false, 1, 3) := by
  decide

theorem branchCirc_true_oracle :
    evalC (fun _ => true) (assign 0) branchCirc = (true, 6, 7) := by
  decide

theorem branchCirc_beta : bridgeBeta (branchCirc, 0) = 3 := by
  unfold bridgeBeta
  rw [branchCirc_empty]

/-- B1 consumed frozen shape, PROVED by definition: the
BridgeInst cost is in frozen `(bridgeBeta p, queries)` form. -/
theorem oracleCostBridge_frozen (O : Nat → Bool) (p : Alg) :
    oracleCostBridge O p
      = (bridgeBeta p, (evalC O (assign p.2) p.1).2.1) :=
  rfl

/-- Size-beta cost (replayed shape): bits := `circSize`. -/
def sizeCost (O : Nat → Bool) (p : Alg) : Cost :=
  (circSize p.1, (evalC O (assign p.2) p.1).2.1)

/-- B1 size frozen shape, PROVED by definition. -/
theorem sizeCost_frozen (O : Nat → Bool) (p : Alg) :
    sizeCost O p = (circSize p.1, (evalC O (assign p.2) p.1).2.1) :=
  rfl

/-- Run-measured steps cost at BridgeInst Alg grade (NOT frozen:
the steps coordinate is measured on the actual `O` run). -/
def runCost (O : Nat → Bool) (p : Alg) : Cost :=
  ((evalC O (assign p.2) p.1).2.2, (evalC O (assign p.2) p.1).2.1)

/-- B1 steps frozen form at BridgeInst grade: FALSE. No frozen
`β : Alg → Nat` represents `runCost`: at `branchCirc` the empty run
has steps 3 and the always-true run has steps 7, same `Alg` point.
(Extension of BridgeTransferShadow `b1_steps_not_frozen` from its
replayed `CircApp` objects to the BridgeInst `Alg` points.) -/
theorem steps_not_frozen_bridge :
    ¬ ∃ β : Alg → Nat, ∀ (O : Nat → Bool) (p : Alg),
      runCost O p = (β p, (evalC O (assign p.2) p.1).2.1) := by
  rintro ⟨β, hβ⟩
  have h1 := congrArg Prod.fst
    (hβ (fun _ => false) (branchCirc, 0))
  have h2 := congrArg Prod.fst
    (hβ (fun _ => true) (branchCirc, 0))
  simp only [runCost] at h1 h2
  rw [branchCirc_empty] at h1
  rw [branchCirc_true_oracle] at h2
  change (3 : Nat) = β (branchCirc, 0) at h1
  change (7 : Nat) = β (branchCirc, 0) at h2
  omega

/-! ## 2. B0 Nat coding: encode/decode with `decode ∘ encode = id`

Tag/payload tree code over `Nat.pair`. Tags: 0 constF, 1 constT,
2 input, 3 oracleLeaf, 4 notC, 5 andC, 6 orC, 7 oracleOf, 8 iteC
(payload `pair (encode a) (pair (encode b) (encode cond))`).
`decodeAux` recurses on fuel; every subcode is `<` the parent code
(the outer tag is `≥ 1`, and `Nat.add_le_pair` / `Nat.left_le_pair` /
`Nat.right_le_pair` bound components), so fuel `encode c + 1`
suffices. -/

def encode : Circ → Nat
  | .constF => Nat.pair 0 0
  | .constT => Nat.pair 1 0
  | .input i => Nat.pair 2 i
  | .oracleLeaf k => Nat.pair 3 k
  | .notC c => Nat.pair 4 (encode c)
  | .andC a b => Nat.pair 5 (Nat.pair (encode a) (encode b))
  | .orC a b => Nat.pair 6 (Nat.pair (encode a) (encode b))
  | .oracleOf c => Nat.pair 7 (encode c)
  | .iteC cond a b =>
    Nat.pair 8 (Nat.pair (encode a) (Nat.pair (encode b) (encode cond)))

def decodeAux : Nat → Nat → Circ
  | 0, _ => .constF
  | fuel + 1, n =>
    match n.unpair.1 with
    | 0 => .constF
    | 1 => .constT
    | 2 => .input n.unpair.2
    | 3 => .oracleLeaf n.unpair.2
    | 4 => .notC (decodeAux fuel n.unpair.2)
    | 5 => .andC (decodeAux fuel n.unpair.2.unpair.1)
        (decodeAux fuel n.unpair.2.unpair.2)
    | 6 => .orC (decodeAux fuel n.unpair.2.unpair.1)
        (decodeAux fuel n.unpair.2.unpair.2)
    | 7 => .oracleOf (decodeAux fuel n.unpair.2)
    | 8 => .iteC (decodeAux fuel n.unpair.2.unpair.2.unpair.2)
        (decodeAux fuel n.unpair.2.unpair.1)
        (decodeAux fuel n.unpair.2.unpair.2.unpair.1)
    | _ => .constF

/-- Full decoder: fuel `n + 1` at code `n`. -/
def decode (n : Nat) : Circ := decodeAux (n + 1) n

theorem decodeAux_encode : ∀ (fuel : Nat) (c : Circ),
    encode c < fuel → decodeAux fuel (encode c) = c := by
  intro fuel
  induction fuel with
  | zero => intro c hc; omega
  | succ fuel ih =>
    intro c hc
    have htag : ∀ t p : Nat, 1 ≤ t → p < Nat.pair t p := by
      intro t p ht
      have h := Nat.add_le_pair t p
      omega
    cases c with
    | constF =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | constT =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | input i =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | oracleLeaf k =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | notC c =>
      have hc' : Nat.pair 4 (encode c) < fuel + 1 := hc
      have h1 := htag 4 (encode c) (by norm_num)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih c (by omega)]
    | andC a b =>
      have hc' : Nat.pair 5 (Nat.pair (encode a) (encode b)) < fuel + 1 := hc
      have hparent := htag 5 (Nat.pair (encode a) (encode b)) (by norm_num)
      have h2a := Nat.left_le_pair (encode a) (encode b)
      have h2b := Nat.right_le_pair (encode a) (encode b)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih a (by omega), ih b (by omega)]
    | orC a b =>
      have hc' : Nat.pair 6 (Nat.pair (encode a) (encode b)) < fuel + 1 := hc
      have hparent := htag 6 (Nat.pair (encode a) (encode b)) (by norm_num)
      have h2a := Nat.left_le_pair (encode a) (encode b)
      have h2b := Nat.right_le_pair (encode a) (encode b)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih a (by omega), ih b (by omega)]
    | oracleOf c =>
      have hc' : Nat.pair 7 (encode c) < fuel + 1 := hc
      have h1 := htag 7 (encode c) (by norm_num)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih c (by omega)]
    | iteC cond a b =>
      have hc' : Nat.pair 8
          (Nat.pair (encode a) (Nat.pair (encode b) (encode cond)))
          < fuel + 1 := hc
      have hparent := htag 8
        (Nat.pair (encode a) (Nat.pair (encode b) (encode cond)))
        (by norm_num)
      have h2a := Nat.left_le_pair (encode a)
        (Nat.pair (encode b) (encode cond))
      have hinner := Nat.right_le_pair (encode a)
        (Nat.pair (encode b) (encode cond))
      have hb2 := Nat.left_le_pair (encode b) (encode cond)
      have hbc := Nat.right_le_pair (encode b) (encode cond)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih cond (by omega), ih a (by omega), ih b (by omega)]

/-- B0 coding retraction (kernel): `decode ∘ encode = id` on `Circ`. -/
theorem decode_encode (c : Circ) : decode (encode c) = c :=
  decodeAux_encode (encode c + 1) c (Nat.lt_succ_self _)

/-- Corollary: `encode` is injective (left inverse `decode`). -/
theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

/-! ## 3. Numeric interpreter `evalNum` and correctness vs `evalC`

`evalNum acode ocode c` is the packed triple
`Nat.pair value (Nat.pair queries steps)` where bits are read off the
Nat codes by `bitOf a i = (a / 2^i) % 2`. `iteC` selection is by
arithmetic (`cv * xv + (1 - cv) * yv`), which agrees with the lazy
`evalC` branch on `cv ∈ {0, 1}`; the primrec proof in section 4 uses
the same arithmetic form. -/

def bitOf (a i : Nat) : Nat := (a / 2 ^ i) % 2

theorem bitOf_eq (a i : Nat) :
    bitOf a i = (if Nat.testBit a i then 1 else 0) := by
  have h := Nat.mod_lt (a / 2 ^ i) (show 0 < 2 by norm_num)
  unfold bitOf
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem bitOf_le_one (a i : Nat) : bitOf a i ≤ 1 := by
  unfold bitOf
  have h := Nat.mod_lt (a / 2 ^ i) (show 0 < 2 by norm_num)
  omega

def evalNum (acode ocode : Nat) : Circ → Nat
  | .constF => Nat.pair 0 (Nat.pair 0 1)
  | .constT => Nat.pair 1 (Nat.pair 0 1)
  | .input i => Nat.pair (bitOf acode i) (Nat.pair 0 1)
  | .oracleLeaf k => Nat.pair (bitOf ocode k) (Nat.pair 1 1)
  | .notC c =>
    Nat.pair (1 - (evalNum acode ocode c).unpair.1)
      (Nat.pair (evalNum acode ocode c).unpair.2.unpair.1
        ((evalNum acode ocode c).unpair.2.unpair.2 + 1))
  | .andC x y =>
    Nat.pair ((evalNum acode ocode x).unpair.1
        * (evalNum acode ocode y).unpair.1)
      (Nat.pair ((evalNum acode ocode x).unpair.2.unpair.1
          + (evalNum acode ocode y).unpair.2.unpair.1)
        ((evalNum acode ocode x).unpair.2.unpair.2
          + (evalNum acode ocode y).unpair.2.unpair.2 + 1))
  | .orC x y =>
    Nat.pair ((evalNum acode ocode x).unpair.1
        + (evalNum acode ocode y).unpair.1
        - (evalNum acode ocode x).unpair.1
          * (evalNum acode ocode y).unpair.1)
      (Nat.pair ((evalNum acode ocode x).unpair.2.unpair.1
          + (evalNum acode ocode y).unpair.2.unpair.1)
        ((evalNum acode ocode x).unpair.2.unpair.2
          + (evalNum acode ocode y).unpair.2.unpair.2 + 1))
  | .oracleOf c =>
    Nat.pair (bitOf ocode (evalNum acode ocode c).unpair.1)
      (Nat.pair ((evalNum acode ocode c).unpair.2.unpair.1 + 1)
        ((evalNum acode ocode c).unpair.2.unpair.2 + 1))
  | .iteC cond x y =>
    Nat.pair ((evalNum acode ocode cond).unpair.1
        * (evalNum acode ocode x).unpair.1
        + (1 - (evalNum acode ocode cond).unpair.1)
          * (evalNum acode ocode y).unpair.1)
      (Nat.pair ((evalNum acode ocode cond).unpair.2.unpair.1
          + (evalNum acode ocode cond).unpair.1
            * (evalNum acode ocode x).unpair.2.unpair.1
          + (1 - (evalNum acode ocode cond).unpair.1)
            * (evalNum acode ocode y).unpair.2.unpair.1)
        ((evalNum acode ocode cond).unpair.2.unpair.2
          + (evalNum acode ocode cond).unpair.1
            * (evalNum acode ocode x).unpair.2.unpair.2
          + (1 - (evalNum acode ocode cond).unpair.1)
            * (evalNum acode ocode y).unpair.2.unpair.2 + 1))

theorem evalNum_val_le_one (acode ocode : Nat) :
    ∀ c : Circ, (evalNum acode ocode c).unpair.1 ≤ 1 := by
  intro c
  induction c with
  | constF => simp [evalNum]
  | constT => simp [evalNum]
  | input i => simp [evalNum, bitOf_le_one]
  | oracleLeaf k => simp [evalNum, bitOf_le_one]
  | notC c ih =>
    simp only [evalNum, Nat.unpair_pair]
    omega
  | andC x y ihx ihy =>
    simp only [evalNum, Nat.unpair_pair]
    rcases (by omega : (evalNum acode ocode x).unpair.1 = 0
      ∨ (evalNum acode ocode x).unpair.1 = 1) with hx | hx <;>
      rcases (by omega : (evalNum acode ocode y).unpair.1 = 0
        ∨ (evalNum acode ocode y).unpair.1 = 1) with hy | hy <;>
      simp [hx, hy]
  | orC x y ihx ihy =>
    simp only [evalNum, Nat.unpair_pair]
    rcases (by omega : (evalNum acode ocode x).unpair.1 = 0
      ∨ (evalNum acode ocode x).unpair.1 = 1) with hx | hx <;>
      rcases (by omega : (evalNum acode ocode y).unpair.1 = 0
        ∨ (evalNum acode ocode y).unpair.1 = 1) with hy | hy <;>
      simp [hx, hy]
  | oracleOf c ih =>
    simp only [evalNum, Nat.unpair_pair]
    exact bitOf_le_one _ _
  | iteC cond x y ihc ihx ihy =>
    simp only [evalNum, Nat.unpair_pair]
    rcases (by omega : (evalNum acode ocode cond).unpair.1 = 0
      ∨ (evalNum acode ocode cond).unpair.1 = 1) with hc | hc <;>
      simp [hc, ihx, ihy]

/-- `evalC` equation lemmas (the `let`s in the replayed definition
unfold definitionally; stated without `let` for rewriting). -/
theorem evalC_notC (O a : Nat → Bool) (c : Circ) :
    evalC O a (.notC c)
      = (!((evalC O a c).1), (evalC O a c).2.1, (evalC O a c).2.2 + 1) :=
  rfl

theorem evalC_andC (O a : Nat → Bool) (x y : Circ) :
    evalC O a (.andC x y)
      = ((evalC O a x).1 && (evalC O a y).1,
        (evalC O a x).2.1 + (evalC O a y).2.1,
        (evalC O a x).2.2 + (evalC O a y).2.2 + 1) :=
  rfl

theorem evalC_orC (O a : Nat → Bool) (x y : Circ) :
    evalC O a (.orC x y)
      = ((evalC O a x).1 || (evalC O a y).1,
        (evalC O a x).2.1 + (evalC O a y).2.1,
        (evalC O a x).2.2 + (evalC O a y).2.2 + 1) :=
  rfl

theorem evalC_oracleOf (O a : Nat → Bool) (c : Circ) :
    evalC O a (.oracleOf c)
      = (O (if (evalC O a c).1 then 1 else 0),
        (evalC O a c).2.1 + 1, (evalC O a c).2.2 + 1) :=
  rfl

theorem evalC_iteC (O a : Nat → Bool) (cond x y : Circ) :
    evalC O a (.iteC cond x y)
      = ((if (evalC O a cond).1 then evalC O a x else evalC O a y).1,
        (evalC O a cond).2.1
          + (if (evalC O a cond).1 then evalC O a x else evalC O a y).2.1,
        (evalC O a cond).2.2
          + (if (evalC O a cond).1 then evalC O a x else evalC O a y).2.2
          + 1) :=
  rfl

/-- `evalNum` correctness: the packed numeric triple at coded
assignment/oracle equals the packed `evalC` triple at
`assign acode` / `fun k => Nat.testBit ocode k`. -/
theorem evalNum_correct (acode ocode : Nat) :
    ∀ c : Circ,
      evalNum acode ocode c
        = Nat.pair
            (if (evalC (fun k => Nat.testBit ocode k) (assign acode) c).1
              then 1 else 0)
            (Nat.pair
              (evalC (fun k => Nat.testBit ocode k) (assign acode) c).2.1
              (evalC (fun k => Nat.testBit ocode k) (assign acode) c).2.2) := by
  intro c
  induction c with
  | constF => rfl
  | constT => rfl
  | input i =>
    show Nat.pair (bitOf acode i) (Nat.pair 0 1) = _
    rw [bitOf_eq]
    rfl
  | oracleLeaf k =>
    show Nat.pair (bitOf ocode k) (Nat.pair 1 1) = _
    rw [bitOf_eq]
    rfl
  | notC c ih =>
    simp only [evalNum, evalC_notC, ih, Nat.unpair_pair]
    by_cases h : (evalC (fun k => Nat.testBit ocode k) (assign acode) c).1
      <;> simp [h]
  | andC x y ihx ihy =>
    simp only [evalNum, evalC_andC, ihx, ihy, Nat.unpair_pair]
    by_cases hx : (evalC (fun k => Nat.testBit ocode k) (assign acode) x).1 <;>
      by_cases hy : (evalC (fun k => Nat.testBit ocode k) (assign acode) y).1 <;>
      simp [hx, hy]
  | orC x y ihx ihy =>
    simp only [evalNum, evalC_orC, ihx, ihy, Nat.unpair_pair]
    by_cases hx : (evalC (fun k => Nat.testBit ocode k) (assign acode) x).1 <;>
      by_cases hy : (evalC (fun k => Nat.testBit ocode k) (assign acode) y).1 <;>
      simp [hx, hy]
  | oracleOf c ih =>
    simp only [evalNum, evalC_oracleOf, ih, Nat.unpair_pair, bitOf_eq]
    by_cases h : (evalC (fun k => Nat.testBit ocode k) (assign acode) c).1
      <;> simp [h]
  | iteC cond x y ihc ihx ihy =>
    simp only [evalNum, evalC_iteC, ihc, ihx, ihy, Nat.unpair_pair]
    by_cases hc : (evalC (fun k => Nat.testBit ocode k) (assign acode) cond).1
      <;> simp [hc]

/-! ## 4. Primitive-recursive packed eval and `Nat.Partrec.Code`

`evalNumFun c n = evalNum n.unpair.1 n.unpair.2 c`: packed input
`n = Nat.pair assignmentCode oracleCode`. Primitive recursiveness
is by induction on `c` with Mathlib `Primrec` combinators; the
combiners are the arithmetic forms defining `evalNum`. -/

def evalNumFun (c : Circ) (n : Nat) : Nat :=
  evalNum n.unpair.1 n.unpair.2 c

theorem primrec_bitOf (i : Nat) :
    Primrec fun a : Nat => bitOf a i := by
  unfold bitOf
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const _)) (Primrec.const 2)

theorem primrec_unpack_fst :
    Primrec fun n : Nat => n.unpair.1 :=
  Primrec.fst.comp Primrec.unpair

theorem primrec_unpack_snd :
    Primrec fun n : Nat => n.unpair.2 :=
  Primrec.snd.comp Primrec.unpair

theorem primrec_val : Primrec fun r : Nat => r.unpair.1 :=
  primrec_unpack_fst

theorem primrec_q : Primrec fun r : Nat => r.unpair.2.unpair.1 :=
  primrec_unpack_fst.comp (Primrec.snd.comp Primrec.unpair)

theorem primrec_s : Primrec fun r : Nat => r.unpair.2.unpair.2 :=
  primrec_unpack_snd.comp (Primrec.snd.comp Primrec.unpair)

theorem primrec_evalNumFun : ∀ c : Circ, Primrec (evalNumFun c) := by
  intro c
  induction c with
  | constF =>
    exact (Primrec.const (Nat.pair 0 (Nat.pair 0 1))).of_eq (fun n => rfl)
  | constT =>
    exact (Primrec.const (Nat.pair 1 (Nat.pair 0 1))).of_eq (fun n => rfl)
  | input i =>
    refine (Primrec₂.natPair.comp
      ((primrec_bitOf i).comp primrec_unpack_fst)
      (Primrec.const (Nat.pair 0 1))).of_eq ?_
    intro n
    rfl
  | oracleLeaf k =>
    refine (Primrec₂.natPair.comp
      ((primrec_bitOf k).comp primrec_unpack_snd)
      (Primrec.const (Nat.pair 1 1))).of_eq ?_
    intro n
    rfl
  | notC c ih =>
    have hcomb : Primrec fun r : Nat =>
        Nat.pair (1 - r.unpair.1) (Nat.pair r.unpair.2.unpair.1
          (r.unpair.2.unpair.2 + 1)) :=
      Primrec₂.natPair.comp
        (Primrec.nat_sub.comp (Primrec.const 1) primrec_val)
        (Primrec₂.natPair.comp primrec_q
          (Primrec.succ.comp primrec_s))
    refine (hcomb.comp ih).of_eq ?_
    intro n
    rfl
  | andC x y ihx ihy =>
    have hvx : Primrec fun p : Nat × Nat => p.1.unpair.1 :=
      primrec_val.comp Primrec.fst
    have hvy : Primrec fun p : Nat × Nat => p.2.unpair.1 :=
      primrec_val.comp Primrec.snd
    have hqx : Primrec fun p : Nat × Nat => p.1.unpair.2.unpair.1 :=
      primrec_q.comp Primrec.fst
    have hqy : Primrec fun p : Nat × Nat => p.2.unpair.2.unpair.1 :=
      primrec_q.comp Primrec.snd
    have hsx : Primrec fun p : Nat × Nat => p.1.unpair.2.unpair.2 :=
      primrec_s.comp Primrec.fst
    have hsy : Primrec fun p : Nat × Nat => p.2.unpair.2.unpair.2 :=
      primrec_s.comp Primrec.snd
    have hcomb : Primrec fun p : Nat × Nat =>
        Nat.pair (p.1.unpair.1 * p.2.unpair.1)
          (Nat.pair (p.1.unpair.2.unpair.1 + p.2.unpair.2.unpair.1)
            (p.1.unpair.2.unpair.2 + p.2.unpair.2.unpair.2 + 1)) :=
      Primrec₂.natPair.comp
        (Primrec.nat_mul.comp hvx hvy)
        (Primrec₂.natPair.comp
          (Primrec.nat_add.comp hqx hqy)
          (Primrec.succ.comp (Primrec.nat_add.comp hsx hsy)))
    refine (hcomb.comp (ihx.pair ihy)).of_eq ?_
    intro n
    rfl
  | orC x y ihx ihy =>
    have hvx : Primrec fun p : Nat × Nat => p.1.unpair.1 :=
      primrec_val.comp Primrec.fst
    have hvy : Primrec fun p : Nat × Nat => p.2.unpair.1 :=
      primrec_val.comp Primrec.snd
    have hqx : Primrec fun p : Nat × Nat => p.1.unpair.2.unpair.1 :=
      primrec_q.comp Primrec.fst
    have hqy : Primrec fun p : Nat × Nat => p.2.unpair.2.unpair.1 :=
      primrec_q.comp Primrec.snd
    have hsx : Primrec fun p : Nat × Nat => p.1.unpair.2.unpair.2 :=
      primrec_s.comp Primrec.fst
    have hsy : Primrec fun p : Nat × Nat => p.2.unpair.2.unpair.2 :=
      primrec_s.comp Primrec.snd
    have hcomb : Primrec fun p : Nat × Nat =>
        Nat.pair (p.1.unpair.1 + p.2.unpair.1
            - p.1.unpair.1 * p.2.unpair.1)
          (Nat.pair (p.1.unpair.2.unpair.1 + p.2.unpair.2.unpair.1)
            (p.1.unpair.2.unpair.2 + p.2.unpair.2.unpair.2 + 1)) :=
      Primrec₂.natPair.comp
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp hvx hvy)
          (Primrec.nat_mul.comp hvx hvy))
        (Primrec₂.natPair.comp
          (Primrec.nat_add.comp hqx hqy)
          (Primrec.succ.comp (Primrec.nat_add.comp hsx hsy)))
    refine (hcomb.comp (ihx.pair ihy)).of_eq ?_
    intro n
    rfl
  | oracleOf c ih =>
    -- Combiner uses `(v + 1)` in place of `2^v`; they agree on the
    -- range `v ≤ 1` of subcircuit values (`evalNum_val_le_one`), used
    -- in the `of_eq` step below. Avoids a general `2^v` primrec proof.
    have hval : Primrec fun p : Nat × Nat =>
        (p.2 / (p.1.unpair.1 + 1)) % 2 :=
      Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.snd
          (Primrec.succ.comp (primrec_val.comp Primrec.fst)))
        (Primrec.const 2)
    have hcomb : Primrec fun p : Nat × Nat =>
        Nat.pair ((p.2 / (p.1.unpair.1 + 1)) % 2)
          (Nat.pair (p.1.unpair.2.unpair.1 + 1)
            (p.1.unpair.2.unpair.2 + 1)) :=
      Primrec₂.natPair.comp hval
        (Primrec₂.natPair.comp
          (Primrec.succ.comp (primrec_q.comp Primrec.fst))
          (Primrec.succ.comp (primrec_s.comp Primrec.fst)))
    refine (hcomb.comp (ih.pair primrec_unpack_snd)).of_eq ?_
    intro n
    have hv : (evalNumFun c n).unpair.1 ≤ 1 :=
      evalNum_val_le_one n.unpair.1 n.unpair.2 c
    have hv01 : (evalNumFun c n).unpair.1 = 0
        ∨ (evalNumFun c n).unpair.1 = 1 := by omega
    rcases hv01 with hv' | hv' <;>
      (simp only [evalNumFun] at hv' <;>
        simp [evalNumFun, evalNum, bitOf, hv'])
  | iteC cond x y ihc ihx ihy =>
    have hcv : Primrec fun p : Nat × (Nat × Nat) => p.1.unpair.1 :=
      primrec_val.comp Primrec.fst
    have hvx : Primrec fun p : Nat × (Nat × Nat) => p.2.1.unpair.1 :=
      primrec_val.comp (Primrec.fst.comp Primrec.snd)
    have hvy : Primrec fun p : Nat × (Nat × Nat) => p.2.2.unpair.1 :=
      primrec_val.comp (Primrec.snd.comp Primrec.snd)
    have hcq : Primrec fun p : Nat × (Nat × Nat) =>
        p.1.unpair.2.unpair.1 :=
      primrec_q.comp Primrec.fst
    have hqx : Primrec fun p : Nat × (Nat × Nat) =>
        p.2.1.unpair.2.unpair.1 :=
      primrec_q.comp (Primrec.fst.comp Primrec.snd)
    have hqy : Primrec fun p : Nat × (Nat × Nat) =>
        p.2.2.unpair.2.unpair.1 :=
      primrec_q.comp (Primrec.snd.comp Primrec.snd)
    have hcs : Primrec fun p : Nat × (Nat × Nat) =>
        p.1.unpair.2.unpair.2 :=
      primrec_s.comp Primrec.fst
    have hsx : Primrec fun p : Nat × (Nat × Nat) =>
        p.2.1.unpair.2.unpair.2 :=
      primrec_s.comp (Primrec.fst.comp Primrec.snd)
    have hsy : Primrec fun p : Nat × (Nat × Nat) =>
        p.2.2.unpair.2.unpair.2 :=
      primrec_s.comp (Primrec.snd.comp Primrec.snd)
    have hcomb : Primrec fun p : Nat × (Nat × Nat) =>
        Nat.pair (p.1.unpair.1 * p.2.1.unpair.1
            + (1 - p.1.unpair.1) * p.2.2.unpair.1)
          (Nat.pair (p.1.unpair.2.unpair.1
              + p.1.unpair.1 * p.2.1.unpair.2.unpair.1
              + (1 - p.1.unpair.1) * p.2.2.unpair.2.unpair.1)
            (p.1.unpair.2.unpair.2
              + p.1.unpair.1 * p.2.1.unpair.2.unpair.2
              + (1 - p.1.unpair.1) * p.2.2.unpair.2.unpair.2 + 1)) :=
      Primrec₂.natPair.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp hcv hvx)
          (Primrec.nat_mul.comp
            (Primrec.nat_sub.comp (Primrec.const 1) hcv) hvy))
        (Primrec₂.natPair.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp hcq
              (Primrec.nat_mul.comp hcv hqx))
            (Primrec.nat_mul.comp
              (Primrec.nat_sub.comp (Primrec.const 1) hcv) hqy))
          (Primrec.succ.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp hcs
                (Primrec.nat_mul.comp hcv hsx))
              (Primrec.nat_mul.comp
                (Primrec.nat_sub.comp (Primrec.const 1) hcv) hsy))))
    refine (hcomb.comp (ihc.pair (ihx.pair ihy))).of_eq ?_
    intro n
    rfl

/-- B0 computability: for every circuit, a `Nat.Partrec.Code`
computing the packed `evalNum` triple from packed
`(assignment code, oracle code)`. Output is shifted by `+1` (the
`Nat.Partrec.of_primrec` / `ℕ` primcodable encode convention:
`code.eval n = some (evalNumFun c n + 1)`); the shift is uniform
and recorded here, not hidden. -/
theorem exists_evalCode (c : Circ) :
    ∃ code : Nat.Partrec.Code,
      ∀ n, code.eval n = Part.some (evalNumFun c n + 1) := by
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp
    (Nat.Partrec.of_primrec (primrec_evalNumFun c))
  exact ⟨code, fun n => congrFun hcode n⟩

/-- The code at `Nat.pair acode ocode` computes `evalNum acode ocode c`. -/
theorem exists_evalCode_apply (c : Circ) :
    ∃ code : Nat.Partrec.Code, ∀ acode ocode,
      code.eval (Nat.pair acode ocode)
        = Part.some (evalNum acode ocode c + 1) := by
  obtain ⟨code, hcode⟩ := exists_evalCode c
  refine ⟨code, fun acode ocode => ?_⟩
  rw [hcode, evalNumFun, Nat.unpair_pair]

/-- TM2 grounding of the packed eval (SlotIIAtom §28 pattern): the
code's TM2 compilation halts carrying `[evalNum acode ocode c + 1]`
(the uniform `+1` output shift of `exists_evalCode`) whenever
evaluated; here unconditionally, since the code is total on this
input. -/
theorem evalCode_tm2 (c : Circ) (acode ocode : Nat) :
    ∃ (code : Nat.Partrec.Code)
      (tc : Turing.ToPartrec.Code),
      code.eval (Nat.pair acode ocode)
        = Part.some (evalNum acode ocode c + 1)
      ∧ StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init tc [Nat.pair acode ocode])
        = Turing.PartrecToTM2.halt <$> Part.some [evalNum acode ocode c + 1] := by
  obtain ⟨code, hcode⟩ := exists_evalCode_apply c
  obtain ⟨tc, htc⟩ := tm2_execute_translateCodeExt code (Nat.pair acode ocode)
  refine ⟨code, tc, hcode acode ocode, ?_⟩
  rw [hcode acode ocode] at htc
  exact htc

/-! ## 5. B1 grounding: embed query count, oracle-free discharge, oracle gap

`embed_snd_eq_zero` is the query-count companion of SlotIIAtom's
`embed_evalnQ_fst_eq_evaln` (same case pattern, attribution): a
query-free embedded code makes 0 oracle queries on success. -/

theorem embed_snd_eq_zero :
    ∀ (k : Nat) (c : Nat.Partrec.Code) (n : Nat) (O : Nat → Bool)
      (y q : Nat),
      OEvalnQ O k (OCode.embed c) n = some (y, q) → q = 0 := by
  intro k
  induction k with
  | zero =>
    intro c n O y q h
    simp [OEvalnQ] at h
  | succ k ihk =>
    intro c
    induction c with
    | zero =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | succ =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | left =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | right =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | pair cf cg ihf ihg =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) n with
        | none => simp [OEvalnQ, OCode.embed, hg, hcf] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          cases hcg : OEvalnQ O (k + 1) (OCode.embed cg) n with
          | none => simp [OEvalnQ, OCode.embed, hg, hcf, hcg] at h
          | some p2 =>
            obtain ⟨w, qw⟩ := p2
            have hqx := ihf n O x qx hcf
            have hqw := ihg n O w qw hcg
            simp [OEvalnQ, OCode.embed, hg, hcf, hcg] at h
            omega
    | comp cf cg ihf ihg =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        cases hcg : OEvalnQ O (k + 1) (OCode.embed cg) n with
        | none => simp [OEvalnQ, OCode.embed, hg, hcg] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) x with
          | none => simp [OEvalnQ, OCode.embed, hg, hcg, hcf] at h
          | some p2 =>
            obtain ⟨w, qw⟩ := p2
            have hqx := ihg n O x qx hcg
            have hqw := ihf x O w qw hcf
            simp [OEvalnQ, OCode.embed, hg, hcg, hcf] at h
            omega
    | prec cf cg ihf ihg =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.embed, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind] at h
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) a with
        | none =>
          cases m with
          | zero => simp [hcf] at h
          | succ y' => simp [hcf] at h
        | some p =>
          obtain ⟨base, qb⟩ := p
          have hqb := ihf a O base qb hcf
          cases m with
          | zero => simp [hcf] at h; omega
          | succ y' =>
            cases hprec : OEvalnQ O k (OCode.embed (.prec cf cg)) (Nat.pair a y') with
            | none =>
              have hprec' : OEvalnQ O k ((OCode.embed cf).prec (OCode.embed cg))
                  (Nat.pair a y') = none := hprec
              simp [hcf, hprec'] at h
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have hqi := ihk (.prec cf cg) (Nat.pair a y') O i qi hprec
              have hprec' : OEvalnQ O k ((OCode.embed cf).prec (OCode.embed cg))
                  (Nat.pair a y') = some (i, qi) := hprec
              cases hcg : OEvalnQ O (k + 1) (OCode.embed cg)
                  (Nat.pair a (Nat.pair y' i)) with
              | none => simp [hcf, hprec', hcg] at h
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have hqz := ihg (Nat.pair a (Nat.pair y' i)) O z qz hcg
                simp [hcf, hprec', hcg] at h
                omega
    | rfind' cf ihf =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.embed, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind] at h
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) (Nat.pair a m) with
        | none => simp [hcf] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          have hqx := ihf (Nat.pair a m) O x qx hcf
          cases x with
          | zero => simp [hcf] at h; omega
          | succ x' =>
            cases hrec : OEvalnQ O k (OCode.embed (.rfind' cf)) (Nat.pair a (m + 1)) with
            | none =>
              have hrec' : OEvalnQ O k ((OCode.embed cf).rfind')
                  (Nat.pair a (m + 1)) = none := hrec
              simp [hcf, hrec'] at h
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have hqr := ihk (.rfind' cf) (Nat.pair a (m + 1)) O res qr hrec
              have hrec' : OEvalnQ O k ((OCode.embed cf).rfind')
                  (Nat.pair a (m + 1)) = some (res, qr) := hrec
              simp [hcf, hrec'] at h
              omega

/-- Query-free embedded codes have `tmCost = (fuel, 0)` at every
fuel, oracle, and input (success: query count 0; failure: `(fuel, 0)`
by definition of `tmCost`). -/
theorem embed_tmCost (code : Nat.Partrec.Code) (F : Nat)
    (O : Nat → Bool) (x : Nat) :
    tmCost O F (OCode.embed code) x = (F, 0) := by
  unfold tmCost
  cases h : OEvalnQ O F (OCode.embed code) x with
  | none => rfl
  | some p =>
    obtain ⟨y, q⟩ := p
    have hq := embed_snd_eq_zero F code x O y q h
    simp [hq]

/-- Oracle-free fragment predicate (no `oracleLeaf`/`oracleOf`). -/
def oracleFree : Circ → Bool
  | .constF => true
  | .constT => true
  | .input _ => true
  | .oracleLeaf _ => false
  | .notC c => oracleFree c
  | .andC a b => oracleFree a && oracleFree b
  | .orC a b => oracleFree a && oracleFree b
  | .oracleOf _ => false
  | .iteC cond a b => oracleFree cond && oracleFree a && oracleFree b

theorem queries_eq_zero_of_oracleFree :
    ∀ (c : Circ), oracleFree c = true → ∀ (O a : Nat → Bool),
      (evalC O a c).2.1 = 0 := by
  intro c
  induction c with
  | constF => intro _ O a; rfl
  | constT => intro _ O a; rfl
  | input i => intro _ O a; rfl
  | oracleLeaf k => intro h; simp [oracleFree] at h
  | notC c ih =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    simp [evalC, ih h O a]
  | andC x y ihx ihy =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    simp [evalC, ihx h.1 O a, ihy h.2 O a]
  | orC x y ihx ihy =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    simp [evalC, ihx h.1 O a, ihy h.2 O a]
  | oracleOf c => intro h; simp [oracleFree] at h
  | iteC cond x y ihc ihx ihy =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    have hc := ihc h.1.1 O a
    have hx := ihx h.1.2 O a
    have hy := ihy h.2 O a
    simp only [evalC]
    cases hcond : (evalC O a cond).1 <;> simp [hc, hx, hy]

/-- B1 tmCost form DISCHARGED for the oracle-free fragment: there is
a code (the section 4 `Nat.Partrec.Code` for `c`, embedded) such that
for every index oracle `O`, every tmCost oracle `O'`, and every
input `x`, `oracleCostBridge O (c, acode)` equals
`tmCost O' (bridgeBeta (c, acode)) (embed code) x`. Both sides are
`(bridgeBeta (c, acode), 0)`: the left by oracle-freeness (queries
0), the right by `embed_tmCost`. -/
theorem b1_oracleFree_discharged {c : Circ} (hc : oracleFree c = true)
    (acode : Nat) :
    ∃ code : Nat.Partrec.Code, ∀ (O O' : Nat → Bool) (x : Nat),
      oracleCostBridge O (c, acode)
        = tmCost O' (bridgeBeta (c, acode)) (OCode.embed code) x := by
  obtain ⟨code, _⟩ := exists_evalCode_apply c
  refine ⟨code, fun O O' x => ?_⟩
  unfold oracleCostBridge
  rw [queries_eq_zero_of_oracleFree c hc O (assign acode),
    embed_tmCost code (bridgeBeta (c, acode)) O' x]

/-- B1 tmCost form for the section 4/5 (query-free embed) coding
route at the oracle fragment: concrete mismatch. `branchCirc` at
the always-true oracle costs `(3, 6)`, while every query-free
embedded code has `tmCost` second component `0` at fuel 3. Hence no
embedded code discharges `oracleCostBridge` at `branchCirc` under
the always-true oracle. (Not an impossibility for arbitrary
query-counting OCode codings.) -/
theorem b1_oracle_fragment_gap :
    ∀ (code : Nat.Partrec.Code) (O' : Nat → Bool) (x : Nat),
      tmCost O' (bridgeBeta (branchCirc, 0)) (OCode.embed code) x
        ≠ oracleCostBridge (fun _ => true) (branchCirc, 0) := by
  intro code O' x h
  rw [embed_tmCost code (bridgeBeta (branchCirc, 0)) O' x,
    branchCirc_beta] at h
  have hcost : oracleCostBridge (fun _ => true) (branchCirc, 0) = (3, 6) := by
    unfold oracleCostBridge
    rw [branchCirc_beta, branchCirc_true_oracle]
  rw [hcost] at h
  exact absurd h (by decide)

/-! ## 6. STOC 2026 conditional-external skeleton (no proof claim)

CONDITIONAL-EXTERNAL named fields in the `WilliamsSourceNotes`
pattern. The arithmetic Props below are placeholder SHADOWS chosen
here (not the external statements): `THR∘THR`, `SYM∘THR`, `E^NP`,
and `CAPP` are NOT defined in this file.

External statements as supplied and to be verified against the
primary text in the loop record (not quoted from the prompt in this
file): Chen-Tal-Wang, "Superquadratic Lower Bounds for Depth-2
Linear Threshold Circuits" (STOC 2026), Theorem 1.1 shape:
some `f ∈ E^NP` has no `n^{2.5−ε}`-size `THR∘THR` circuits (same
for `SYM∘THR`); Theorem 1.2 shape: a `CAPP` algorithm in time
`O(2^{n−n^{O(ε)}})`.

Shadow conventions (ours, recorded so a receiving room does not
inherit them silently): `CappTimeShape t` says `t n · 2^{nthRoot e n}
≤ 2^n` for some `e ≥ 2` (a `2^{n − n^{1/e}}`-scale shadow, avoiding
real exponents). `SuperquadSizeShape s` says `n^4 · n ≤ (s n)^2` for
all `n` (the square of the `n^{2.5}` shadow). The `E^NP` caveat of
Theorem 1.1 is carried only as a named field `inENP` over the size
function shadow; it asserts no actual class membership. -/

/-- Shadow of the CAPP time bound `O(2^{n − n^{O(ε)}})` (ours). -/
def CappTimeShape (t : Nat → Nat) : Prop :=
  ∃ e : Nat, 2 ≤ e ∧ ∀ n, t n * 2 ^ (Nat.nthRoot e n) ≤ 2 ^ n

/-- Shadow of the `n^{2.5}` size bound, squared (ours). -/
def SuperquadSizeShape (s : Nat → Nat) : Prop :=
  ∀ n, n ^ 4 * n ≤ (s n) ^ 2

/-- CONDITIONAL-EXTERNAL hypothesis field: STOC 2026 Theorem 1.2
shape (CAPP algorithm existence). Named, not inhabited, not proved
here. `inENP`-style class content is not part of this field. -/
structure Stoc2026Thm12Hyp where
  capp : ∃ t : Nat → Nat, CappTimeShape t

/-- CONDITIONAL-EXTERNAL hypothesis field: STOC 2026 Theorem 1.1
shape. The `E^NP` caveat is a named Prop field over the shadow size
function only; `THR∘THR`/`SYM∘THR` are not defined here, and no
actual lower bound is asserted. -/
structure Stoc2026Thm11Hyp (inENP : (Nat → Nat) → Prop) where
  thm11 : ∃ s : Nat → Nat, inENP s ∧ SuperquadSizeShape s

/-- Conditional derivation from the named Thm 1.2 field only. -/
theorem stoc_thm12_conditional (H : Stoc2026Thm12Hyp) :
    ∃ t : Nat → Nat, CappTimeShape t :=
  H.capp

/-- Conditional derivation from the named Thm 1.1 field only. -/
theorem stoc_thm11_conditional {inENP : (Nat → Nat) → Prop}
    (H : Stoc2026Thm11Hyp inENP) :
    ∃ s : Nat → Nat, inENP s ∧ SuperquadSizeShape s :=
  H.thm11

/-! ## Axiom audit -/

#print axioms decode_encode
#print axioms encode_injective
#print axioms evalNum_correct
#print axioms evalNum_val_le_one
#print axioms primrec_evalNumFun
#print axioms exists_evalCode
#print axioms exists_evalCode_apply
#print axioms evalCode_tm2
#print axioms embed_snd_eq_zero
#print axioms embed_tmCost
#print axioms queries_eq_zero_of_oracleFree
#print axioms b1_oracleFree_discharged
#print axioms b1_oracle_fragment_gap
#print axioms steps_not_frozen_bridge
#print axioms oracleCostBridge_frozen
#print axioms sizeCost_frozen
#print axioms stoc_thm11_conditional
#print axioms stoc_thm12_conditional

end BridgeCodingShadow
