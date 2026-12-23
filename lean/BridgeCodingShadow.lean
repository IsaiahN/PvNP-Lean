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
  fragment list above. Loop_bridgecoding_02 addendum (sections 7-8):
  the oracle fragment is grounded at SUFFICIENT fuel on the
  ite-free fragment by query-node OCode programs (`prog_correct_iteFree`),
  and at frozen `bridgeBeta` fuel no coding whatsoever preserves
  evaluation on `oracleLeaf` gates (`no_evalPreserving_at_betaCons`,
  fuel-1 obstruction); the tmCost-at-beta form therefore remains
  GAP for oracle circuits, while the sufficient-fuel form is
  discharged ite-free.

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

Theorem statements (Chen-Tal-Wang, "Superquadratic Lower Bounds
for Depth-2 Linear Threshold Circuits", STOC 2026, DOI
10.1145/3798129.3800802, pp. 874-885) are USER-SUPPLIED-VERBATIM
(loop_bridgecoding_02 dispatch): Theorem 1.1 shape: some `f ∈ E^NP`
has no `n^{2.5−ε}`-size `THR∘THR` circuits (same for `SYM∘THR`);
Theorem 1.2 shape: a `CAPP` algorithm in time `O(2^{n−n^{O(ε)}})`.
Provenance is NOT upgraded: in-room fetch of the ACM PDF and the
ECCC TR26-039 page failed again at loop_bridgecoding_02 and at
loop_bridgecoding_06 (ACM fetch error; ECCC maintenance page; author
slides fetch failed). At loop_bridgecoding_06 the Semantic Scholar
API record was opened: its abstract corroborates the Theorem 1.1
shape (f in E^NP requiring n^{2.5-eps}-size THR-o-THR circuits) and
a 2^{n-n^{Omega(eps)}}-time algorithm (for XOR acceptance
estimation), at abstract level only. The verbatim theorem text
remains unverified in-room and the fields below stay
CONDITIONAL-EXTERNAL on the user-supplied shapes. See
papers/loop_bridgecoding_02.md and loop_bridgecoding_06.md.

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

/-! ## 7. (loop_bridgecoding_02, Part A route (a)) OCode programs for the oracle fragment

Route (a) attempt for the B1 oracle fragment, complementing section 5.
The (3,6) vs (3,0) mismatch of loop_bridgecoding_01 blocks exactly
one coding route: the query-free embed route of section 4, where
`exists_evalCode` computes the packed triple with the oracle as a
packed INPUT (`bitOf ocode k` at `oracleLeaf k`) and
`OCode.embed` executes zero `.query` nodes, so its `tmCost` second
component is always 0. The OCode-route programs here avoid that
specific block: `oracleLeaf k` compiles to `.comp .query
(constNat k)` and `oracleOf c` to `.comp .query (prog c)`, so oracle
queries are spent by `.query` nodes and counted by `OEvalnQ`.

`prog acode c` is an `OCode` on input `0` (assignment code baked in
by `constNat (bitOf acode i)` at `input i` leaves), returning only
the value (0/1); the query count is read off `OEvalnQ`'s second
component. Boolean combiners are `prec`-based one-bit programs
(`notProg`, `andProg`, `orProg`), query-free. The `iteC` arm is
EAGER by construction (both branch programs are evaluated by the
pairing code before `iteProg` selects), so query-exactness is
proved only for the ite-free fragment (`iteFree`: no `iteC` node);
lazy `iteC` query counting has no exact OCode analogue among these
combinators (`prec` evaluates its base code in both arms). At
sufficient fuel (existential `F`, via `OEvalnQ_mono` from concrete
base-fuel evaluations), `prog_correct_iteFree` proves value and
query preservation vs `evalC` under the index oracle `O`, i.e. under
the BridgeInst Alg-oracle transported as
`fun n => OAlg (p.1, Nat.pair p.2 n)` (costOAlg grade). At the
frozen consumed fuel `bridgeBeta` the same programs already fail
concretely (`prog_oracleLeaf2_beta_gap`), and section 8 proves no
coding at all can preserve evaluation at that fuel. -/

/-- Constant-`k` OCode (succ chain after zero). -/
def constNat : Nat → OCode
  | 0 => .zero
  | k + 1 => .comp .succ (constNat k)

theorem constNat_eval : ∀ (k F : Nat) (O : Nat → Bool), k < F →
    OEvalnQ O F (constNat k) 0 = some (k, 0) := by
  intro k
  induction k with
  | zero =>
    intro F O hF
    cases F with
    | zero => omega
    | succ F' => simp [constNat, OEvalnQ]
  | succ k ih =>
    intro F O hF
    cases F with
    | zero => omega
    | succ F' =>
      have hk : k < F' + 1 := by omega
      have hg : k ≤ F' := by omega
      simp [constNat, OEvalnQ, ih (F' + 1) O hk, hg]

/-- Fuel monotonicity of `OEvalnQ` (success transfers upward). -/
theorem OEvalnQ_mono : ∀ (F₁ F₂ : Nat), F₁ ≤ F₂ →
    ∀ (code : OCode) (x : Nat) (O : Nat → Bool) (r : Nat × Nat),
      OEvalnQ O F₁ code x = some r → OEvalnQ O F₂ code x = some r := by
  intro F₁
  induction F₁ with
  | zero =>
    intro F₂ _ code x O r h
    simp [OEvalnQ] at h
  | succ F₁ ihk =>
    intro F₂ hF code
    cases F₂ with
    | zero => omega
    | succ F₂ =>
      have hF' : F₁ ≤ F₂ := by omega
      induction code with
      | zero =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | succ =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | left =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | right =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | query =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | pair cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · cases hcf : OEvalnQ O (F₁ + 1) cf x with
          | none => simp [OEvalnQ, hx, hcf] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            cases hcg : OEvalnQ O (F₁ + 1) cg x with
            | none => simp [OEvalnQ, hx, hcf, hcg] at h
            | some p2 =>
              obtain ⟨v, qv⟩ := p2
              simp [OEvalnQ, hx, hcf, hcg,
                ihf x O (u, qu) hcf, ihg x O (v, qv) hcg,
                show x ≤ F₂ by omega] at h ⊢
              exact h
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · cases hcg : OEvalnQ O (F₁ + 1) cg x with
          | none => simp [OEvalnQ, hx, hcg] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            cases hcf : OEvalnQ O (F₁ + 1) cf u with
            | none => simp [OEvalnQ, hx, hcg, hcf] at h
            | some p2 =>
              obtain ⟨v, qv⟩ := p2
              have hcg' := ihg x O (u, qu) hcg
              have hcf' := ihf u O (v, qv) hcf
              simp [OEvalnQ, hx, hcg, hcf] at h
              simp [OEvalnQ, show x ≤ F₂ by omega, hcg', hcf']
              exact h
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          simp only [OEvalnQ, hx, show Nat.pair a m ≤ F₂ by omega,
            Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind]
          cases hcf : OEvalnQ O (F₁ + 1) cf a with
          | none =>
            cases m with
            | zero => simp [hcf] at h
            | succ y => dsimp only at h; simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            have hcf' := ihf a O (base, qb) hcf
            cases m with
            | zero => simp [hcf, hcf'] at h ⊢; exact h
            | succ y =>
              cases hprec : OEvalnQ O F₁ (.prec cf cg) (Nat.pair a y) with
              | none => simp [hcf, hprec] at h
              | some pp =>
                obtain ⟨i, qi⟩ := pp
                have hprec' := ihk (F₂) hF' (.prec cf cg) (Nat.pair a y) O (i, qi)
                  hprec
                cases hcg : OEvalnQ O (F₁ + 1) cg (Nat.pair a (Nat.pair y i)) with
                | none => simp [hcf, hprec, hcg] at h
                | some p3 =>
                  obtain ⟨z, qz⟩ := p3
                  have hcg' := ihg (Nat.pair a (Nat.pair y i)) O (z, qz) hcg
                  simp [hcf, hprec, hcg] at h
                  simp [hcf', hprec', hcg']
                  exact h
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          simp only [OEvalnQ, hx, show Nat.pair a m ≤ F₂ by omega,
            Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind]
          cases hcf : OEvalnQ O (F₁ + 1) cf (Nat.pair a m) with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            have hcf' := ihf (Nat.pair a m) O (u, qu) hcf
            cases u with
            | zero => simp [hcf, hcf'] at h ⊢; exact h
            | succ u' =>
              cases hrec : OEvalnQ O F₁ (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [hcf, hrec] at h
              | some p3 =>
                obtain ⟨res, qr⟩ := p3
                have hrec' := ihk (F₂) hF' (.rfind' cf) (Nat.pair a (m + 1)) O
                  (res, qr) hrec
                simp [hcf, hrec] at h
                simp [hcf', hrec']
                exact h
        · simp [OEvalnQ, hx] at h

/-- One-bit NOT combiner (prec-based, query-free). -/
def notProg : OCode :=
  .comp (.prec (.comp .succ .zero) .zero) (.pair .zero (.pair .left .right))

/-- One-bit AND combiner on packed `pair va vb` (prec-based). -/
def andProg : OCode :=
  .comp (.prec .zero (.comp .right .left)) (.pair (.pair .left .right) .left)

/-- One-bit OR combiner on packed `pair va vb` (prec-based). -/
def orProg : OCode :=
  .comp (.prec .right (.comp .succ .zero))
    (.pair (.pair .left .right) .left)

/-- Eager ITE selector on packed `pair (pair vx vy) cv` (prec-based;
both branch values are already computed by the pairing code). -/
def iteProg : OCode :=
  .comp (.prec (.comp .right .left) (.comp .left (.comp .left .left)))
    (.pair (.pair .left .right) .right)

theorem OEvalnQ_comp_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F)
    (cf cg : OCode) (x u v qu qv : Nat)
    (hx : x ≤ F - 1) (hu : u ≤ F - 1)
    (hcg : OEvalnQ O F cg x = some (u, qu))
    (hcf : OEvalnQ O F cf u = some (v, qv)) :
    OEvalnQ O F (.comp cf cg) x = some (v, qu + qv) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega, show u ≤ F' by omega, hcg, hcf]

theorem OEvalnQ_pair_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F)
    (cf cg : OCode) (x u v qu qv : Nat) (hx : x ≤ F - 1)
    (hcf : OEvalnQ O F cf x = some (u, qu))
    (hcg : OEvalnQ O F cg x = some (v, qv)) :
    OEvalnQ O F (.pair cf cg) x = some (Nat.pair u v, qu + qv) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega, hcf, hcg]

theorem OEvalnQ_query_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F)
    (u : Nat) (hu : u ≤ F - 1) :
    OEvalnQ O F .query u = some ((if O u then 1 else 0), 1) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show u ≤ F' by omega]

theorem notProg_eval (O : Nat → Bool) (F v : Nat) (hv : v ≤ 1) (hF : 3 ≤ F) :
    OEvalnQ O F notProg v = some (1 - v, 0) := by
  have hqf : notProg.queryFree = true := by decide
  have hbase : OEvalnQ (fun _ => false) 3 notProg v = some (1 - v, 0) := by
    have hp00 : Nat.pair 0 0 = 0 := rfl
    have hp01 : Nat.pair 0 1 = 1 := rfl
    have hu1 : Nat.unpair 1 = (0, 1) := by
      conv_lhs => rw [← hp01]
      exact Nat.unpair_pair 0 1
    interval_cases v <;> simp [notProg, OEvalnQ, hp00, hp01, hu1]
  exact OEvalnQ_mono 3 F hF notProg v O (1 - v, 0)
    ((queryFree_eval_independent 3 notProg hqf v O (fun _ => false)).trans
      hbase)

theorem OEvalnQ_zero_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .zero x = some (0, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_succ_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .succ x = some (x + 1, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_left_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .left x = some (x.unpair.1, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_right_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .right x = some (x.unpair.2, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_prec_zero_some (O : Nat → Bool) (F' : Nat) (cf cg : OCode)
    (a y q : Nat) (hg : Nat.pair a 0 ≤ F')
    (hcf : OEvalnQ O (F' + 1) cf a = some (y, q)) :
    OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a 0) = some (y, q) := by
  simp [OEvalnQ, hg, hcf]

theorem OEvalnQ_prec_one_some (O : Nat → Bool) (F' : Nat) (cf cg : OCode)
    (a base qb i qi z qz : Nat)
    (hg1 : Nat.pair a 1 ≤ F' + 1)
    (hcf : OEvalnQ O (F' + 2) cf a = some (base, qb))
    (hprec : OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a 0) = some (i, qi))
    (hcg : OEvalnQ O (F' + 2) cg (Nat.pair a (Nat.pair 0 i)) = some (z, qz)) :
    OEvalnQ O (F' + 2) (.prec cf cg) (Nat.pair a 1)
      = some (z, qb + qi + qz) := by
  unfold OEvalnQ
  simp [hg1, hcf, hprec, hcg, Nat.unpaired, Nat.unpair_pair]

theorem andProg_eval (O : Nat → Bool) (F va vb : Nat)
    (hva : va ≤ 1) (hvb : vb ≤ 1) (hF : 20 ≤ F) :
    OEvalnQ O F andProg (Nat.pair va vb) = some (va * vb, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 20 := ⟨F - 20, by omega⟩
  have pair_le_three : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → Nat.pair a b ≤ 3 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 1 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 4 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 2 by omega) 2
    omega
  have pair_le_fifteen : ∀ a b : Nat, a ≤ 3 → b ≤ 3 → Nat.pair a b ≤ 15 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 3 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 16 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 4 by omega) 2
    omega
  have hA : Nat.pair va vb ≤ 3 := pair_le_three va vb hva hvb
  have hpair : OEvalnQ O (F' + 20) (.pair (.pair .left .right) .left)
      (Nat.pair va vb) = some (Nat.pair (Nat.pair va vb) va, 0) := by
    have h1 := OEvalnQ_pair_some O (F' + 20) (by omega) (.pair .left .right)
      .left (Nat.pair va vb) _ _ _ _ (by omega)
      (OEvalnQ_pair_some O (F' + 20) (by omega) .left .right (Nat.pair va vb)
        _ _ _ _ (by omega)
        (OEvalnQ_left_some O _ (by omega) _ (by omega))
        (OEvalnQ_right_some O _ (by omega) _ (by omega)))
      (OEvalnQ_left_some O _ (by omega) _ (by omega))
    simpa [Nat.unpair_pair] using h1
  show OEvalnQ O (F' + 20) (.comp (.prec .zero (.comp .right .left))
    (.pair (.pair .left .right) .left)) (Nat.pair va vb) = _
  rcases (show va = 0 ∨ va = 1 by omega) with rfl | rfl
  · have hA01 : Nat.pair 0 vb ≤ 1 := by
      interval_cases vb <;> decide
    have hgu : Nat.pair (Nat.pair 0 vb) 0 ≤ 3 :=
      pair_le_three _ _ hA01 (by omega)
    have hprec : OEvalnQ O (F' + 20) (.prec .zero (.comp .right .left))
        (Nat.pair (Nat.pair 0 vb) 0) = some (0, 0) := by
      have hg : Nat.pair (Nat.pair 0 vb) 0 ≤ F' + 19 := by
        have h1 : Nat.pair 0 vb ≤ 1 := by
          interval_cases vb <;> decide
        have h2 := pair_le_three (Nat.pair 0 vb) 0 h1 (by omega)
        omega
      have hcf := OEvalnQ_zero_some O (F' + 20) (by omega) (Nat.pair 0 vb)
        (by omega)
      exact OEvalnQ_prec_zero_some O (F' + 19) _ _ _ _ _ hg hcf
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp
  · have hA3 : Nat.pair 1 vb ≤ 3 := pair_le_three 1 vb (by omega) hvb
    have hg1 : Nat.pair (Nat.pair 1 vb) 1 ≤ F' + 19 := by
      have h2 := pair_le_fifteen (Nat.pair 1 vb) 1 hA3 (by omega)
      omega
    have hprec : OEvalnQ O (F' + 20) (.prec .zero (.comp .right .left))
        (Nat.pair (Nat.pair 1 vb) 1) = some (vb, 0) := by
      have hg0 : Nat.pair (Nat.pair 1 vb) 0 ≤ F' + 18 := by
        have h2 := pair_le_fifteen (Nat.pair 1 vb) 0 hA3 (by omega)
        omega
      have hcf : OEvalnQ O (F' + 20) (.zero : OCode) (Nat.pair 1 vb)
          = some (0, 0) :=
        OEvalnQ_zero_some O _ (by omega) _ (by omega)
      have hprec0 : OEvalnQ O (F' + 19) (.prec .zero (.comp .right .left))
          (Nat.pair (Nat.pair 1 vb) 0) = some (0, 0) :=
        OEvalnQ_prec_zero_some O (F' + 18) _ _ _ _ _ hg0
          (OEvalnQ_zero_some O _ (by omega) _ (by omega))
      have hcg : OEvalnQ O (F' + 20) (.comp .right .left)
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0)) = some (vb, 0) := by
        have hu1 : (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0)).unpair.1 ≤ 3 := by
          simpa [Nat.unpair_pair] using hA3
        have hx1 : Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0) ≤ 15 :=
          pair_le_fifteen _ _ hA3 (by decide)
        have h1 := OEvalnQ_comp_some O (F' + 20) (by omega) .right .left
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0)) _ _ _ _
          (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 0) hA3
              (by decide)
            omega)
          (by omega)
          (OEvalnQ_left_some O _ (by omega) _ (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 0) hA3
              (by decide)
            omega))
          (OEvalnQ_right_some O _ (by omega) _ (by omega))
        simpa [Nat.unpair_pair] using h1
      have hfin := OEvalnQ_prec_one_some O (F' + 18) _ _ (Nat.pair 1 vb)
        0 0 0 0 vb 0 hg1 hcf hprec0 hcg
      simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp

theorem orProg_eval (O : Nat → Bool) (F va vb : Nat)
    (hva : va ≤ 1) (hvb : vb ≤ 1) (hF : 20 ≤ F) :
    OEvalnQ O F orProg (Nat.pair va vb)
      = some (va + vb - va * vb, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 20 := ⟨F - 20, by omega⟩
  have pair_le_three : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → Nat.pair a b ≤ 3 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 1 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 4 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 2 by omega) 2
    omega
  have pair_le_fifteen : ∀ a b : Nat, a ≤ 3 → b ≤ 3 → Nat.pair a b ≤ 15 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 3 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 16 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 4 by omega) 2
    omega
  have hA : Nat.pair va vb ≤ 3 := pair_le_three va vb hva hvb
  have hpair : OEvalnQ O (F' + 20) (.pair (.pair .left .right) .left)
      (Nat.pair va vb) = some (Nat.pair (Nat.pair va vb) va, 0) := by
    have h1 := OEvalnQ_pair_some O (F' + 20) (by omega) (.pair .left .right)
      .left (Nat.pair va vb) _ _ _ _ (by omega)
      (OEvalnQ_pair_some O (F' + 20) (by omega) .left .right (Nat.pair va vb)
        _ _ _ _ (by omega)
        (OEvalnQ_left_some O _ (by omega) _ (by omega))
        (OEvalnQ_right_some O _ (by omega) _ (by omega)))
      (OEvalnQ_left_some O _ (by omega) _ (by omega))
    simpa [Nat.unpair_pair] using h1
  have hcfA : ∀ (G : Nat), 1 ≤ G →
      Nat.pair va vb ≤ G - 1 →
      OEvalnQ O G (.right : OCode) (Nat.pair va vb) = some (vb, 0) := by
    intro G hG hle
    have h1 := OEvalnQ_right_some O G hG (Nat.pair va vb) hle
    simpa [Nat.unpair_pair] using h1
  show OEvalnQ O (F' + 20) (.comp
    (.prec .right (.comp .succ .zero))
    (.pair (.pair .left .right) .left)) (Nat.pair va vb) = _
  rcases (show va = 0 ∨ va = 1 by omega) with rfl | rfl
  · have hA01 : Nat.pair 0 vb ≤ 1 := by
      interval_cases vb <;> decide
    have hgu : Nat.pair (Nat.pair 0 vb) 0 ≤ 3 :=
      pair_le_three _ _ hA01 (by omega)
    have hprec : OEvalnQ O (F' + 20)
        (.prec .right (.comp .succ .zero))
        (Nat.pair (Nat.pair 0 vb) 0) = some (vb, 0) := by
      have hg : Nat.pair (Nat.pair 0 vb) 0 ≤ F' + 19 := by
        have h1 : Nat.pair 0 vb ≤ 1 := by
          interval_cases vb <;> decide
        have h2 := pair_le_three (Nat.pair 0 vb) 0 h1 (by omega)
        omega
      exact OEvalnQ_prec_zero_some O (F' + 19) _ _ _ _ _ hg
        (hcfA (F' + 20) (by omega) (by omega))
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp
  · have hA3 : Nat.pair 1 vb ≤ 3 := pair_le_three 1 vb (by omega) hvb
    have hg1 : Nat.pair (Nat.pair 1 vb) 1 ≤ F' + 19 := by
      have h2 := pair_le_fifteen (Nat.pair 1 vb) 1 hA3 (by omega)
      omega
    have hprec : OEvalnQ O (F' + 20)
        (.prec .right (.comp .succ .zero))
        (Nat.pair (Nat.pair 1 vb) 1) = some (1, 0) := by
      have hg0 : Nat.pair (Nat.pair 1 vb) 0 ≤ F' + 18 := by
        have h2 := pair_le_fifteen (Nat.pair 1 vb) 0 hA3 (by omega)
        omega
      have hcf : OEvalnQ O (F' + 20) (.right : OCode) (Nat.pair 1 vb)
          = some (vb, 0) :=
        hcfA (F' + 20) (by omega) (by omega)
      have hprec0 : OEvalnQ O (F' + 19)
          (.prec .right (.comp .succ .zero))
          (Nat.pair (Nat.pair 1 vb) 0) = some (vb, 0) :=
        OEvalnQ_prec_zero_some O (F' + 18) _ _ _ _ _ hg0
          (hcfA (F' + 19) (by omega) (by omega))
      have hcg : OEvalnQ O (F' + 20) (.comp .succ .zero)
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 vb)) = some (1, 0) := by
        have h1 := OEvalnQ_comp_some O (F' + 20) (by omega) .succ .zero
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 vb)) 0 1 0 0
          (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 vb) hA3
              (pair_le_three 0 vb (by omega) hvb)
            omega)
          (by omega)
          (OEvalnQ_zero_some O _ (by omega) _ (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 vb) hA3
              (pair_le_three 0 vb (by omega) hvb)
            omega))
          (OEvalnQ_succ_some O _ (by omega) _ (by omega))
        simpa using h1
      have hfin := OEvalnQ_prec_one_some O (F' + 18) _ _ (Nat.pair 1 vb)
        vb 0 vb 0 1 0 hg1 hcf hprec0 hcg
      simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    have hval : 1 + vb - 1 * vb = 1 := by omega
    simp [hval]

/-- OCode program for a circuit at baked assignment code `acode`,
on input `0`, returning the value; oracle gates compile to
`.query` nodes. The `iteC` arm is eager (see section header). -/
def prog (acode : Nat) : Circ → OCode
  | .constF => .zero
  | .constT => constNat 1
  | .input i => constNat (bitOf acode i)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (prog acode c)
  | .andC x y => .comp andProg (.pair (prog acode x) (prog acode y))
  | .orC x y => .comp orProg (.pair (prog acode x) (prog acode y))
  | .oracleOf c => .comp .query (prog acode c)
  | .iteC cond x y =>
    .comp iteProg (.pair (.pair (prog acode x) (prog acode y))
      (prog acode cond))

/-- Ite-free fragment predicate (no `iteC` node). -/
def iteFree : Circ → Bool
  | .constF => true
  | .constT => true
  | .input _ => true
  | .oracleLeaf _ => true
  | .notC c => iteFree c
  | .andC a b => iteFree a && iteFree b
  | .orC a b => iteFree a && iteFree b
  | .oracleOf c => iteFree c
  | .iteC _ _ _ => false

/-- Route (a) grounding at sufficient fuel, ite-free oracle fragment:
`prog` preserves value and query count of `evalC` (index-oracle
grade; Alg-oracle grade via `fun n => OAlg (p.1, Nat.pair p.2 n)`). -/
theorem prog_correct_iteFree : ∀ (c : Circ), iteFree c = true →
    ∀ (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      OEvalnQ O F (prog acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1) := by
  intro c
  induction c with
  | constF =>
    intro _ O acode
    exact ⟨1, by simp [prog, OEvalnQ, evalC]⟩
  | constT =>
    intro _ O acode
    refine ⟨2, ?_⟩
    simp only [prog, evalC]
    rw [constNat_eval 1 2 O (by norm_num)]
    try simp [OEvalnQ]
  | input i =>
    intro _ O acode
    refine ⟨bitOf acode i + 1, ?_⟩
    simp only [prog, evalC, assign]
    rw [constNat_eval (bitOf acode i) (bitOf acode i + 1) O (by omega),
      bitOf_eq]
    rfl
  | oracleLeaf k =>
    intro _ O acode
    refine ⟨k + 1, ?_⟩
    show OEvalnQ O (k + 1) (.comp .query (constNat k)) 0 = _
    rw [OEvalnQ_comp_some O (k + 1) (by omega) .query (constNat k) 0 k _ 0 1
      (by omega) (by omega) (constNat_eval k (k + 1) O (by omega))
      (OEvalnQ_query_some O (k + 1) (by omega) k (by omega))]
    simp only [evalC]
    by_cases hk : O k <;> simp [hk]
  | notC c ih =>
    intro h O acode
    simp only [iteFree] at h
    obtain ⟨F₁, hF₁⟩ := ih h O acode
    refine ⟨max F₁ 3, ?_⟩
    have hmono := OEvalnQ_mono F₁ (max F₁ 3) (Nat.le_max_left F₁ 3) _ 0 O _
      hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax3 : 3 ≤ max F₁ 3 := Nat.le_max_right _ _
    show OEvalnQ O (max F₁ 3) (.comp notProg (prog acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (notProg_eval O _ _ hvle (Nat.le_max_right _ _))]
    simp only [evalC_notC]
    by_cases hv : (evalC O (assign acode) c).1 <;> simp [hv]
  | andC x y ihx ihy =>
    intro h O acode
    simp only [iteFree, Bool.and_eq_true] at h
    obtain ⟨F₁, hF₁⟩ := ihx h.1 O acode
    obtain ⟨F₂, hF₂⟩ := ihy h.2 O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax10 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp andProg (.pair (prog acode x) (prog acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (andProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [evalC_andC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | orC x y ihx ihy =>
    intro h O acode
    simp only [iteFree, Bool.and_eq_true] at h
    obtain ⟨F₁, hF₁⟩ := ihx h.1 O acode
    obtain ⟨F₂, hF₂⟩ := ihy h.2 O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax10 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp orProg (.pair (prog acode x) (prog acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (orProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [evalC_orC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | oracleOf c ih =>
    intro h O acode
    simp only [iteFree] at h
    obtain ⟨F₁, hF₁⟩ := ih h O acode
    refine ⟨max F₁ 2, ?_⟩
    have hmono := OEvalnQ_mono F₁ _ (Nat.le_max_left F₁ 2) _ 0 O _ hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax2 : 2 ≤ max F₁ 2 := Nat.le_max_right _ _
    show OEvalnQ O _ (.comp .query (prog acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (OEvalnQ_query_some O _ (by omega) _ (by omega))]
    simp only [evalC_oracleOf]
    by_cases hc : (evalC O (assign acode) c).1 <;> simp [hc]
  | iteC cond x y _ _ _ =>
    intro h
    simp [iteFree] at h

/-- tmCost corollary of route (a): at some fuel `F`, `tmCost` of the
program is `(F, evalC queries)`. -/
theorem prog_tmCost_iteFree {c : Circ} (hc : iteFree c = true)
    (O : Nat → Bool) (acode : Nat) :
    ∃ F : Nat, tmCost O F (prog acode c) 0
      = (F, (evalC O (assign acode) c).2.1) := by
  obtain ⟨F, hF⟩ := prog_correct_iteFree c hc O acode
  exact ⟨F, by unfold tmCost; rw [hF]⟩

/-- At the frozen consumed fuel the same program already fails
concretely: `oracleLeaf 2` has `bridgeBeta = 1`, but `prog` needs
fuel `> 2` for its `constNat 2` prefix (guard), so at fuel 1 its
`tmCost` is `(1, 0)` while the circuit cost is `(1, 1)`. -/
theorem prog_oracleLeaf2_beta_gap :
    tmCost (fun _ => true) (bridgeBeta (.oracleLeaf 2, 0))
        (prog 0 (.oracleLeaf 2)) 0
      ≠ oracleCostBridge (fun _ => true) (.oracleLeaf 2, 0) := by
  have hbeta : bridgeBeta (.oracleLeaf 2, 0) = 1 := rfl
  have h1 : tmCost (fun _ => true) (bridgeBeta (.oracleLeaf 2, 0))
      (prog 0 (.oracleLeaf 2)) 0 = (1, 0) := by
    rw [hbeta]
    simp [tmCost, prog, constNat, OEvalnQ]
  have h2 : oracleCostBridge (fun _ => true) (.oracleLeaf 2, 0) = (1, 1) := by
    decide
  rw [h1, h2]
  decide

/-! ## 8. (loop_bridgecoding_02, Part A route (b)) Obstruction at frozen beta fuel

The sufficient-fuel grounding of section 7 cannot be improved to
fuel `bridgeBeta` for oracle circuits, for any coding. Fuel-1
evaluations only ever query the oracle at index `0` and succeed
only at input `0` (`fuel1_eval`): every intermediate value passed
to a subcode at fuel 1 must be `≤ 0`. Hence an eval-preserving
coding at frozen beta would have to answer `oracleLeaf k` (beta 1,
value = transported oracle at the leaf index) using only the
transported oracle's bit at `0`; two Alg-oracles agreeing at
`decode (query, 0)` but differing at the leaf target give a
contradiction. The theorem needs no retraction hypothesis:
eval preservation at frozen beta (`∃ y q, OEvalnQ ... = some (y,q)`
with `y`/`q` the evalC value/queries) is already impossible.
Consequently the loop_01 (3,6)-vs-(3,0) embed obstruction is not
an artefact of the embed route alone at frozen fuel: at
`bridgeBeta` fuel every coding fails eval preservation on the
oracle fragment, while at sufficient fuel the section 7 programs
succeed on the ite-free fragment. -/

theorem fuel1_eval : ∀ (code : OCode) (x : Nat) (O : Nat → Bool)
    (y q : Nat), OEvalnQ O 1 code x = some (y, q) →
      x = 0 ∧ ∀ O' : Nat → Bool, O' 0 = O 0 →
        OEvalnQ O' 1 code x = some (y, q) := by
  intro code
  induction code with
  | zero =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (0, 0) := by
        have hh : OEvalnQ O 1 (.zero : OCode) 0 = some (0, 0) := by simp [OEvalnQ]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | succ =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (1, 0) := by
        have hh : OEvalnQ O 1 (.succ : OCode) 0 = some (1, 0) := by simp [OEvalnQ]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | left =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (0, 0) := by
        have hh : OEvalnQ O 1 (.left : OCode) 0 = some (0, 0) := by
          simp [OEvalnQ, show Nat.unpair 0 = (0, 0) from rfl]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | right =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (0, 0) := by
        have hh : OEvalnQ O 1 (.right : OCode) 0 = some (0, 0) := by
          simp [OEvalnQ, show Nat.unpair 0 = (0, 0) from rfl]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | query =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = ((if O 0 then 1 else 0), 1) := by
        have hh : OEvalnQ O 1 (.query : OCode) 0
            = some ((if O 0 then 1 else 0), 1) := by
          simp [OEvalnQ]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' hO' => by simp [OEvalnQ, hO']⟩
    | succ x' => simp [OEvalnQ] at h
  | pair cf cg ihf ihg =>
    intro x O y q h
    cases x with
    | zero =>
      cases hcf : OEvalnQ O 1 cf 0 with
      | none => simp [OEvalnQ, hcf] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        cases hcg : OEvalnQ O 1 cg 0 with
        | none => simp [OEvalnQ, hcf, hcg] at h
        | some p2 =>
          obtain ⟨v, qv⟩ := p2
          obtain ⟨-, tf⟩ := ihf 0 O u qu hcf
          obtain ⟨-, tg⟩ := ihg 0 O v qv hcg
          have h' : (y, q) = (Nat.pair u v, qu + qv) := by
            have hh : OEvalnQ O 1 (.pair cf cg) 0
                = some (Nat.pair u v, qu + qv) := by
              simp [OEvalnQ, hcf, hcg]
            rw [hh] at h
            exact (Option.some.inj h).symm
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨rfl, fun O' hO' => by
            simp [OEvalnQ, tf O' hO', tg O' hO']⟩
    | succ x' => simp [OEvalnQ] at h
  | comp cf cg ihf ihg =>
    intro x O y q h
    cases x with
    | zero =>
      cases hcg : OEvalnQ O 1 cg 0 with
      | none => simp [OEvalnQ, hcg] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        obtain ⟨-, tg⟩ := ihg 0 O u qu hcg
        cases hcf : OEvalnQ O 1 cf u with
        | none => simp [OEvalnQ, hcg, hcf] at h
        | some p2 =>
          obtain ⟨v, qv⟩ := p2
          obtain ⟨hu, tf⟩ := ihf u O v qv hcf
          have h' : (y, q) = (v, qu + qv) := by
            have hh : OEvalnQ O 1 (.comp cf cg) 0
                = some (v, qu + qv) := by
              simp [OEvalnQ, hcg, hcf]
            rw [hh] at h
            exact (Option.some.inj h).symm
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          subst hu
          exact ⟨rfl, fun O' hO' => by
            simp [OEvalnQ, tg O' hO', tf O' hO']⟩
    | succ x' => simp [OEvalnQ] at h
  | prec cf cg ihf ihg =>
    intro x O y q h
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    cases hpm : Nat.pair a m with
    | succ n => simp [OEvalnQ, hpm] at h
    | zero =>
      have ham : a = 0 ∧ m = 0 := by
        have h2 := Nat.add_le_pair a m
        omega
      obtain ⟨rfl, rfl⟩ := ham
      cases hcf : OEvalnQ O 1 cf 0 with
      | none => simp [OEvalnQ, hpm, hcf] at h
      | some p =>
        obtain ⟨base, qb⟩ := p
        obtain ⟨-, tf⟩ := ihf 0 O base qb hcf
        have h' : (y, q) = (base, qb) := by
          have hh : OEvalnQ O 1 (.prec cf cg) (Nat.pair 0 0)
              = some (base, qb) := by
            simp [OEvalnQ, hpm, hcf, Nat.unpaired,
              show Nat.unpair 0 = (0, 0) from rfl]
          rw [hh] at h
          exact (Option.some.inj h).symm
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨hpm, fun O' hO' => by
          simp [OEvalnQ, hpm, tf O' hO', Nat.unpaired,
            show Nat.unpair 0 = (0, 0) from rfl]⟩
  | rfind' cf ihf =>
    intro x O y q h
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    cases hpm : Nat.pair a m with
    | succ n => simp [OEvalnQ, hpm] at h
    | zero =>
      have ham : a = 0 ∧ m = 0 := by
        have h2 := Nat.add_le_pair a m
        omega
      obtain ⟨rfl, rfl⟩ := ham
      cases hcf : OEvalnQ O 1 cf (Nat.pair 0 0) with
      | none =>
        simp only [hpm] at hcf
        simp [OEvalnQ, hpm, hcf] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        obtain ⟨hp0, tf⟩ := ihf (Nat.pair 0 0) O u qu hcf
        simp only [hpm] at hcf tf
        cases u with
        | zero =>
          have hh : OEvalnQ O 1 (.rfind' cf) (Nat.pair 0 0)
              = some (0, qu) := by
            simp [OEvalnQ, hpm, hcf, Nat.unpaired,
              show Nat.unpair 0 = (0, 0) from rfl]
          rw [hh] at h
          have h' : (y, q) = (0, qu) := (Option.some.inj h).symm
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨hp0, fun O' hO' => by
            simp [OEvalnQ, hpm, hcf, tf O' hO', Nat.unpaired,
              show Nat.unpair 0 = (0, 0) from rfl]⟩
        | succ u' =>
          simp [OEvalnQ, hpm, hcf, Nat.unpaired,
            show Nat.unpair 0 = (0, 0) from rfl] at h

/-- OBSTRUCTION (route (b)): no coding `encode`/`decode` (no
retraction hypothesis needed) preserves `evalC` value and queries
as an `OEvalnQ` evaluation at the frozen consumed fuel
`bridgeBeta`, on the oracle fragment. Witness shape:
`oracleLeaf k` at beta 1, where fuel-1 evaluations depend only on
the transported oracle's bit at index 0, while the leaf's value is
the transported oracle at the leaf target point of `Alg`. Hence
no BridgeData-style `tmCost`-at-beta grounding with eval
preservation exists for circuits containing `oracleLeaf` gates.
(Section 7 grounds the ite-free oracle fragment at sufficient
fuel instead.) -/
theorem no_evalPreserving_at_betaCons :
    ¬ ∃ (encode : Alg → OCode × Nat) (decode : OCode × Nat → Alg),
      ∀ (O : Alg → Bool) (p : Alg), ∃ y q,
        OEvalnQ (fun n => O (decode (OCode.query, n))) (bridgeBeta p)
            (encode p).1 (encode p).2 = some (y, q)
          ∧ q = (evalC (fun n => O (p.1, Nat.pair p.2 n))
              (assign p.2) p.1).2.1
          ∧ y = (if (evalC (fun n => O (p.1, Nat.pair p.2 n))
              (assign p.2) p.1).1 then 1 else 0) := by
  rintro ⟨encode, decode, H⟩
  have key : ∀ k : Nat,
      (Circ.oracleLeaf k, Nat.pair 0 k) ≠ decode (OCode.query, 0) → False := by
    intro k hk
    set target : Alg := (Circ.oracleLeaf k, Nat.pair 0 k) with htarget
    set Oa : Alg → Bool := fun A => if A = target then true else false with hOa
    obtain ⟨ya, qa, ha, -, hya⟩ := H Oa (Circ.oracleLeaf k, 0)
    obtain ⟨yb, qb, hb, -, hyb⟩ := H (fun _ => false) (Circ.oracleLeaf k, 0)
    have hbeta : bridgeBeta (Circ.oracleLeaf k, 0) = 1 := rfl
    rw [hbeta] at ha hb
    obtain ⟨hx0, htransfer⟩ := fuel1_eval (encode (Circ.oracleLeaf k, 0)).1
      (encode (Circ.oracleLeaf k, 0)).2
      (fun n => Oa (decode (OCode.query, n))) ya qa ha
    have hagree : (fun n => (fun _ => false) (decode (OCode.query, n))) 0
        = (fun n => Oa (decode (OCode.query, n))) 0 := by
      show (false : Bool) = Oa (decode (OCode.query, 0))
      rw [hOa]
      simp [show decode (OCode.query, 0) ≠ target from fun h => hk h.symm]
    have hb' := htransfer (fun n => (fun _ => false) (decode (OCode.query, n)))
      hagree
    have hyy : ya = yb := by
      have h := Option.some.inj (hb'.symm.trans hb)
      exact congrArg Prod.fst h
    have hya1 : ya = 1 := by
      rw [hya]
      simp [evalC, hOa, htarget]
    have hyb0 : yb = 0 := by
      rw [hyb]
      simp [evalC]
    omega
  by_cases hd : decode (OCode.query, 0)
      = (Circ.oracleLeaf 1, Nat.pair 0 1)
  · exact key 2 (by
      intro hcon
      rw [hd] at hcon
      simp at hcon)
  · exact key 1 (fun h => hd h.symm)


/-! ## 9. (loop_bridgecoding_03, Task 1) Lazy iteC via prec conditional: exact leak formula + grounded else-oracle-free fragment

`evalC`'s `iteC` is lazy: cond, then only the taken branch (queries
and steps counted only there). `OEvalnQ` combinators are eager
(pair/comp evaluate subcodes as written), with one conditional
mechanism: `prec cf cg` on input `pair a m` evaluates `cf a` in
both arms (base), and in the `m = succ` arm also the recursive
`prec` call and `cg`. The prec-conditional coding below exploits
exactly that shape, with the leak made explicit:

- `progL` mirrors `prog` (section 7) except at `iteC`, where it
  uses `.comp (.prec (progL y) (.comp (progL x) .zero))
  (.pair .zero (progL cond))`: cond evaluated once by the pairing
  code (value `cv`, queries qcond); `prec` base is the else-branch
  program at input `a = 0`, step re-runs the then-branch program at
  input 0.
- Query accounting (`lazyQ`, proved by `progL_correct`): at `iteC`,
  queries are `qcond + qy` when `cv = false` (lazy-exact), and
  `qcond + 2*qy + qx` when `cv = true` (else-branch evaluated twice:
  prec base plus prec recursion base). So `progL` is lazy-exact
  exactly when the else-branch spends 0 queries on the taken-then
  oracle, in particular when the else-branch is oracle-free
  (`iteElseFree` fragment below; includes loop_01 `branchCirc`,
  whose else-branch is `constF`).
- General obstruction status: a query-node coding for arbitrary
  lazy `iteC` would have to branch on the cond value without
  evaluating the else program on the then path. Every OCode
  conditional combinator (`prec` base, `rfind'` first round)
  evaluates its base/first code on both paths, and pair/comp
  evaluate both subcodes; a fully general impossibility proof for
  arbitrary codings would need a traced-evaluator prefix invariant
  (executions under two oracles differing only at the cond index
  agree until the cond query, and the base code of the branching
  combinator is evaluated on both continuations). That invariant
  is NOT formalized here; what is proved is (i) the prec coding
  above with its exact leak formula for every circuit, (ii)
  exactness on the else-oracle-free fragment, and (iii) a concrete
  leak witness for this coding route (`leakCirc`: lazyQ 4 vs evalC
  queries 2 under the true oracle). No claim is made that an
  unrelated clever coding cannot do better on `iteC` with queried
  else-branch; the symmetric prec coding (base = then-branch,
  flag = 1 - cv) would symmetrically ground the then-oracle-free
  fragment and is not formalized. -/

/-- Pair bound used for guard estimates: `a, b ≤ 1 → pair a b ≤ 3`. -/
theorem pair_le_three_of_le_one : ∀ a b : Nat, a ≤ 1 → b ≤ 1 →
    Nat.pair a b ≤ 3 := by
  intro a b ha hb
  have hlt := Nat.pair_lt_max_add_one_sq a b
  have hM : max a b ≤ 1 := by omega
  have hsq : (max a b + 1) ^ 2 ≤ 4 :=
    Nat.pow_le_pow_left (show max a b + 1 ≤ 2 by omega) 2
  omega

/-- Prec-conditional lazy coding (see section header): mirrors
`prog` except the `iteC` arm. -/
def progL (acode : Nat) : Circ → OCode
  | .constF => .zero
  | .constT => constNat 1
  | .input i => constNat (bitOf acode i)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (progL acode c)
  | .andC x y => .comp andProg (.pair (progL acode x) (progL acode y))
  | .orC x y => .comp orProg (.pair (progL acode x) (progL acode y))
  | .oracleOf c => .comp .query (progL acode c)
  | .iteC cond x y =>
    .comp (.prec (progL acode y) (.comp (progL acode x) .zero))
      (.pair .zero (progL acode cond))

/-- Query count of `progL` programs (leak formula): at `iteC`, the
else-branch count is paid once on the else path and twice on the
then path (prec base + recursion base). -/
def lazyQ (O a : Nat → Bool) : Circ → Nat
  | .constF => 0
  | .constT => 0
  | .input _ => 0
  | .oracleLeaf _ => 1
  | .notC c => lazyQ O a c
  | .andC x y => lazyQ O a x + lazyQ O a y
  | .orC x y => lazyQ O a x + lazyQ O a y
  | .oracleOf c => lazyQ O a c + 1
  | .iteC cond x y =>
    lazyQ O a cond
      + (if (evalC O a cond).1
        then 2 * lazyQ O a y + lazyQ O a x
        else lazyQ O a y)

/-- `progL` correctness at sufficient fuel, all circuits: value is
`evalC`'s, query count is `lazyQ` (exact iff else-branch is
query-free on then-path oracles; see `lazyQ_eq_of_iteElseFree`). -/
theorem progL_correct : ∀ (c : Circ) (O : Nat → Bool) (acode : Nat),
    ∃ F : Nat,
      OEvalnQ O F (progL acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          lazyQ O (assign acode) c) := by
  intro c
  induction c with
  | constF =>
    intro O acode
    exact ⟨1, by simp [progL, OEvalnQ, evalC, lazyQ]⟩
  | constT =>
    intro O acode
    refine ⟨2, ?_⟩
    simp only [progL, evalC, lazyQ]
    rw [constNat_eval 1 2 O (by norm_num)]
    try simp [OEvalnQ]
  | input i =>
    intro O acode
    refine ⟨bitOf acode i + 1, ?_⟩
    simp only [progL, evalC, assign, lazyQ]
    rw [constNat_eval (bitOf acode i) (bitOf acode i + 1) O (by omega),
      bitOf_eq]
    rfl
  | oracleLeaf k =>
    intro O acode
    refine ⟨k + 1, ?_⟩
    show OEvalnQ O (k + 1) (.comp .query (constNat k)) 0 = _
    rw [OEvalnQ_comp_some O (k + 1) (by omega) .query (constNat k) 0 k _ 0 1
      (by omega) (by omega) (constNat_eval k (k + 1) O (by omega))
      (OEvalnQ_query_some O (k + 1) (by omega) k (by omega))]
    simp only [lazyQ, evalC]
    by_cases hk : O k <;> simp [hk]
  | notC c ih =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ih O acode
    refine ⟨max F₁ 3, ?_⟩
    have hmono := OEvalnQ_mono F₁ (max F₁ 3) (Nat.le_max_left F₁ 3) _ 0 O _
      hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax3 : 3 ≤ max F₁ 3 := Nat.le_max_right _ _
    show OEvalnQ O (max F₁ 3) (.comp notProg (progL acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (notProg_eval O _ _ hvle (Nat.le_max_right _ _))]
    simp only [lazyQ, evalC_notC]
    by_cases hv : (evalC O (assign acode) c).1 <;> simp [hv]
  | andC x y ihx ihy =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ihx O acode
    obtain ⟨F₂, hF₂⟩ := ihy O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax20 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp andProg (.pair (progL acode x) (progL acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (andProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [lazyQ, evalC_andC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | orC x y ihx ihy =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ihx O acode
    obtain ⟨F₂, hF₂⟩ := ihy O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax20 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp orProg (.pair (progL acode x) (progL acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (orProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [lazyQ, evalC_orC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | oracleOf c ih =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ih O acode
    refine ⟨max F₁ 2, ?_⟩
    have hmono := OEvalnQ_mono F₁ _ (Nat.le_max_left F₁ 2) _ 0 O _ hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax2 : 2 ≤ max F₁ 2 := Nat.le_max_right _ _
    show OEvalnQ O _ (.comp .query (progL acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (OEvalnQ_query_some O _ (by omega) _ (by omega))]
    simp only [lazyQ, evalC_oracleOf]
    by_cases hc : (evalC O (assign acode) c).1 <;> simp [hc]
  | iteC cond x y ihc ihx ihy =>
    intro O acode
    obtain ⟨Fc, hFc⟩ := ihc O acode
    obtain ⟨Fx, hFx⟩ := ihx O acode
    obtain ⟨Fy, hFy⟩ := ihy O acode
    refine ⟨max (max Fc Fx) Fy + 4, ?_⟩
    have hmonoC := OEvalnQ_mono Fc (max (max Fc Fx) Fy + 4) (by omega) _ 0 O _ hFc
    have hmonoX := OEvalnQ_mono Fx (max (max Fc Fx) Fy + 4) (by omega) _ 0 O _ hFx
    have hmonoY := OEvalnQ_mono Fy (max (max Fc Fx) Fy + 4) (by omega) _ 0 O _ hFy
    have hmonoY' := OEvalnQ_mono Fy (max (max Fc Fx) Fy + 3) (by omega) _ 0 O _
      hFy
    have hvc : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) cond).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have e01 : Nat.pair 0 1 = 1 := rfl
    have e00 : Nat.pair 0 0 = 0 := rfl
    have hpair0 : Nat.pair 0
        (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) cond).1 <;> decide
    have hpair : OEvalnQ O (max (max Fc Fx) Fy + 4)
        (.pair .zero (progL acode cond)) 0
        = some (Nat.pair 0
            (if (evalC O (assign acode) cond).1 then 1 else 0),
          0 + lazyQ O (assign acode) cond) :=
      OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
        (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hmonoC
    show OEvalnQ O _ (.comp
      (.prec (progL acode y) (.comp (progL acode x) .zero))
      (.pair .zero (progL acode cond))) 0 = _
    by_cases hc : (evalC O (assign acode) cond).1
    · have hvc1 : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc]
      rw [hvc1] at hpair
      have hprec : OEvalnQ O (max (max Fc Fx) Fy + 4)
          (.prec (progL acode y) (.comp (progL acode x) .zero))
          (Nat.pair 0 1)
          = some ((if (evalC O (assign acode) x).1 then 1 else 0),
            lazyQ O (assign acode) y + lazyQ O (assign acode) y
              + lazyQ O (assign acode) x) := by
        have hprec0 : OEvalnQ O (max (max Fc Fx) Fy + 3)
            (.prec (progL acode y) (.comp (progL acode x) .zero))
            (Nat.pair 0 0)
            = some ((if (evalC O (assign acode) y).1 then 1 else 0),
              lazyQ O (assign acode) y) :=
          OEvalnQ_prec_zero_some O (max (max Fc Fx) Fy + 2) _ _ _ _ _
            (by have e : Nat.pair 0 0 = 0 := rfl; omega) hmonoY'
        have hcg : OEvalnQ O (max (max Fc Fx) Fy + 4)
            (.comp (progL acode x) .zero)
            (Nat.pair 0 (Nat.pair 0
              (if (evalC O (assign acode) y).1 then 1 else 0)))
            = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              lazyQ O (assign acode) x) := by
          have hle1 : Nat.pair 0
              (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
            cases (evalC O (assign acode) y).1 <;> decide
          have hle2 := pair_le_three_of_le_one 0
            (Nat.pair 0 (if (evalC O (assign acode) y).1 then 1 else 0))
            (by omega) hle1
          have hd : Nat.pair 0 (Nat.pair 0
              (if (evalC O (assign acode) y).1 then 1 else 0)) ≤ 1 := by
            cases h : (evalC O (assign acode) y).1 <;> decide
          have h1 := OEvalnQ_comp_some O (max (max Fc Fx) Fy + 4) (by omega) (progL acode x) .zero
            (Nat.pair 0 (Nat.pair 0 (if (evalC O (assign acode) y).1 then 1 else 0))) 0 _ _ _
            (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega) (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega)
            (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hmonoX
          simpa using h1
        have hfin := OEvalnQ_prec_one_some O (max (max Fc Fx) Fy + 2) _ _ 0
          (if (evalC O (assign acode) y).1 then 1 else 0)
          (lazyQ O (assign acode) y)
          (if (evalC O (assign acode) y).1 then 1 else 0)
          (lazyQ O (assign acode) y)
          (if (evalC O (assign acode) x).1 then 1 else 0)
          (lazyQ O (assign acode) x)
          (by omega) hmonoY hprec0 hcg
        simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
      rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega) (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega)
        hpair hprec]
      simp [lazyQ, evalC_iteC, hc, two_mul]
    · have hvc0 : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc]
      rw [hvc0] at hpair
      have hprec : OEvalnQ O (max (max Fc Fx) Fy + 4)
          (.prec (progL acode y) (.comp (progL acode x) .zero))
          (Nat.pair 0 0)
          = some ((if (evalC O (assign acode) y).1 then 1 else 0),
            lazyQ O (assign acode) y) :=
        OEvalnQ_prec_zero_some O (max (max Fc Fx) Fy + 3) _ _ _ _ _
          (by have e : Nat.pair 0 0 = 0 := rfl; omega) hmonoY
      rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega) (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega)
        hpair hprec]
      simp [lazyQ, evalC_iteC, hc]

/-- Else-oracle-free fragment predicate: every `iteC` else-branch is
oracle-free (loop_01 predicate), recursively. -/
def iteElseFree : Circ → Bool
  | .constF => true
  | .constT => true
  | .input _ => true
  | .oracleLeaf _ => true
  | .oracleOf c => iteElseFree c
  | .notC c => iteElseFree c
  | .andC x y => iteElseFree x && iteElseFree y
  | .orC x y => iteElseFree x && iteElseFree y
  | .iteC cond x y =>
    iteElseFree cond && iteElseFree x && iteElseFree y && oracleFree y

/-- On the else-oracle-free fragment, `lazyQ` equals the lazy evalC
query count (the prec leak term vanishes: else-branch queries 0). -/
theorem lazyQ_eq_of_iteElseFree : ∀ (c : Circ), iteElseFree c = true →
    ∀ (O a : Nat → Bool), lazyQ O a c = (evalC O a c).2.1 := by
  intro c
  induction c with
  | constF => intro _ O a; rfl
  | constT => intro _ O a; rfl
  | input i => intro _ O a; rfl
  | oracleLeaf k => intro _ O a; rfl
  | notC c ih =>
    intro h O a
    simp only [iteElseFree] at h
    simp [lazyQ, evalC_notC, ih h]
  | andC x y ihx ihy =>
    intro h O a
    simp only [iteElseFree, Bool.and_eq_true] at h
    simp [lazyQ, evalC_andC, ihx h.1, ihy h.2]
  | orC x y ihx ihy =>
    intro h O a
    simp only [iteElseFree, Bool.and_eq_true] at h
    simp [lazyQ, evalC_orC, ihx h.1, ihy h.2]
  | oracleOf c ih =>
    intro h O a
    simp only [iteElseFree] at h
    simp [lazyQ, evalC_oracleOf, ih h]
  | iteC cond x y ihc ihx ihy =>
    intro h O a
    simp only [iteElseFree, Bool.and_eq_true] at h
    have hqy : lazyQ O a y = 0 := by
      rw [ihy h.1.2]
      exact queries_eq_zero_of_oracleFree y h.2 O a
    have hqy' : (evalC O a y).2.1 = 0 := by
      rw [← ihy h.1.2 O a]
      exact hqy
    simp only [lazyQ, evalC_iteC]
    by_cases hc : (evalC O a cond).1 <;>
      simp [hc, ihc h.1.1.1, ihx h.1.1.2, hqy, hqy']

/-- GROUNDED (Task 1): on the else-oracle-free fragment, `progL`
preserves evalC value and lazy query count at sufficient fuel. -/
theorem progL_tmCost_exact {c : Circ} (hc : iteElseFree c = true)
    (O : Nat → Bool) (acode : Nat) :
    ∃ F : Nat, tmCost O F (progL acode c) 0
        = (F, (evalC O (assign acode) c).2.1)
      ∧ OEvalnQ O F (progL acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1) := by
  obtain ⟨F, hF⟩ := progL_correct c O acode
  rw [lazyQ_eq_of_iteElseFree c hc O (assign acode)] at hF
  exact ⟨F, by unfold tmCost; rw [hF], hF⟩

/-- Leak witness circuit for the prec coding route. -/
def leakCirc : Circ := .iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2)

theorem leakCirc_lazyQ : lazyQ (fun _ => true) (assign 0) leakCirc = 4 := by
  decide

theorem leakCirc_evalC_queries :
    (evalC (fun _ => true) (assign 0) leakCirc).2.1 = 2 := by
  decide

/-- The prec coding `progL` is not lazy-exact at `leakCirc` under
the true oracle: its tmCost second component is 4, evalC's is 2
(the progL-specific leak; no general-coding impossibility is
claimed, see section header). -/
theorem progL_leak_at_leakCirc :
    ∃ F : Nat, tmCost (fun _ => true) F (progL 0 leakCirc) 0 = (F, 4) := by
  obtain ⟨F, hF⟩ := progL_correct leakCirc (fun _ => true) 0
  rw [leakCirc_lazyQ] at hF
  exact ⟨F, by unfold tmCost; rw [hF]⟩

/-! ## 10. (loop_bridgecoding_03, Task 2) B0 reverse: encode_decode refuted for prog coding, proved on Nat-coding image

BridgeData's reverse field is `encode_decode : forall q, encode
(decode q) = q` (surjectivity of `encode : Alg -> OCode x Nat`).
For the section 7 `prog` coding (`encodeProg`) this is FALSE for
every decode: `prog` never produces a `.rfind'` head code
(`prog_ne_rfind`, by cases on the circuit; `constNat` heads are
`.zero`/`.comp`), so no `decode` can map `(rfind' cf, n)` back.
Moreover `prog` is not injective in the circuit (assignment-bit
collisions at `input`), so even the `decode o encode = id`
direction fails for this coding (`encodeProg_no_retraction`).
The positive on-image statement is for the loop_01 Nat coding:
`encode (decode n) = n` for `n` in the range of `encode`, by
`decode_encode`. Surjectivity of an OCode-valued coding onto a
named sublanguage would require an injective coding with a
decoding section on that sublanguage; neither `prog` coding here
qualifies, and no such coding is claimed. -/

/-- `constNat` head constructors are only `.zero`/`.comp`. -/
theorem constNat_ne_rfind : ∀ (k : Nat) (cf : OCode),
    constNat k ≠ .rfind' cf := by
  intro k cf h
  cases k with
  | zero => simp [constNat] at h
  | succ k => simp [constNat] at h

/-- Image characterization (head form): `prog` never produces a
`.rfind'` head code. -/
theorem prog_ne_rfind : ∀ (acode : Nat) (c : Circ) (cf : OCode),
    prog acode c ≠ .rfind' cf := by
  intro acode c cf h
  cases c with
  | constF => simp [prog] at h
  | constT => exact constNat_ne_rfind 1 cf h
  | input i => exact constNat_ne_rfind _ cf h
  | oracleLeaf k => simp [prog] at h
  | notC c => simp [prog] at h
  | andC x y => simp [prog] at h
  | orC x y => simp [prog] at h
  | oracleOf c => simp [prog] at h
  | iteC cond x y => simp [prog] at h

/-- BridgeData-shaped encoding from the section 7 programs. -/
def encodeProg (p : Alg) : OCode × Nat := (prog p.2 p.1, 0)

/-- REFUTED (Task 2): no decode makes `encodeProg` surjective onto
`OCode × Nat`; in particular BridgeData `encode_decode` fails for
this coding with every decode. -/
theorem encodeProg_not_surjective :
    ¬ ∀ decode : OCode × Nat → Alg, ∀ q, encodeProg (decode q) = q := by
  intro h
  have hh := h (fun _ => (.constF, 0)) (.rfind' .zero, 0)
  exact prog_ne_rfind 0 .constF .zero (congrArg Prod.fst hh)

/-- `prog` collides on assignment bits (`input 0` vs `input 1` at
code 0), so no decode gives `decode o encodeProg = id` either. -/
theorem encodeProg_no_retraction :
    ¬ ∃ decode : OCode × Nat → Alg, ∀ p, decode (encodeProg p) = p := by
  rintro ⟨decode, hdec⟩
  have hcode : encodeProg (.input 0, 0) = encodeProg (.input 1, 0) := rfl
  have h1 := hdec (.input 0, 0)
  have h2 := hdec (.input 1, 0)
  rw [hcode] at h1
  have heq : (Circ.input 0, 0) = (Circ.input 1, 0) := h1.symm.trans h2
  exact absurd heq (by decide)

/-- Positive on-image form for the loop_01 Nat coding: the reverse
equation holds exactly on the range of `encode`. -/
theorem encode_decode_on_image : ∀ n : Nat,
    (∃ c : Circ, encode c = n) → encode (decode n) = n := by
  rintro n ⟨c, rfl⟩
  rw [decode_encode]


/-! ## 11. (loop_bridgecoding_04, Task 1) Leak characterization for the prec lazy coding

`progL_correct` (section 9) gives the `progL` query count as
`lazyQ`. Here the gap between `lazyQ` and the true lazy evalC
query count is isolated as an explicit recursive term `leakQ`:

- `lazyQ_eq_evalC_add_leak`: `lazyQ O a c = (evalC O a c).2.1 +
  leakQ O a c` for every circuit/oracle/assignment (kernel).
  At an `iteC` node the leak contribution is `leakQ cond +
  leakQ y` on the else path and `leakQ cond + leakQ x +
  2 * lazyQ y` on the then path (prec base + recursion base).
- `leakQ_eq_zero_iff` (pointwise, kernel): `leakQ O a c = 0`
  iff the recursive pointwise condition `leakZeroAt O a c`
  holds (at each iteC node on the taken path: sub-leaks zero,
  and on the then path additionally `lazyQ y = 0`).
- `progL_exact_iff_leakZeroAt` (kernel): `progL` is lazy-exact
  at `(O, acode)` (some fuel evaluation with value and evalC
  query count) iff `leakZeroAt O (assign acode) c`.
- Sufficient structural fragment: `iteElseFree c = true` implies
  `leakQ = 0` everywhere (`leakQ_eq_zero_of_iteElseFree`, from
  `lazyQ_eq_of_iteElseFree` + the characterization), recovering
  `progL_tmCost_exact`.
- The structural condition is NOT necessary pointwise-universally:
  `leakQ_zero_not_imp_iteElseFree` exhibits a circuit with
  `leakQ = 0` for all oracles/assignments whose else-branch is
  queried (`iteC constF (oracleLeaf 0) (oracleLeaf 1)`; cond is
  constant-false, so the then-leak term is never paid). Exactness
  is therefore a pointwise (oracle-dependent) property, exactly
  `leakZeroAt`; `iteElseFree` is its clean structural sufficient
  fragmentation. A general impossibility theorem for arbitrary
  oracle-independent codings on the full fragment is NOT claimed
  (it would need the traced-evaluator prefix invariant sketched
  in section 9); the symmetric prec coding grounding the
  then-oracle-free fragment is likewise not formalized. -/

/-- Explicit leak term: `lazyQ - evalC queries`, recursively. -/
def leakQ (O a : Nat → Bool) : Circ → Nat
  | .constF => 0
  | .constT => 0
  | .input _ => 0
  | .oracleLeaf _ => 0
  | .notC c => leakQ O a c
  | .andC x y => leakQ O a x + leakQ O a y
  | .orC x y => leakQ O a x + leakQ O a y
  | .oracleOf c => leakQ O a c
  | .iteC cond x y =>
    leakQ O a cond
      + (if (evalC O a cond).1
        then leakQ O a x + 2 * lazyQ O a y
        else leakQ O a y)

/-- Characterization: progL query count = lazy evalC count + leak. -/
theorem lazyQ_eq_evalC_add_leak : ∀ (c : Circ) (O a : Nat → Bool),
    lazyQ O a c = (evalC O a c).2.1 + leakQ O a c := by
  intro c
  induction c with
  | constF => intro O a; rfl
  | constT => intro O a; rfl
  | input i => intro O a; rfl
  | oracleLeaf k => intro O a; rfl
  | notC c ih =>
    intro O a
    simp [lazyQ, leakQ, evalC_notC, ih]
  | andC x y ihx ihy =>
    intro O a
    simp only [lazyQ, leakQ, evalC_andC, ihx, ihy]
    omega
  | orC x y ihx ihy =>
    intro O a
    simp only [lazyQ, leakQ, evalC_orC, ihx, ihy]
    omega
  | oracleOf c ih =>
    intro O a
    simp only [lazyQ, leakQ, evalC_oracleOf, ih]
    omega
  | iteC cond x y ihc ihx ihy =>
    intro O a
    by_cases hc : (evalC O a cond).1 <;>
      simp [lazyQ, leakQ, evalC_iteC, hc, ihc, ihx, ihy] <;> omega

/-- Pointwise leak-free condition (recursive, oracle-dependent). -/
def leakZeroAt (O a : Nat → Bool) : Circ → Prop
  | .constF => True
  | .constT => True
  | .input _ => True
  | .oracleLeaf _ => True
  | .notC c => leakZeroAt O a c
  | .andC x y => leakZeroAt O a x ∧ leakZeroAt O a y
  | .orC x y => leakZeroAt O a x ∧ leakZeroAt O a y
  | .oracleOf c => leakZeroAt O a c
  | .iteC cond x y =>
    leakZeroAt O a cond
      ∧ (if (evalC O a cond).1
        then leakZeroAt O a x ∧ lazyQ O a y = 0
        else leakZeroAt O a y)

theorem leakQ_eq_zero_iff : ∀ (c : Circ) (O a : Nat → Bool),
    leakQ O a c = 0 ↔ leakZeroAt O a c := by
  intro c
  induction c with
  | constF => intro O a; simp [leakQ, leakZeroAt]
  | constT => intro O a; simp [leakQ, leakZeroAt]
  | input i => intro O a; simp [leakQ, leakZeroAt]
  | oracleLeaf k => intro O a; simp [leakQ, leakZeroAt]
  | notC c ih =>
    intro O a
    simp [leakQ, leakZeroAt, ih]
  | andC x y ihx ihy =>
    intro O a
    simp [leakQ, leakZeroAt, ihx, ihy, Nat.add_eq_zero]
  | orC x y ihx ihy =>
    intro O a
    simp [leakQ, leakZeroAt, ihx, ihy, Nat.add_eq_zero]
  | oracleOf c ih =>
    intro O a
    simp [leakQ, leakZeroAt, ih]
  | iteC cond x y ihc ihx ihy =>
    intro O a
    by_cases hc : (evalC O a cond).1 <;>
      simp [leakQ, leakZeroAt, hc, ihc, ihx, ihy, Nat.add_eq_zero] <;>
      omega

/-- On the else-oracle-free fragment the leak vanishes everywhere. -/
theorem leakQ_eq_zero_of_iteElseFree (c : Circ)
    (hc : iteElseFree c = true) (O a : Nat → Bool) :
    leakQ O a c = 0 := by
  have h1 := lazyQ_eq_evalC_add_leak c O a
  have h2 := lazyQ_eq_of_iteElseFree c hc O a
  omega

/-- Pointwise characterization of progL lazy-exactness. -/
theorem progL_exact_iff_leakZeroAt (c : Circ) (O : Nat → Bool)
    (acode : Nat) :
    (∃ F : Nat, OEvalnQ O F (progL acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1))
      ↔ leakZeroAt O (assign acode) c := by
  constructor
  · rintro ⟨F₂, hF₂⟩
    obtain ⟨F₁, hF₁⟩ := progL_correct c O acode
    have hmono1 := OEvalnQ_mono F₁ (max F₁ F₂) (Nat.le_max_left F₁ F₂) _ 0 O _
      hF₁
    have hmono2 := OEvalnQ_mono F₂ (max F₁ F₂) (Nat.le_max_right F₁ F₂) _ 0 O _
      hF₂
    rw [hmono2] at hmono1
    have hqeq : lazyQ O (assign acode) c
        = (evalC O (assign acode) c).2.1 :=
      (congrArg Prod.snd (Option.some.inj hmono1)).symm
    have hleak : leakQ O (assign acode) c = 0 := by
      have h3 := lazyQ_eq_evalC_add_leak c O (assign acode)
      omega
    exact (leakQ_eq_zero_iff c O (assign acode)).mp hleak
  · intro hz
    have hleak : leakQ O (assign acode) c = 0 :=
      (leakQ_eq_zero_iff c O (assign acode)).mpr hz
    obtain ⟨F, hF⟩ := progL_correct c O acode
    refine ⟨F, ?_⟩
    rw [lazyQ_eq_evalC_add_leak c O (assign acode), hleak, Nat.add_zero] at hF
    exact hF

/-- The structural else-free condition is not necessary: a
constant-false cond never pays the then-branch leak, so leak is
identically zero although the else-branch is queried. -/
theorem leakQ_zero_not_imp_iteElseFree :
    (∀ O a : Nat → Bool,
      leakQ O a (.iteC .constF (.oracleLeaf 0) (.oracleLeaf 1)) = 0)
    ∧ iteElseFree (.iteC .constF (.oracleLeaf 0) (.oracleLeaf 1))
        = false := by
  constructor
  · intro O a
    simp [leakQ, evalC]
  · decide

/-! ## 12. (loop_bridgecoding_04, Task 2) Image characterization for the prog coding

Section 10 refuted BridgeData surjectivity for `encodeProg`
(`prog_ne_rfind`: no `.rfind'` head) and retraction in the other
direction (`encodeProg_no_retraction`: assignment-bit collisions).
Here the image is characterized at head-constructor level, and the
on-image reverse equation is proved for `encodeProg` (noncomputable
section, by choice on the range) and recalled for the Nat coding:

- `prog_head`: every `prog acode c` has head `.zero` or `.comp`
  (never `.query`/`.prec`/`.rfind'`/`.left`/`.right`/`.succ` bare);
  hence e.g. `.query`, `.prec .zero .zero`, `.rfind' .zero` are all
  outside the image (corollaries as stated for `rfind'` in
  section 10, same induction).
- `encodeProg_decode_on_image`: some (necessarily noncomputable,
  choice-based) decode satisfies `encodeProg (decode q) = q` on
  the range of `encodeProg`. Together with
  `encodeProg_no_retraction` this pins the BridgeData B0 status
  for this coding: forward retraction impossible (collisions),
  reverse on-image possible only by choice, reverse global
  impossible (head characterization). The loop_01 Nat coding
  remains the coding with a computable `decode o encode = id` on
  Circ (`decode_encode`) and on-image reverse
  (`encode_decode_on_image`, section 10), but its codomain is Nat,
  not OCode x Nat. No OCode-valued coding with both retraction
  directions on a named fragment is claimed. -/

theorem constNat_head : ∀ k : Nat,
    constNat k = .zero ∨ ∃ cf cg : OCode, constNat k = .comp cf cg := by
  intro k
  cases k with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨.succ, constNat k, rfl⟩

/-- Head characterization of the prog image. -/
theorem prog_head : ∀ (acode : Nat) (c : Circ),
    prog acode c = .zero ∨ ∃ cf cg : OCode, prog acode c = .comp cf cg := by
  intro acode c
  cases c with
  | constF => exact Or.inl rfl
  | constT => exact constNat_head 1
  | input i => exact constNat_head _
  | oracleLeaf k => exact Or.inr ⟨.query, constNat k, rfl⟩
  | notC c => exact Or.inr ⟨notProg, prog acode c, rfl⟩
  | andC x y => exact Or.inr ⟨andProg, _, rfl⟩
  | orC x y => exact Or.inr ⟨orProg, _, rfl⟩
  | oracleOf c => exact Or.inr ⟨.query, prog acode c, rfl⟩
  | iteC cond x y => exact Or.inr ⟨_, _, rfl⟩

/-- On-image reverse equation for `encodeProg` (choice section;
no computability claimed). -/
theorem encodeProg_decode_on_image :
    ∃ decode : OCode × Nat → Alg,
      ∀ q, (∃ p, encodeProg p = q) → encodeProg (decode q) = q := by
  classical
  refine ⟨fun q => if h : ∃ p, encodeProg p = q
    then Classical.choose h else (.constF, 0), fun q hq => ?_⟩
  simp only [dif_pos hq]
  exact Classical.choose_spec hq


/-! ## 13. (loop_bridgecoding_05) Index sets and the lazy traced evaluator

Shared infrastructure for the two tasks below.

- `oracleIdx c` / `inputIdx c`: the finite lists of oracle indices
  (oracleLeaf targets and both possible `oracleOf` query indices
  `0, 1`) resp. assignment indices the lazy evaluation of `c` can
  consult. `evalC`/`lazyQ`/`leakQ` depend only on the oracle and
  assignment restricted to these lists (`*_eq_of_agreeIdx`).
- `traceC O a c`: the list of oracle indices queried by the lazy
  evaluation of `c` under `O, a`, in order. The traced-prefix
  invariant for the lazy evaluator itself: if `O'` agrees with `O`
  on `traceC O a c` and `a'` agrees with `a` on `inputIdx c`, the
  lazy evaluation (value, steps, and trace) is identical
  (`evalC_trace_eq_of_agreeTrace`). An evaluation of a coding has
  the *lazy traced-prefix property* (`HasLazyTrace`) when its
  value and query count are unchanged under every such trace-
  agreeing oracle change. Sections 14 shows the eager/prec
  selector classes below factor their query counts through the
  unchosen branch evaluation, i.e. they do not have this property
  in general; the counting/factorization form of the invariant is
  what is proved there. -/

def inputIdx : Circ → List Nat
  | .constF => []
  | .constT => []
  | .input i => [i]
  | .oracleLeaf _ => []
  | .notC c => inputIdx c
  | .andC x y => inputIdx x ++ inputIdx y
  | .orC x y => inputIdx x ++ inputIdx y
  | .oracleOf c => inputIdx c
  | .iteC cond x y => inputIdx cond ++ inputIdx x ++ inputIdx y

def oracleIdx : Circ → List Nat
  | .constF => []
  | .constT => []
  | .input _ => []
  | .oracleLeaf k => [k]
  | .notC c => oracleIdx c
  | .andC x y => oracleIdx x ++ oracleIdx y
  | .orC x y => oracleIdx x ++ oracleIdx y
  | .oracleOf c => 0 :: 1 :: oracleIdx c
  | .iteC cond x y => oracleIdx cond ++ oracleIdx x ++ oracleIdx y

theorem evalC_eq_of_agreeIdx : ∀ (c : Circ) (O a O' a' : Nat → Bool),
    (∀ k ∈ oracleIdx c, O' k = O k) → (∀ k ∈ inputIdx c, a' k = a k) →
    evalC O' a' c = evalC O a c := by
  intro c
  induction c with
  | constF => intro O a O' a' _ _; rfl
  | constT => intro O a O' a' _ _; rfl
  | input i =>
    intro O a O' a' _ ha
    simp [evalC, ha i (by simp [inputIdx])]
  | oracleLeaf k =>
    intro O a O' a' hO _
    simp [evalC, hO k (by simp [oracleIdx])]
  | notC c ih =>
    intro O a O' a' hO ha
    simp [evalC_notC, ih O a O' a' hO ha]
  | andC x y ihx ihy =>
    intro O a O' a' hO ha
    simp [evalC_andC,
      ihx O a O' a' (fun k hk => hO k (List.mem_append_left _ hk))
        (fun k hk => ha k (List.mem_append_left _ hk)),
      ihy O a O' a' (fun k hk => hO k (List.mem_append_right _ hk))
        (fun k hk => ha k (List.mem_append_right _ hk))]
  | orC x y ihx ihy =>
    intro O a O' a' hO ha
    simp [evalC_orC,
      ihx O a O' a' (fun k hk => hO k (List.mem_append_left _ hk))
        (fun k hk => ha k (List.mem_append_left _ hk)),
      ihy O a O' a' (fun k hk => hO k (List.mem_append_right _ hk))
        (fun k hk => ha k (List.mem_append_right _ hk))]
  | oracleOf c ih =>
    intro O a O' a' hO ha
    have hsub := ih O a O' a'
      (fun k hk => hO k (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 1 hk))) ha
    have h0 : O' 0 = O 0 := hO 0 (by simp [oracleIdx])
    have h1 : O' 1 = O 1 := hO 1 (by simp [oracleIdx])
    by_cases hv : (evalC O a c).1 <;> simp [evalC_oracleOf, hsub, hv, h0, h1]
  | iteC cond x y ihc ihx ihy =>
    intro O a O' a' hO ha
    have hc := ihc O a O' a'
      (fun k hk => hO k (List.mem_append_left _ (List.mem_append_left _ hk)))
      (fun k hk => ha k (List.mem_append_left _ (List.mem_append_left _ hk)))
    have hx := ihx O a O' a'
      (fun k hk => hO k (List.mem_append_left _ (List.mem_append_right _ hk)))
      (fun k hk => ha k (List.mem_append_left _ (List.mem_append_right _ hk)))
    have hy := ihy O a O' a'
      (fun k hk => hO k (List.mem_append_right _ hk))
      (fun k hk => ha k (List.mem_append_right _ hk))
    by_cases hv : (evalC O a cond).1 <;> simp [evalC_iteC, hc, hv, hx, hy]

theorem lazyQ_eq_of_agreeIdx : ∀ (c : Circ) (O a O' a' : Nat → Bool),
    (∀ k ∈ oracleIdx c, O' k = O k) → (∀ k ∈ inputIdx c, a' k = a k) →
    lazyQ O' a' c = lazyQ O a c := by
  intro c
  induction c with
  | constF => intro O a O' a' _ _; rfl
  | constT => intro O a O' a' _ _; rfl
  | input i => intro O a O' a' _ _; rfl
  | oracleLeaf k => intro O a O' a' _ _; rfl
  | notC c ih =>
    intro O a O' a' hO ha
    simp [lazyQ, ih O a O' a' hO ha]
  | andC x y ihx ihy =>
    intro O a O' a' hO ha
    simp [lazyQ,
      ihx O a O' a' (fun k hk => hO k (List.mem_append_left _ hk))
        (fun k hk => ha k (List.mem_append_left _ hk)),
      ihy O a O' a' (fun k hk => hO k (List.mem_append_right _ hk))
        (fun k hk => ha k (List.mem_append_right _ hk))]
  | orC x y ihx ihy =>
    intro O a O' a' hO ha
    simp [lazyQ,
      ihx O a O' a' (fun k hk => hO k (List.mem_append_left _ hk))
        (fun k hk => ha k (List.mem_append_left _ hk)),
      ihy O a O' a' (fun k hk => hO k (List.mem_append_right _ hk))
        (fun k hk => ha k (List.mem_append_right _ hk))]
  | oracleOf c ih =>
    intro O a O' a' hO ha
    simp [lazyQ, ih O a O' a'
      (fun k hk => hO k (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 1 hk))) ha]
  | iteC cond x y ihc ihx ihy =>
    intro O a O' a' hO ha
    have hc := evalC_eq_of_agreeIdx cond O a O' a'
      (fun k hk => hO k (List.mem_append_left _ (List.mem_append_left _ hk)))
      (fun k hk => ha k (List.mem_append_left _ (List.mem_append_left _ hk)))
    have hx := ihx O a O' a'
      (fun k hk => hO k (List.mem_append_left _ (List.mem_append_right _ hk)))
      (fun k hk => ha k (List.mem_append_left _ (List.mem_append_right _ hk)))
    have hy := ihy O a O' a'
      (fun k hk => hO k (List.mem_append_right _ hk))
      (fun k hk => ha k (List.mem_append_right _ hk))
    have hcc := ihc O a O' a'
      (fun k hk => hO k (List.mem_append_left _ (List.mem_append_left _ hk)))
      (fun k hk => ha k (List.mem_append_left _ (List.mem_append_left _ hk)))
    by_cases hv : (evalC O a cond).1 <;> simp [lazyQ, hc, hv, hx, hy, hcc]

theorem leakQ_eq_of_agreeIdx : ∀ (c : Circ) (O a O' a' : Nat → Bool),
    (∀ k ∈ oracleIdx c, O' k = O k) → (∀ k ∈ inputIdx c, a' k = a k) →
    leakQ O' a' c = leakQ O a c := by
  intro c
  induction c with
  | constF => intro O a O' a' _ _; rfl
  | constT => intro O a O' a' _ _; rfl
  | input i => intro O a O' a' _ _; rfl
  | oracleLeaf k => intro O a O' a' _ _; rfl
  | notC c ih =>
    intro O a O' a' hO ha
    simp [leakQ, ih O a O' a' hO ha]
  | andC x y ihx ihy =>
    intro O a O' a' hO ha
    simp [leakQ,
      ihx O a O' a' (fun k hk => hO k (List.mem_append_left _ hk))
        (fun k hk => ha k (List.mem_append_left _ hk)),
      ihy O a O' a' (fun k hk => hO k (List.mem_append_right _ hk))
        (fun k hk => ha k (List.mem_append_right _ hk))]
  | orC x y ihx ihy =>
    intro O a O' a' hO ha
    simp [leakQ,
      ihx O a O' a' (fun k hk => hO k (List.mem_append_left _ hk))
        (fun k hk => ha k (List.mem_append_left _ hk)),
      ihy O a O' a' (fun k hk => hO k (List.mem_append_right _ hk))
        (fun k hk => ha k (List.mem_append_right _ hk))]
  | oracleOf c ih =>
    intro O a O' a' hO ha
    simp [leakQ, ih O a O' a'
      (fun k hk => hO k (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 1 hk))) ha]
  | iteC cond x y ihc ihx ihy =>
    intro O a O' a' hO ha
    have hco : ∀ k ∈ oracleIdx cond, O' k = O k :=
      fun k hk => hO k (List.mem_append_left _ (List.mem_append_left _ hk))
    have hca : ∀ k ∈ inputIdx cond, a' k = a k :=
      fun k hk => ha k (List.mem_append_left _ (List.mem_append_left _ hk))
    have hc := evalC_eq_of_agreeIdx cond O a O' a' hco hca
    have hcc := ihc O a O' a' hco hca
    have hcl := lazyQ_eq_of_agreeIdx cond O a O' a' hco hca
    have hx := ihx O a O' a'
      (fun k hk => hO k (List.mem_append_left _ (List.mem_append_right _ hk)))
      (fun k hk => ha k (List.mem_append_left _ (List.mem_append_right _ hk)))
    have hy := ihy O a O' a'
      (fun k hk => hO k (List.mem_append_right _ hk))
      (fun k hk => ha k (List.mem_append_right _ hk))
    have hly := lazyQ_eq_of_agreeIdx y O a O' a'
      (fun k hk => hO k (List.mem_append_right _ hk))
      (fun k hk => ha k (List.mem_append_right _ hk))
    by_cases hv : (evalC O a cond).1 <;> simp [leakQ, hc, hv, hx, hy, hly, hcc]

/-- Lazy traced evaluator: oracle indices queried, in order. -/
def traceC (O a : Nat → Bool) : Circ → List Nat
  | .constF => []
  | .constT => []
  | .input _ => []
  | .oracleLeaf k => [k]
  | .notC c => traceC O a c
  | .andC x y => traceC O a x ++ traceC O a y
  | .orC x y => traceC O a x ++ traceC O a y
  | .oracleOf c => traceC O a c ++ [if (evalC O a c).1 then 1 else 0]
  | .iteC cond x y =>
    traceC O a cond
      ++ (if (evalC O a cond).1 then traceC O a x else traceC O a y)

/-- Traced-prefix invariant for the lazy evaluator: agreement on
the traced indices (and inputs) fixes the whole lazy evaluation. -/
theorem evalC_trace_eq_of_agreeTrace : ∀ (c : Circ) (O a O' a' : Nat → Bool),
    (∀ k ∈ traceC O a c, O' k = O k) → (∀ k ∈ inputIdx c, a' k = a k) →
    evalC O' a' c = evalC O a c ∧ traceC O' a' c = traceC O a c := by
  intro c
  induction c with
  | constF => intro O a O' a' _ _; exact ⟨rfl, rfl⟩
  | constT => intro O a O' a' _ _; exact ⟨rfl, rfl⟩
  | input i =>
    intro O a O' a' _ ha
    exact ⟨by simp [evalC, ha i (by simp [inputIdx])], rfl⟩
  | oracleLeaf k =>
    intro O a O' a' hO _
    exact ⟨by simp [evalC, hO k (by simp [traceC])], rfl⟩
  | notC c ih =>
    intro O a O' a' hO ha
    obtain ⟨h1, h2⟩ := ih O a O' a' hO ha
    exact ⟨by simp [evalC_notC, h1], by simp [traceC, h2]⟩
  | andC x y ihx ihy =>
    intro O a O' a' hO ha
    have hax : ∀ k ∈ traceC O a x, O' k = O k :=
      fun k hk => hO k (List.mem_append_left _ hk)
    have hay : ∀ k ∈ traceC O a y, O' k = O k :=
      fun k hk => hO k (List.mem_append_right _ hk)
    have hix : ∀ k ∈ inputIdx x, a' k = a k :=
      fun k hk => ha k (List.mem_append_left _ hk)
    have hiy : ∀ k ∈ inputIdx y, a' k = a k :=
      fun k hk => ha k (List.mem_append_right _ hk)
    obtain ⟨h1, h2⟩ := ihx O a O' a' hax hix
    obtain ⟨h3, h4⟩ := ihy O a O' a' hay hiy
    exact ⟨by simp [evalC_andC, h1, h3], by simp [traceC, h2, h4]⟩
  | orC x y ihx ihy =>
    intro O a O' a' hO ha
    have hax : ∀ k ∈ traceC O a x, O' k = O k :=
      fun k hk => hO k (List.mem_append_left _ hk)
    have hay : ∀ k ∈ traceC O a y, O' k = O k :=
      fun k hk => hO k (List.mem_append_right _ hk)
    have hix : ∀ k ∈ inputIdx x, a' k = a k :=
      fun k hk => ha k (List.mem_append_left _ hk)
    have hiy : ∀ k ∈ inputIdx y, a' k = a k :=
      fun k hk => ha k (List.mem_append_right _ hk)
    obtain ⟨h1, h2⟩ := ihx O a O' a' hax hix
    obtain ⟨h3, h4⟩ := ihy O a O' a' hay hiy
    exact ⟨by simp [evalC_orC, h1, h3], by simp [traceC, h2, h4]⟩
  | oracleOf c ih =>
    intro O a O' a' hO ha
    obtain ⟨h1, h2⟩ := ih O a O' a' (fun k hk => hO k (List.mem_append_left _ hk)) ha
    constructor
    · by_cases hv : (evalC O a c).1
      · have hidx : O' 1 = O 1 := hO 1 (by simp [traceC, hv])
        simp [evalC_oracleOf, h1, hv, hidx]
      · have hidx : O' 0 = O 0 := hO 0 (by simp [traceC, hv])
        simp [evalC_oracleOf, h1, hv, hidx]
    · by_cases hv : (evalC O a c).1 <;> simp [traceC, h1, h2, hv]
  | iteC cond x y ihc ihx ihy =>
    intro O a O' a' hO ha
    have hco : ∀ k ∈ traceC O a cond, O' k = O k :=
      fun k hk => hO k (List.mem_append_left _ hk)
    have hca : ∀ k ∈ inputIdx cond, a' k = a k :=
      fun k hk => ha k (List.mem_append_left _ (List.mem_append_left _ hk))
    obtain ⟨hc1, hc2⟩ := ihc O a O' a' hco hca
    have hxA : ∀ k ∈ inputIdx x, a' k = a k :=
      fun k hk => ha k (List.mem_append_left _ (List.mem_append_right _ hk))
    have hyA : ∀ k ∈ inputIdx y, a' k = a k :=
      fun k hk => ha k (List.mem_append_right _ hk)
    by_cases hv : (evalC O a cond).1
    · have hxO : ∀ k ∈ traceC O a x, O' k = O k := by
        intro k hk
        apply hO k
        simp only [traceC, hv, if_true]
        exact List.mem_append_right _ hk
      obtain ⟨hx1, hx2⟩ := ihx O a O' a' hxO hxA
      constructor
      · simp [evalC_iteC, hc1, hv, hx1]
      · simp [traceC, hc1, hc2, hv, hx2]
    · have hyO : ∀ k ∈ traceC O a y, O' k = O k := by
        intro k hk
        apply hO k
        simp only [traceC, hv, if_false]
        exact List.mem_append_right _ hk
      obtain ⟨hy1, hy2⟩ := ihy O a O' a' hyO hyA
      constructor
      · simp [evalC_iteC, hc1, hv, hy1]
      · simp [traceC, hc1, hc2, hv, hy2]

/-- Lazy traced-prefix property of a coding (see section header):
successful evaluations are unchanged by oracle changes agreeing
on the lazy trace. -/
def HasLazyTrace (code : Nat → Circ → OCode) : Prop :=
  ∀ (c : Circ) (O O' : Nat → Bool) (acode F z q : Nat),
    OEvalnQ O F (code acode c) 0 = some (z, q) →
    (∀ k ∈ traceC O (assign acode) c, O' k = O k) →
    OEvalnQ O' F (code acode c) 0 = some (z, q)

/-! ## 14. (loop_bridgecoding_05, Task 1) Traced-prefix obstruction for named eager/prec selector coding classes

Attempt at the general traced-prefix invariant left open in
loop_03/04, with the hypothesis class stated EXPLICITLY. No claim
is made for arbitrary codings.

Coding classes (single `iteC` node; subcodes `cc xc yc` and the
assignment code are arbitrary, the coding is oracle-independent
because codes are fixed OCode terms):

- *prec-selector class* (`precSelCode cc xc yc`):
  `.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)`. This is
  exactly the `progL` selector shape, with arbitrary subcodes in
  place of the recursive `progL` subcodes. Restrictions that make
  the obstruction true: the prec base is the else subcode `yc`
  (evaluated in both arms by the `OEvalnQ` prec semantics), and
  the prec step is `.comp xc .zero`, i.e. it re-runs the then
  subcode at input `0` and IGNORES the base result. A prec
  selector whose step reuses the base result (arbitrary step
  code) is NOT in this class: the reuse can offset the base
  query count in special cases, and no obstruction is claimed
  there. `rfind'`-headed selectors are likewise not in the class
  and not covered.
- *eager-pair class* (`eagerSelCode F cc xc yc`):
  `.comp F (.pair (.pair xc yc) cc)` for an ARBITRARY combiner
  code `F`. This is the `prog` selector shape (section 7) with
  arbitrary subcodes and combiner.

Exactness is at sufficient fuel, pointwise at `(O, acode)`, for
the node circuit and each subcircuit (`ExactAt`): the code at
input `0` returns the evalC value bit and the lazy evalC query
count of its circuit.

Theorems (the traced-prefix invariant in factorization form):
the decomposition lemmas (`OEvalnQ_*_inv`) say a successful
eager/prec evaluation traces through its subevaluations and its
query count is the sum of the traced parts, with the else/base
subevaluation present on BOTH prec arms. Hence:

- `precSel_exact_imp`: prec-selector exactness at an `iteC`
  node, given exactness of the three subcodes at the same point,
  forces `cond = false` or `(evalC y).2.1 = 0`: on the then path
  the total is `qcond + 2*qElse + qThen`, so exactness against
  the lazy total `qcond + qThen` forces the unchosen
  (else-branch) traced queries to vanish. This is the
  `leakZeroAt`-type condition at the node, for every coding in
  the class, not only `progL`.
- `eagerSel_exact_imp`: eager-pair exactness forces the
  unchosen branch's lazy queries to vanish on either path (and
  the combiner `F` to spend 0 queries there).

Together with `progL_exact_iff_leakZeroAt` (loop_04) this pins
lazy exactness for the two selector mechanisms OCode programs
actually use for branching here (pair-eager and prec-base),
while arbitrary-step prec selectors, `rfind'` selectors, and
non-compositional codings remain outside the proved class. -/

/-- Successful comp evaluations factor through their subcodes. -/
theorem OEvalnQ_comp_inv : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (x z q : Nat),
    OEvalnQ O F (.comp cf cg) x = some (z, q) →
    ∃ u v qu qv, OEvalnQ O F cg x = some (u, qu)
      ∧ OEvalnQ O F cf u = some (v, qv) ∧ z = v ∧ q = qu + qv := by
  intro O F cf cg x z q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F' =>
    by_cases hx : x ≤ F'
    · cases hcg : OEvalnQ O (F' + 1) cg x with
      | none => simp [OEvalnQ, hx, hcg] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        cases hcf : OEvalnQ O (F' + 1) cf u with
        | none => simp [OEvalnQ, hx, hcg, hcf] at h
        | some p2 =>
          obtain ⟨v, qv⟩ := p2
          simp [OEvalnQ, hx, hcg, hcf] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨u, v, qu, qv, rfl, hcf, rfl, rfl⟩
    · simp [OEvalnQ, hx] at h

/-- Successful pair evaluations factor through both subcodes. -/
theorem OEvalnQ_pair_inv : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (x z q : Nat),
    OEvalnQ O F (.pair cf cg) x = some (z, q) →
    ∃ u v qu qv, OEvalnQ O F cf x = some (u, qu)
      ∧ OEvalnQ O F cg x = some (v, qv) ∧ z = Nat.pair u v ∧ q = qu + qv := by
  intro O F cf cg x z q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F' =>
    by_cases hx : x ≤ F'
    · cases hcf : OEvalnQ O (F' + 1) cf x with
      | none => simp [OEvalnQ, hx, hcf] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        cases hcg : OEvalnQ O (F' + 1) cg x with
        | none => simp [OEvalnQ, hx, hcf, hcg] at h
        | some p2 =>
          obtain ⟨v, qv⟩ := p2
          simp [OEvalnQ, hx, hcf, hcg] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨u, v, qu, qv, rfl, rfl, rfl, rfl⟩
    · simp [OEvalnQ, hx] at h

/-- Successful zero evaluations have value and queries `0`. -/
theorem OEvalnQ_zero_inv : ∀ (O : Nat → Bool) (F : Nat) (x z q : Nat),
    OEvalnQ O F .zero x = some (z, q) → z = 0 ∧ q = 0 := by
  intro O F x z q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F' =>
    by_cases hx : x ≤ F'
    · simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · simp [OEvalnQ, hx] at h

/-- Successful prec evaluations at `pair a 0` factor through the
base code (the zero arm). -/
theorem OEvalnQ_prec_zero_inv : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a z q : Nat),
    OEvalnQ O F (.prec cf cg) (Nat.pair a 0) = some (z, q) →
    ∃ v qv, OEvalnQ O F cf a = some (v, qv) ∧ z = v ∧ q = qv := by
  intro O F cf cg a z q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F' =>
    by_cases hg : Nat.pair a 0 ≤ F'
    · cases hcf : OEvalnQ O (F' + 1) cf a with
      | none => simp [OEvalnQ, hg, hcf] at h
      | some p =>
        obtain ⟨v, qv⟩ := p
        simp [OEvalnQ, hg, hcf] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, qv, rfl, rfl, rfl⟩
    · simp [OEvalnQ, hg] at h

/-- Successful prec evaluations at `pair a 1` factor through the
base code (paid in the succ arm), the recursive prec call at
`pair a 0`, and the step code: the query count is the sum of the
three traced parts. -/
theorem OEvalnQ_prec_one_inv : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a z q : Nat),
    OEvalnQ O F (.prec cf cg) (Nat.pair a 1) = some (z, q) →
    ∃ base qb i qi z' qz, OEvalnQ O F cf a = some (base, qb)
      ∧ OEvalnQ O (F - 1) (.prec cf cg) (Nat.pair a 0) = some (i, qi)
      ∧ OEvalnQ O F cg (Nat.pair a (Nat.pair 0 i)) = some (z', qz)
      ∧ z = z' ∧ q = qb + qi + qz := by
  intro O F cf cg a z q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F1 =>
    cases F1 with
    | zero =>
      have hge : 1 ≤ Nat.pair a 1 := Nat.right_le_pair a 1
      simp [OEvalnQ, show ¬ Nat.pair a 1 ≤ 0 by omega] at h
    | succ F' =>
      by_cases hg : Nat.pair a 1 ≤ F' + 1
      · unfold OEvalnQ at h
        simp only [hg, Nat.unpaired, Nat.unpair_pair, Option.bind_some,
          Option.map_bind] at h
        cases hcf : OEvalnQ O (F' + 2) cf a with
        | none => simp [hcf] at h
        | some p =>
          obtain ⟨base, qb⟩ := p
          cases hprec : OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a 0) with
          | none => simp [hcf, hprec] at h
          | some p2 =>
            obtain ⟨i, qi⟩ := p2
            cases hcg : OEvalnQ O (F' + 2) cg (Nat.pair a (Nat.pair 0 i)) with
            | none => simp [hcf, hprec, hcg] at h
            | some p3 =>
              obtain ⟨z', qz⟩ := p3
              simp [hcf, hprec, hcg] at h
              have hzz := h
              exact ⟨base, qb, i, qi, z', qz, rfl, hprec, hcg, hzz.1.symm,
                hzz.2.symm⟩
      · simp [OEvalnQ, hg] at h

/-- Pointwise exactness of a single code for a circuit at
sufficient fuel: value bit and lazy evalC query count. -/
def ExactAt (code : OCode) (O : Nat → Bool) (acode : Nat) (c : Circ) : Prop :=
  ∃ F : Nat, OEvalnQ O F code 0
    = some ((if (evalC O (assign acode) c).1 then 1 else 0),
      (evalC O (assign acode) c).2.1)

/-- Prec-selector coding class (see section header): else-branch
base, then-branch step at input `0` ignoring the base result,
cond fed as the prec flag. -/
def precSelCode (cc xc yc : OCode) : OCode :=
  .comp (.prec yc (.comp xc .zero)) (.pair .zero cc)

/-- Eager-pair selector coding class (see section header):
arbitrary combiner over both eagerly evaluated branches. -/
def eagerSelCode (F cc xc yc : OCode) : OCode :=
  .comp F (.pair (.pair xc yc) cc)

/-- OBSTRUCTION for the prec-selector class: exactness at the
`iteC` node forces the cond to be false or the else-branch to
spend 0 lazy queries at this point. -/
theorem precSel_exact_imp {cc xc yc : OCode} {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hx : ExactAt xc O acode x)
    (hy : ExactAt yc O acode y)
    (hw : ExactAt (precSelCode cc xc yc) O acode (.iteC cond x y)) :
    (evalC O (assign acode) cond).1 = false
      ∨ (evalC O (assign acode) y).2.1 = 0 := by
  obtain ⟨Fw, hwF0⟩ := hw
  obtain ⟨Fc, hcF0⟩ := hc
  obtain ⟨Fx, hxF0⟩ := hx
  obtain ⟨Fy, hyF0⟩ := hy
  set F := max (max Fw Fc) (max Fx Fy) with hFdef
  have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
  have hcF := OEvalnQ_mono Fc F (by omega) _ 0 O _ hcF0
  have hxF := OEvalnQ_mono Fx F (by omega) _ 0 O _ hxF0
  have hyF := OEvalnQ_mono Fy F (by omega) _ 0 O _ hyF0
  -- factor the whole evaluation (comp, then pair)
  obtain ⟨u1, v1, qu1, qv1, hpairF, hprecF, _, hqwhole⟩ :=
    OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
  obtain ⟨u0, u2, q0, q2, hzF, hccF, hu1, hqu1⟩ :=
    OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
  obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
  have hcc : (u2, q2) = ((if (evalC O (assign acode) cond).1 then 1 else 0),
      (evalC O (assign acode) cond).2.1) :=
    Option.some.inj (hccF.symm.trans hcF)
  obtain ⟨hu2, hq2⟩ := Prod.mk.injEq .. |>.mp hcc
  cases hcond : (evalC O (assign acode) cond).1 with
  | false => exact Or.inl rfl
  | true =>
    right
    -- cond bit is 1: the prec input is `pair 0 1`
    have hu1' : u1 = Nat.pair 0 1 := by
      rw [hu1, hu0, hu2, hcond]
      simp
    rw [hu1'] at hprecF
    obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, _, hqprec⟩ :=
      OEvalnQ_prec_one_inv O F _ _ 0 _ _ hprecF
    -- base code is yc: its queries are the else lazy queries
    have hqb : qb = (evalC O (assign acode) y).2.1 :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hyF))).2
    -- recursion at `pair 0 0` is again the base code at fuel F-1
    obtain ⟨v2, qv2, hcf2, _, hqi⟩ := OEvalnQ_prec_zero_inv O (F - 1) _ _ 0 _ _ hrecF
    have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ 0 O _ hcf2
    have hqi2 : qi = qb := by
      have h1 : (v2, qv2) = (base, qb) :=
        Option.some.inj (hcf2F.symm.trans hcfF)
      rw [hqi]
      exact (Prod.mk.injEq .. |>.mp h1).2
    -- step `.comp xc .zero` runs xc at input 0
    obtain ⟨u3, v3, qzero, qxc, hzstep, hxcstep, _, hqz⟩ :=
      OEvalnQ_comp_inv O F _ _ _ _ _ hstepF
    obtain ⟨hu3, hqzero⟩ := OEvalnQ_zero_inv O F _ _ _ hzstep
    rw [hu3] at hxcstep
    have hqxc : qxc = (evalC O (assign acode) x).2.1 :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hxcstep.symm.trans hxF))).2
    -- exactness equation for the whole node
    have hqite : (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1
          + (evalC O (assign acode) x).2.1 := by
      simp [evalC_iteC, hcond]
    omega

/-- OBSTRUCTION for the eager-pair class: exactness at the
`iteC` node forces the unchosen branch's lazy queries to vanish
on whichever path is taken. -/
theorem eagerSel_exact_imp {F cc xc yc : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hx : ExactAt xc O acode x)
    (hy : ExactAt yc O acode y)
    (hw : ExactAt (eagerSelCode F cc xc yc) O acode (.iteC cond x y)) :
    ((evalC O (assign acode) cond).1 = true
        → (evalC O (assign acode) y).2.1 = 0)
      ∧ ((evalC O (assign acode) cond).1 = false
        → (evalC O (assign acode) x).2.1 = 0) := by
  obtain ⟨Fw, hwF0⟩ := hw
  obtain ⟨Fc, hcF0⟩ := hc
  obtain ⟨Fx, hxF0⟩ := hx
  obtain ⟨Fy, hyF0⟩ := hy
  set F := max (max Fw Fc) (max Fx Fy) with hFdef
  have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
  have hcF := OEvalnQ_mono Fc F (by omega) _ 0 O _ hcF0
  have hxF := OEvalnQ_mono Fx F (by omega) _ 0 O _ hxF0
  have hyF := OEvalnQ_mono Fy F (by omega) _ 0 O _ hyF0
  obtain ⟨u1, v1, qu1, qv1, hpairF, hFF, _, hqwhole⟩ :=
    OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
  obtain ⟨u2, u3, q23, qcc, hpair23F, hccF, _, hqu1⟩ :=
    OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
  obtain ⟨ux, uy, qx, qy, hxcF, hycF, _, hq23⟩ :=
    OEvalnQ_pair_inv O F _ _ 0 _ _ hpair23F
  have hqc : qcc = (evalC O (assign acode) cond).2.1 :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hccF.symm.trans hcF))).2
  have hqx : qx = (evalC O (assign acode) x).2.1 :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hxcF.symm.trans hxF))).2
  have hqy : qy = (evalC O (assign acode) y).2.1 :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hycF.symm.trans hyF))).2
  have hqite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
      (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1
          + (if hv then (evalC O (assign acode) x).2.1
            else (evalC O (assign acode) y).2.1) := by
    intro hv hvv
    cases hv <;> simp [evalC_iteC, hvv]
  constructor
  · intro hv
    have hqi := hqite true hv
    simp at hqi
    omega
  · intro hv
    have hqi := hqite false hv
    simp at hqi
    omega

/-- `progL`'s `iteC` arm is the prec-selector shape. -/
theorem progL_iteC_eq_precSel (acode : Nat) (cond x y : Circ) :
    progL acode (.iteC cond x y)
      = precSelCode (progL acode cond) (progL acode x) (progL acode y) :=
  rfl

/-- Pointwise exactness of `progL` on oracle leaves (any oracle):
the subcode exactness hypothesis of `precSel_exact_imp` for the
`leakCirc` instance below. -/
theorem progL_leaf_exactAt (k : Nat) (O : Nat → Bool) :
    ExactAt (progL 0 (.oracleLeaf k)) O 0 (.oracleLeaf k) := by
  obtain ⟨F, hF⟩ := progL_correct (.oracleLeaf k) O 0
  refine ⟨F, ?_⟩
  simpa [lazyQ, evalC] using hF

/-- The prec-selector obstruction at `leakCirc`: `progL` has no
lazy-exact evaluation of `leakCirc` under the true oracle (the
general-class form of `progL_leak_at_leakCirc`). -/
theorem precSel_not_exactAt_leakCirc :
    ¬ ExactAt (progL 0 leakCirc) (fun _ => true) 0 leakCirc := by
  intro hw
  have hleaves := precSel_exact_imp
    (progL_leaf_exactAt 0 (fun _ => true))
    (progL_leaf_exactAt 1 (fun _ => true))
    (progL_leaf_exactAt 2 (fun _ => true)) hw
  cases hleaves with
  | inl h => simp [leakCirc, evalC] at h
  | inr h => simp [leakCirc, evalC] at h

/-! ## 15. (loop_bridgecoding_05, Task 2) Prec-family leak: pointwise and decidable characterizations

Generalization of the loop_03 `leakCirc` witness
(`progL_leak_at_leakCirc`), in three forms:

- Pointwise node characterization (`leakQ_pos_iteC_iff`): at an
  `iteC` node, `leakQ > 0` iff the cond leaks, or the cond is
  true and (the then-branch leaks or the else-branch spends
  `lazyQ > 0` queries), or the cond is false and the
  else-branch leaks. In particular a queried else-branch under
  a true cond is sufficient (`leakQ_pos_of_then_branch_query`:
  cond true + `(evalC y).2.1 > 0` at the same `(O, a)` forces
  `leakQ (iteC cond x y) > 0`), for arbitrary `cond, x, y` — the
  prec-family leak, not just `leakCirc`. The family
  `precLeakFamily k = iteC (oracleLeaf 0) (oracleLeaf 1)
  (oracleLeaf k)` has `leakQ = 2` under the true oracle for
  every `k`.
- Decidable syntactic condition (`leakPossibleDec`): a circuit
  can leak (`∃ O a, leakQ O a c > 0`) iff the finite search over
  all oracle/assignment functions on the relevant index lists
  (`oracleIdx`/`inputIdx`, section 13, via `allFuncs`) finds a
  positive leak. This answers the "decidable syntactic
  condition?" question exactly, not approximately: the naive
  syntactic guesses are wrong in both directions (a queried
  else-branch under a never-true cond leaks nowhere,
  `unreachableElseCirc`; a constant-false cond needs no
  else-oracle-freeness, loop_04), because reachability couples
  the cond value and the branch query through the SAME
  `(O, a)`. The finite-search decidability works because
  `leakQ` depends only on `O, a` restricted to `oracleIdx c`,
  `inputIdx c` (`leakQ_eq_of_agreeIdx`).
- Structural recursive form (`CanLeak`): the same existential,
  unfolded node by node with the oracle/assignment coupling
  kept inside each `iteC` clause; `exists_leakQ_pos_iff_canLeak`
  and `leakPossibleDec_eq_true_iff_canLeak`.

No claim beyond `progL`'s leak term `leakQ` (loop_04): the
characterizations are about where the prec coding's leak is
positive, pointwise and existentially. -/

/-- Pointwise leak positivity at an `iteC` node. -/
theorem leakQ_pos_iteC_iff (O a : Nat → Bool) (cond x y : Circ) :
    0 < leakQ O a (.iteC cond x y) ↔
      0 < leakQ O a cond
        ∨ ((evalC O a cond).1 = true
            ∧ (0 < leakQ O a x ∨ 0 < lazyQ O a y))
        ∨ ((evalC O a cond).1 = false ∧ 0 < leakQ O a y) := by
  by_cases hv : (evalC O a cond).1 <;> simp [leakQ, hv] <;> omega

/-- Prec-family leak, pointwise: a true cond whose else-branch
spends lazy queries at the same point forces positive leak at
the node, for arbitrary subcircuits. -/
theorem leakQ_pos_of_then_branch_query {cond x y : Circ} {O a : Nat → Bool}
    (hc : (evalC O a cond).1 = true) (hy : 0 < (evalC O a y).2.1) :
    0 < leakQ O a (.iteC cond x y) := by
  have h := lazyQ_eq_evalC_add_leak y O a
  simp [leakQ, hc]
  omega

/-- Prec-family leak, existential form. -/
theorem exists_leakQ_pos_iteC_of_then {cond x y : Circ}
    (h : ∃ O a : Nat → Bool, (evalC O a cond).1 = true
      ∧ 0 < (evalC O a y).2.1) :
    ∃ O a : Nat → Bool, 0 < leakQ O a (.iteC cond x y) := by
  obtain ⟨O, a, hc, hy⟩ := h
  exact ⟨O, a, leakQ_pos_of_then_branch_query hc hy⟩

/-- Generalized prec leak family: `leakCirc` with a variable
else leaf index. -/
def precLeakFamily (k : Nat) : Circ :=
  .iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf k)

theorem precLeakFamily_leakQ (k : Nat) :
    leakQ (fun _ => true) (assign 0) (precLeakFamily k) = 2 := by
  simp [precLeakFamily, leakQ, lazyQ, evalC]

/-- Update a Boolean function at one index. -/
def updFun (f : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool :=
  fun n => if n = k then b else f n

/-- All Boolean functions on a finite index list, as a list:
every `O : Nat → Bool` agrees on the list with one of them. -/
def allFuncs : List Nat → List (Nat → Bool)
  | [] => [fun _ => false]
  | k :: l => (allFuncs l).map (fun f => updFun f k false)
      ++ (allFuncs l).map (fun f => updFun f k true)

theorem exists_mem_allFuncs_agree : ∀ (l : List Nat) (O : Nat → Bool),
    ∃ f ∈ allFuncs l, ∀ k ∈ l, f k = O k := by
  intro l
  induction l with
  | nil =>
    intro O
    exact ⟨fun _ => false, by simp [allFuncs], fun k hk => by simp at hk⟩
  | cons k l ih =>
    intro O
    obtain ⟨f, hf, hagree⟩ := ih O
    cases hOk : O k with
    | false =>
      refine ⟨updFun f k false, ?_, ?_⟩
      · simp only [allFuncs]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp [updFun, hOk]
        · have hjl : j ∈ l := by simpa [hjk] using hj
          simp [updFun, hjk, hagree j hjl]
    | true =>
      refine ⟨updFun f k true, ?_, ?_⟩
      · simp only [allFuncs]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp [updFun, hOk]
        · have hjl : j ∈ l := by simpa [hjk] using hj
          simp [updFun, hjk, hagree j hjl]

/-- Decidable finite-search leak test: searches all oracle and
assignment functions on the relevant index lists of `c`. -/
def leakPossibleDec (c : Circ) : Bool :=
  (allFuncs (oracleIdx c)).any fun O =>
    (allFuncs (inputIdx c)).any fun a => decide (0 < leakQ O a c)

/-- The finite-search test is exact: it fires iff some oracle
and assignment make the leak positive. -/
theorem leakPossibleDec_eq_true_iff : ∀ (c : Circ),
    leakPossibleDec c = true ↔ ∃ O a : Nat → Bool, 0 < leakQ O a c := by
  intro c
  constructor
  · intro h
    obtain ⟨O, hO, hO'⟩ := List.any_eq_true.mp h
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hO'
    exact ⟨O, a, of_decide_eq_true ha⟩
  · rintro ⟨O, a, hp⟩
    obtain ⟨O0, hO0mem, hOagr⟩ := exists_mem_allFuncs_agree (oracleIdx c) O
    obtain ⟨a0, ha0mem, haagr⟩ := exists_mem_allFuncs_agree (inputIdx c) a
    have hp0 : 0 < leakQ O0 a0 c := by
      rw [leakQ_eq_of_agreeIdx c O a O0 a0 hOagr haagr]
      exact hp
    exact List.any_eq_true.mpr ⟨O0, hO0mem,
      List.any_eq_true.mpr ⟨a0, ha0mem, by simp [hp0]⟩⟩

/-- Structural recursive form of "leaks somewhere", with the
`(O, a)` coupling kept inside each `iteC` clause. -/
def CanLeak : Circ → Prop
  | .constF => False
  | .constT => False
  | .input _ => False
  | .oracleLeaf _ => False
  | .notC c => CanLeak c
  | .andC x y => CanLeak x ∨ CanLeak y
  | .orC x y => CanLeak x ∨ CanLeak y
  | .oracleOf c => CanLeak c
  | .iteC cond x y =>
    CanLeak cond
      ∨ (∃ O a : Nat → Bool, (evalC O a cond).1 = true
          ∧ (0 < leakQ O a x ∨ 0 < lazyQ O a y))
      ∨ (∃ O a : Nat → Bool, (evalC O a cond).1 = false
          ∧ 0 < leakQ O a y)

theorem exists_leakQ_pos_iff_canLeak : ∀ (c : Circ),
    (∃ O a : Nat → Bool, 0 < leakQ O a c) ↔ CanLeak c := by
  intro c
  induction c with
  | constF =>
    constructor
    · rintro ⟨O, a, h⟩
      simp [leakQ] at h
    · intro h
      exact False.elim h
  | constT =>
    constructor
    · rintro ⟨O, a, h⟩
      simp [leakQ] at h
    · intro h
      exact False.elim h
  | input i =>
    constructor
    · rintro ⟨O, a, h⟩
      simp [leakQ] at h
    · intro h
      exact False.elim h
  | oracleLeaf k =>
    constructor
    · rintro ⟨O, a, h⟩
      simp [leakQ] at h
    · intro h
      exact False.elim h
  | notC c ih =>
    simp only [CanLeak, leakQ]
    exact ih
  | andC x y ihx ihy =>
    constructor
    · rintro ⟨O, a, h⟩
      simp only [leakQ] at h
      have h' : 0 < leakQ O a x ∨ 0 < leakQ O a y := by omega
      cases h' with
      | inl hx => exact Or.inl (ihx.mp ⟨O, a, hx⟩)
      | inr hy => exact Or.inr (ihy.mp ⟨O, a, hy⟩)
    · intro h
      cases h with
      | inl hx =>
        obtain ⟨O, a, hp⟩ := ihx.mpr hx
        exact ⟨O, a, by simp [leakQ]; omega⟩
      | inr hy =>
        obtain ⟨O, a, hp⟩ := ihy.mpr hy
        exact ⟨O, a, by simp [leakQ]; omega⟩
  | orC x y ihx ihy =>
    constructor
    · rintro ⟨O, a, h⟩
      simp only [leakQ] at h
      have h' : 0 < leakQ O a x ∨ 0 < leakQ O a y := by omega
      cases h' with
      | inl hx => exact Or.inl (ihx.mp ⟨O, a, hx⟩)
      | inr hy => exact Or.inr (ihy.mp ⟨O, a, hy⟩)
    · intro h
      cases h with
      | inl hx =>
        obtain ⟨O, a, hp⟩ := ihx.mpr hx
        exact ⟨O, a, by simp [leakQ]; omega⟩
      | inr hy =>
        obtain ⟨O, a, hp⟩ := ihy.mpr hy
        exact ⟨O, a, by simp [leakQ]; omega⟩
  | oracleOf c ih =>
    simp only [CanLeak, leakQ]
    exact ih
  | iteC cond x y ihc _ _ =>
    constructor
    · rintro ⟨O, a, h⟩
      rw [leakQ_pos_iteC_iff] at h
      cases h with
      | inl hcond => exact Or.inl (ihc.mp ⟨O, a, hcond⟩)
      | inr h =>
        cases h with
        | inl hthen => exact Or.inr (Or.inl ⟨O, a, hthen⟩)
        | inr helse => exact Or.inr (Or.inr ⟨O, a, helse⟩)
    · intro h
      cases h with
      | inl hcond =>
        obtain ⟨O, a, hp⟩ := ihc.mpr hcond
        exact ⟨O, a, (leakQ_pos_iteC_iff O a cond x y).mpr (Or.inl hp)⟩
      | inr h =>
        cases h with
        | inl hthen =>
          obtain ⟨O, a, hv, hh⟩ := hthen
          exact ⟨O, a, (leakQ_pos_iteC_iff O a cond x y).mpr
            (Or.inr (Or.inl ⟨hv, hh⟩))⟩
        | inr helse =>
          obtain ⟨O, a, hv, hh⟩ := helse
          exact ⟨O, a, (leakQ_pos_iteC_iff O a cond x y).mpr
            (Or.inr (Or.inr ⟨hv, hh⟩))⟩

/-- The decidable test and the structural form agree. -/
theorem leakPossibleDec_eq_true_iff_canLeak (c : Circ) :
    leakPossibleDec c = true ↔ CanLeak c :=
  (leakPossibleDec_eq_true_iff c).trans (exists_leakQ_pos_iff_canLeak c)

/-- Naive-syntactic-failure witness: the else-branch is queried
and the cond mentions a query, but the cond is never true, so
the leak is nowhere positive and the decidable test agrees. -/
def unreachableElseCirc : Circ :=
  .iteC (.andC (.oracleLeaf 0) (.notC (.oracleLeaf 0)))
    .constF (.oracleLeaf 1)

theorem unreachableElseCirc_cond_false : ∀ O a : Nat → Bool,
    (evalC O a (.andC (.oracleLeaf 0) (.notC (.oracleLeaf 0)))).1 = false := by
  intro O a
  by_cases h : O 0 <;> simp [evalC, h]

theorem unreachableElseCirc_leakQ_zero : ∀ O a : Nat → Bool,
    leakQ O a unreachableElseCirc = 0 := by
  intro O a
  have hc := unreachableElseCirc_cond_false O a
  simp [unreachableElseCirc, leakQ, hc]

theorem unreachableElseCirc_leakPossibleDec :
    leakPossibleDec unreachableElseCirc = false := by
  cases hd : leakPossibleDec unreachableElseCirc with
  | false => rfl
  | true =>
    obtain ⟨O, a, hp⟩ := (leakPossibleDec_eq_true_iff _).mp hd
    rw [unreachableElseCirc_leakQ_zero] at hp
    omega

theorem unreachableElseCirc_not_canLeak : ¬ CanLeak unreachableElseCirc := by
  intro h
  obtain ⟨O, a, hp⟩ := (exists_leakQ_pos_iff_canLeak _).mpr h
  rw [unreachableElseCirc_leakQ_zero] at hp
  omega

/-- The generalized prec leak family passes the decidable test. -/
theorem precLeakFamily_leakPossibleDec (k : Nat) :
    leakPossibleDec (precLeakFamily k) = true :=
  (leakPossibleDec_eq_true_iff _).mpr
    ⟨fun _ => true, assign 0, by simp [precLeakFamily_leakQ]⟩

/-- Prec-headed characterization, packaged: a true cond with a
query-spending else-branch at one point gives both a positive
leak at that point and `CanLeak` of the whole node. -/
theorem canLeak_iteC_of_then_query {cond x y : Circ}
    (h : ∃ O a : Nat → Bool, (evalC O a cond).1 = true
      ∧ 0 < (evalC O a y).2.1) :
    CanLeak (.iteC cond x y) ∧ leakPossibleDec (.iteC cond x y) = true := by
  have hex : ∃ O a : Nat → Bool, 0 < leakQ O a (.iteC cond x y) := exists_leakQ_pos_iteC_of_then h
  exact ⟨(exists_leakQ_pos_iff_canLeak _).mp hex,
    (leakPossibleDec_eq_true_iff _).mpr hex⟩

/-! ## 16. (loop_bridgecoding_06, Task 1) Arbitrary-step prec selectors: obstruction persists

Loop_05 section 14 obstructed the prec-selector class
`precSelCode cc xc yc = .comp (.prec yc (.comp xc .zero)) (.pair
.zero cc)`, whose step re-runs the then-subcode at input 0 ignoring
the prec base result. Here the step is an ARBITRARY code `cg`
(base-result reusing allowed): `precSelGenCode cc yc cg =
.comp (.prec yc cg) (.pair .zero cc)`. The counting obstruction
survives verbatim, because it never used the step shape: on the
then path the prec evaluation factors (section 14 inv lemmas) as
base `yc` at input 0 (queries = else lazy queries, by else
exactness of `yc`), recursive prec at `pair 0 0` (again `yc` at
fuel-1, same queries by monotonicity), plus the step `cg` at input
`pair 0 (pair 0 (else value))` — whatever `cg` computes from the
base result, its queries are nonnegative and additive. Hence:

- `precSelGen_factor_then`: factorization at sufficient fuel with
  explicit query equation `qcond + 2*qElse + qz` and the step
  evaluation isolated (any `cg`, base result available in its
  input).
- `precSelGen_exact_imp`: exactness (pointwise, ExactAt) at the
  iteC node forces `cond = false` or `2 * qElse ≤ qThen`: base
  reuse cannot offset the doubled else count; it can only spend
  the slack `qThen - 2*qElse` inside `cg`.
- `precSelGen_exact_imp_strong` (two-oracle): if additionally the
  selector is exact at two oracles agreeing off one then-index,
  with cond true at both, equal cond/else counts and else value,
  but different then values, then `2*qElse + 1 ≤ qThen`: the step
  must spend at least one query on the flipped index (new lemma
  `queries_zero_independent`: a zero-query evaluation is
  oracle-independent), so even counting-permitted cases
  (`qThen ≥ 2*qElse`) need genuine slack.
- Corollaries: `precSelGen_not_exactAt_leakCirc` (all subcodes
  exact leaves, any step: 2*1 ≤ 1 false) and
  `precSelGen_not_exactAt_dupLeaf` (then-branch
  `andC (oracleLeaf 1) (oracleLeaf 1)`, 2*1+1 ≤ 2 false via the
  strong form; the counting-permitted case is still obstructed
  by dependence).

Not claimed: exactness constructions for arbitrary-step prec
selectors in the slack regime (`qThen ≥ 2*qElse + 1` and step
shortcutting): possible in principle pointwise (step computes
then-value with fewer queries than the then subcode, e.g. by
short-circuit/reuse inside `cg`), but no general construction is
formalized; the obstruction theorems above are the exact boundary
proved here: necessary conditions `cond=false ∨ 2*qElse ≤ qThen`
(pointwise) and `2*qElse+1 ≤ qThen` (two-oracle with flipped
then-value). -/

/-- Generalized prec-selector class: arbitrary step code `cg`
(base result available in its input), else base `yc`, cond `cc`. -/
def precSelGenCode (cc cg yc : OCode) : OCode :=
  .comp (.prec yc cg) (.pair .zero cc)

/-- Zero-query evaluations are oracle-independent (any code,
any fuel): if an evaluation spends no queries, its result is the
same under every oracle. Contrapositive used below: a result that
flips when one oracle index flips spends at least one query. -/
theorem queries_zero_independent : ∀ (F : Nat) (P : OCode) (x : Nat)
    (O : Nat → Bool) (y : Nat),
    OEvalnQ O F P x = some (y, 0) → ∀ O' : Nat → Bool,
      OEvalnQ O' F P x = some (y, 0) := by
  intro F
  induction F with
  | zero =>
    intro P x O y h
    simp [OEvalnQ] at h
  | succ F ihk =>
    intro P
    induction P with
    | zero =>
      intro x O y h O'
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h ⊢
      exact h
    | succ =>
      intro x O y h O'
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h ⊢
      exact h
    | left =>
      intro x O y h O'
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h ⊢
      exact h
    | right =>
      intro x O y h O'
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h ⊢
      exact h
    | query =>
      intro x O y h O'
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h ⊢
    | pair cf cg ihf ihg =>
      intro x O y h O'
      by_cases hx : x ≤ F
      · cases hcf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hcf] at h
        | some p =>
          obtain ⟨u, qu⟩ := p
          cases hcg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hcf, hcg] at h
          | some p2 =>
            obtain ⟨w, qw⟩ := p2
            have hh : OEvalnQ O (F + 1) (.pair cf cg) x
                = some (Nat.pair u w, qu + qw) := by
              simp [OEvalnQ, hx, hcf, hcg]
            rw [hh] at h
            have hq : qu + qw = 0 :=
              congrArg Prod.snd (Option.some.inj h)
            have hqu : qu = 0 := by omega
            have hqw : qw = 0 := by omega
            rw [hqu] at hcf
            rw [hqw] at hcg
            have hyy : y = Nat.pair u w := by
              have := congrArg Prod.fst (Option.some.inj h)
              exact this.symm
            subst hyy
            simp [OEvalnQ, hx, ihf x O u hcf O', ihg x O w hcg O']
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x O y h O'
      by_cases hx : x ≤ F
      · cases hcg : OEvalnQ O (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hcg] at h
        | some p =>
          obtain ⟨u, qu⟩ := p
          cases hcf : OEvalnQ O (F + 1) cf u with
          | none => simp [OEvalnQ, hx, hcg, hcf] at h
          | some p2 =>
            obtain ⟨v, qv⟩ := p2
            have hh : OEvalnQ O (F + 1) (.comp cf cg) x
                = some (v, qu + qv) := by
              simp [OEvalnQ, hx, hcg, hcf]
            rw [hh] at h
            have hq : qu + qv = 0 :=
              congrArg Prod.snd (Option.some.inj h)
            have hqu : qu = 0 := by omega
            have hqv : qv = 0 := by omega
            rw [hqu] at hcg
            rw [hqv] at hcf
            have hyy : y = v := by
              have := congrArg Prod.fst (Option.some.inj h)
              exact this.symm
            rw [hyy]
            have hu : OEvalnQ O' (F + 1) cg x = some (u, 0) :=
              ihg x O u hcg O'
            have hv := ihf u O v hcf O'
            simp [OEvalnQ, hx, hu, hv]
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x O y h O'
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
          Option.map_bind] at h
        cases m with
        | zero =>
          cases hcf : OEvalnQ O (F + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            have hcomp : (base, qb) = (y, 0) := by
              simpa [hcf] using h
            have hqb0 : qb = 0 := (Prod.mk.injEq .. |>.mp hcomp).2
            rw [hqb0] at hcf
            have hf' := ihf a O base hcf O'
            have hh' : OEvalnQ O' (F + 1) (.prec cf cg) (Nat.pair a 0)
                = some (base, 0) := by
              simp [OEvalnQ, hx, hf']
            rw [← (Prod.mk.injEq .. |>.mp hcomp).1]
            exact hh'
        | succ m' =>
          cases hcf : OEvalnQ O (F + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            cases hprec : OEvalnQ O F (.prec cf cg) (Nat.pair a m') with
            | none => simp [hcf, hprec] at h
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              cases hcg : OEvalnQ O (F + 1) cg
                  (Nat.pair a (Nat.pair m' i)) with
              | none => simp [hcf, hprec, hcg] at h
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have hcomp : (z, qb + qi + qz) = (y, 0) := by
                  simpa [hcf, hprec, hcg] using h
                have hq : qb + qi + qz = 0 :=
                  (Prod.mk.injEq .. |>.mp hcomp).2
                have hqb0 : qb = 0 := by omega
                have hqi0 : qi = 0 := by omega
                have hqz0 : qz = 0 := by omega
                rw [hqb0] at hcf
                rw [hqi0] at hprec
                rw [hqz0] at hcg
                have hf' := ihf a O base hcf O'
                have hrec' := ihk (.prec cf cg) (Nat.pair a m') O i hprec O'
                have hg' := ihg (Nat.pair a (Nat.pair m' i)) O z hcg O'
                have hh' : OEvalnQ O' (F + 1) (.prec cf cg)
                    (Nat.pair a (m' + 1)) = some (z, 0) := by
                  simp [OEvalnQ, hx, hf', hrec', hg']
                rw [← (Prod.mk.injEq .. |>.mp hcomp).1]
                exact hh'
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x O y h O'
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
          Option.map_bind] at h
        cases hcf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [hcf] at h
        | some p =>
          obtain ⟨u, qu⟩ := p
          cases u with
          | zero =>
            have hcomp : (m, qu) = (y, 0) := by
              simpa [hcf] using h
            have hq0 : qu = 0 := (Prod.mk.injEq .. |>.mp hcomp).2
            rw [hq0] at hcf
            have hf' := ihf (Nat.pair a m) O 0 hcf O'
            have hh' : OEvalnQ O' (F + 1) (.rfind' cf) (Nat.pair a m)
                = some (m, 0) := by
              simp [OEvalnQ, hx, hf']
            rw [← (Prod.mk.injEq .. |>.mp hcomp).1]
            exact hh'
          | succ u' =>
            cases hrec : OEvalnQ O F (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [hcf, hrec] at h
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have hcomp : (res, qu + qr) = (y, 0) := by
                simpa [hcf, hrec] using h
              have hq : qu + qr = 0 :=
                (Prod.mk.injEq .. |>.mp hcomp).2
              have hqu0 : qu = 0 := by omega
              have hqr0 : qr = 0 := by omega
              rw [hqu0] at hcf
              rw [hqr0] at hrec
              have hf' := ihf (Nat.pair a m) O (u' + 1) hcf O'
              have hrec' := ihk (.rfind' cf) (Nat.pair a (m + 1)) O res hrec O'
              have hh' : OEvalnQ O' (F + 1) (.rfind' cf) (Nat.pair a m)
                  = some (res, 0) := by
                simp [OEvalnQ, hx, hf', hrec']
              rw [← (Prod.mk.injEq .. |>.mp hcomp).1]
              exact hh'
      · simp [OEvalnQ, hx] at h

/-- Factorization of a generalized prec selector on the then path:
total queries are `qcond + 2*qElse + qz` for some step count `qz`,
with the step evaluation (base result in its input) isolated. -/
theorem precSelGen_factor_then {cc yc cg : OCode} {O : Nat → Bool}
    {acode : Nat} {cond y : Circ}
    (hc : ExactAt cc O acode cond) (hy : ExactAt yc O acode y)
    (hsel : ∃ F v q, OEvalnQ O F (precSelGenCode cc cg yc) 0 = some (v, q))
    (hcond : (evalC O (assign acode) cond).1 = true) :
    ∃ (F qz z : Nat),
      OEvalnQ O F (precSelGenCode cc cg yc) 0
        = some (z, (evalC O (assign acode) cond).2.1
          + 2 * (evalC O (assign acode) y).2.1 + qz)
      ∧ OEvalnQ O F cg (Nat.pair 0 (Nat.pair 0
          (if (evalC O (assign acode) y).1 then 1 else 0)))
        = some (z, qz) := by
  obtain ⟨Fw, v0, q0, hwF0⟩ := hsel
  obtain ⟨Fc, hcF0⟩ := hc
  obtain ⟨Fy, hyF0⟩ := hy
  set F := max (max Fw Fc) Fy with hFdef
  have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
  have hcF := OEvalnQ_mono Fc F (by omega) _ 0 O _ hcF0
  have hyF := OEvalnQ_mono Fy F (by omega) _ 0 O _ hyF0
  obtain ⟨u1, v1, qu1, qv1, hpairF, hprecF, hv0eq, hqwhole⟩ :=
    OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
  obtain ⟨u0, u2, qz0, q2, hzF, hccF, hu1, hqu1⟩ :=
    OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
  obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
  have hcc : (u2, q2) = ((if (evalC O (assign acode) cond).1 then 1 else 0),
      (evalC O (assign acode) cond).2.1) :=
    Option.some.inj (hccF.symm.trans hcF)
  obtain ⟨hu2, hq2⟩ := Prod.mk.injEq .. |>.mp hcc
  have hu1' : u1 = Nat.pair 0 1 := by
    rw [hu1, hu0, hu2, hcond]
    simp
  rw [hu1'] at hprecF
  obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hqprec⟩ :=
    OEvalnQ_prec_one_inv O F _ _ 0 _ _ hprecF
  have hqb : qb = (evalC O (assign acode) y).2.1 :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hyF))).2
  have hbase : base = (if (evalC O (assign acode) y).1 then 1 else 0) :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hyF))).1
  obtain ⟨v2, qv2, hcf2, hiv, hqi⟩ :=
    OEvalnQ_prec_zero_inv O (F - 1) _ _ 0 _ _ hrecF
  have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ 0 O _ hcf2
  have h1 : (v2, qv2) = (base, qb) :=
    Option.some.inj (hcf2F.symm.trans hcfF)
  have hqi2 : qi = qb := by
    rw [hqi]
    exact (Prod.mk.injEq .. |>.mp h1).2
  have hi : i = (if (evalC O (assign acode) y).1 then 1 else 0) :=
    hiv.trans ((Prod.mk.injEq .. |>.mp h1).1.trans hbase)
  rw [hi] at hstepF
  refine ⟨F, qz, z', ?_, hstepF⟩
  rw [hwF]
  have hv0 : v0 = z' := hv0eq.trans hz'
  have hqeq : q0 = (evalC O (assign acode) cond).2.1
      + 2 * (evalC O (assign acode) y).2.1 + qz := by omega
  rw [hv0, hqeq]

/-- OBSTRUCTION (arbitrary step): exactness of a generalized prec
selector forces `cond = false` or `2*qElse ≤ qThen`; base-result
reuse inside the step cannot beat the counting (`qz ≥ 0`). -/
theorem precSelGen_exact_imp {cc yc cg : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hy : ExactAt yc O acode y)
    (hw : ExactAt (precSelGenCode cc cg yc) O acode (.iteC cond x y)) :
    (evalC O (assign acode) cond).1 = false
      ∨ 2 * (evalC O (assign acode) y).2.1
        ≤ (evalC O (assign acode) x).2.1 := by
  by_cases hcond : (evalC O (assign acode) cond).1 = true
  · right
    obtain ⟨Fw, hwF0⟩ := hw
    obtain ⟨F, qz, z, hselF, _⟩ :=
      precSelGen_factor_then hc hy ⟨Fw, _, _, hwF0⟩ hcond
    have e1 := OEvalnQ_mono F (max F Fw) (Nat.le_max_left F Fw) _ 0 O _ hselF
    have e2 := OEvalnQ_mono Fw (max F Fw) (Nat.le_max_right F Fw) _ 0 O _ hwF0
    have hqeq : (evalC O (assign acode) cond).2.1
        + 2 * (evalC O (assign acode) y).2.1 + qz
        = (evalC O (assign acode) (.iteC cond x y)).2.1 := by
      have h := Option.some.inj (e1.symm.trans e2)
      exact (Prod.mk.injEq .. |>.mp h).2
    have hqite : (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1
          + (evalC O (assign acode) x).2.1 := by
      simp [evalC_iteC, hcond]
    omega
  · left
    cases h : (evalC O (assign acode) cond).1 with
    | false => rfl
    | true => exact absurd h hcond

/-- OBSTRUCTION, strong two-oracle form: with exactness at two
oracles agreeing on cond/else data but differing in the then
value, the step must spend a genuine query (`qz ≥ 1` by
`queries_zero_independent`), so `2*qElse + 1 ≤ qThen`. -/
theorem precSelGen_exact_imp_strong {cc yc cg : OCode}
    {O₁ O₂ : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hc₁ : ExactAt cc O₁ acode cond) (hc₂ : ExactAt cc O₂ acode cond)
    (hy₁ : ExactAt yc O₁ acode y) (hy₂ : ExactAt yc O₂ acode y)
    (hw₁ : ExactAt (precSelGenCode cc cg yc) O₁ acode (.iteC cond x y))
    (hw₂ : ExactAt (precSelGenCode cc cg yc) O₂ acode (.iteC cond x y))
    (hcond₁ : (evalC O₁ (assign acode) cond).1 = true)
    (hcond₂ : (evalC O₂ (assign acode) cond).1 = true)
    (hqc : (evalC O₁ (assign acode) cond).2.1
      = (evalC O₂ (assign acode) cond).2.1)
    (hqy : (evalC O₁ (assign acode) y).2.1
      = (evalC O₂ (assign acode) y).2.1)
    (hvy : (evalC O₁ (assign acode) y).1 = (evalC O₂ (assign acode) y).1)
    (hvx : (evalC O₁ (assign acode) x).1 ≠ (evalC O₂ (assign acode) x).1) :
    2 * (evalC O₁ (assign acode) y).2.1 + 1
      ≤ (evalC O₁ (assign acode) x).2.1 := by
  obtain ⟨Fw₁, hwF₁0⟩ := hw₁
  obtain ⟨Fw₂, hwF₂0⟩ := hw₂
  obtain ⟨F₁, qz₁, z₁, hsel₁, hcg₁⟩ :=
    precSelGen_factor_then hc₁ hy₁ ⟨Fw₁, _, _, hwF₁0⟩ hcond₁
  obtain ⟨F₂, qz₂, z₂, hsel₂, hcg₂⟩ :=
    precSelGen_factor_then hc₂ hy₂ ⟨Fw₂, _, _, hwF₂0⟩ hcond₂
  have e₁ := OEvalnQ_mono F₁ (max F₁ Fw₁) (Nat.le_max_left F₁ Fw₁) _ 0 O₁ _
    hsel₁
  have e₂ := OEvalnQ_mono Fw₁ (max F₁ Fw₁) (Nat.le_max_right F₁ Fw₁) _ 0 O₁ _
    hwF₁0
  have e₃ := OEvalnQ_mono F₂ (max F₂ Fw₂) (Nat.le_max_left F₂ Fw₂) _ 0 O₂ _
    hsel₂
  have e₄ := OEvalnQ_mono Fw₂ (max F₂ Fw₂) (Nat.le_max_right F₂ Fw₂) _ 0 O₂ _
    hwF₂0
  have hz₁ : z₁ = (if (evalC O₁ (assign acode) x).1 then 1 else 0) := by
    have h := Option.some.inj (e₁.symm.trans e₂)
    have h1 := (Prod.mk.injEq .. |>.mp h).1
    simpa [evalC_iteC, hcond₁] using h1
  have hz₂ : z₂ = (if (evalC O₂ (assign acode) x).1 then 1 else 0) := by
    have h := Option.some.inj (e₃.symm.trans e₄)
    have h1 := (Prod.mk.injEq .. |>.mp h).1
    simpa [evalC_iteC, hcond₂] using h1
  have hzne : z₁ ≠ z₂ := by
    rw [hz₁, hz₂]
    cases hx1 : (evalC O₁ (assign acode) x).1 <;>
      cases hx2 : (evalC O₂ (assign acode) x).1 <;> simp_all
  have hqite₁ : (evalC O₁ (assign acode) (.iteC cond x y)).2.1
      = (evalC O₁ (assign acode) cond).2.1
        + (evalC O₁ (assign acode) x).2.1 := by
    simp [evalC_iteC, hcond₁]
  have hq₁eq : (evalC O₁ (assign acode) cond).2.1
      + 2 * (evalC O₁ (assign acode) y).2.1 + qz₁
      = (evalC O₁ (assign acode) cond).2.1
        + (evalC O₁ (assign acode) x).2.1 := by
    have h := Option.some.inj (e₁.symm.trans e₂)
    have h2 := (Prod.mk.injEq .. |>.mp h).2
    rw [hqite₁] at h2
    exact h2
  have hqz₁ : 1 ≤ qz₁ := by
    by_contra hcon
    push_neg at hcon
    have hqz10 : qz₁ = 0 := by omega
    rw [hqz10] at hcg₁
    have hcg₂' := queries_zero_independent F₁ cg
      (Nat.pair 0 (Nat.pair 0
        (if (evalC O₁ (assign acode) y).1 then 1 else 0))) O₁ z₁ hcg₁ O₂
    rw [show (if (evalC O₂ (assign acode) y).1 then 1 else 0)
        = (if (evalC O₁ (assign acode) y).1 then 1 else 0) by rw [hvy]] at hcg₂
    have hmono := OEvalnQ_mono F₁ (max F₁ F₂) (Nat.le_max_left _ _) _ _ O₂ _
      hcg₂'
    have hmono2 := OEvalnQ_mono F₂ (max F₁ F₂) (Nat.le_max_right _ _) _ _ O₂ _
      hcg₂
    have hzz : z₁ = z₂ :=
      congrArg Prod.fst (Option.some.inj (hmono.symm.trans hmono2))
    exact hzne hzz
  omega

/-- No arbitrary-step prec selector is exact at `leakCirc` under
the true oracle (counting form). -/
theorem precSelGen_not_exactAt_leakCirc {cc yc cg : OCode}
    (hc : ExactAt cc (fun _ => true) 0 (.oracleLeaf 0))
    (hy : ExactAt yc (fun _ => true) 0 (.oracleLeaf 2)) :
    ¬ ExactAt (precSelGenCode cc cg yc) (fun _ => true) 0 leakCirc := by
  intro hw
  have h := precSelGen_exact_imp hc hy hw
  have e0 : (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).1 = true := by
    decide
  have e1 : (evalC (fun _ => true) (assign 0) (.oracleLeaf 2)).2.1 = 1 := by
    decide
  have e2 : (evalC (fun _ => true) (assign 0) (.oracleLeaf 1)).2.1 = 1 := by
    decide
  cases h with
  | inl h => rw [e0] at h; exact Bool.noConfusion h
  | inr h => rw [e1, e2] at h; omega

/-- Counting-permitted but dependence-obstructed: then-branch
`andC (oracleLeaf 1) (oracleLeaf 1)` (qx = 2, vx depends on index
1), else `oracleLeaf 2` (qy = 1): two-oracle exactness would need
`2*1 + 1 ≤ 2`. -/
theorem precSelGen_not_exactAt_dupLeaf {cc yc cg : OCode}
    (hcT : ExactAt cc (fun _ => true) 0 (.oracleLeaf 0))
    (hcU : ExactAt cc (updFun (fun _ => true) 1 false) 0 (.oracleLeaf 0))
    (hyT : ExactAt yc (fun _ => true) 0 (.oracleLeaf 2))
    (hyU : ExactAt yc (updFun (fun _ => true) 1 false) 0 (.oracleLeaf 2)) :
    ¬ (ExactAt (precSelGenCode cc cg yc) (fun _ => true) 0
        (.iteC (.oracleLeaf 0)
          (.andC (.oracleLeaf 1) (.oracleLeaf 1)) (.oracleLeaf 2))
      ∧ ExactAt (precSelGenCode cc cg yc)
        (updFun (fun _ => true) 1 false) 0
        (.iteC (.oracleLeaf 0)
          (.andC (.oracleLeaf 1) (.oracleLeaf 1)) (.oracleLeaf 2))) := by
  rintro ⟨hwT, hwU⟩
  have h := precSelGen_exact_imp_strong hcT hcU hyT hyU hwT hwU
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 : (evalC (fun _ => true) (assign 0) (.oracleLeaf 2)).2.1 = 1 := by
    decide
  have e2 : (evalC (fun _ => true) (assign 0)
      (.andC (.oracleLeaf 1) (.oracleLeaf 1))).2.1 = 2 := by decide
  rw [e1, e2] at h
  omega

/-! ## 17. (loop_bridgecoding_06, Task 2) Rfind-headed selectors: first-round factorization, exact leaf construction, general-branch boundary

Two results:

- `OEvalnQ_rfind_first` (kernel factorization): a successful
  `rfind'` evaluation at `pair a m` factors through its first
  round `rf (pair a m)`, whose queries are paid in the total;
  if the first round returns 0 the search stops there.
- Exact construction for leaf branches (`rfindSelLeaf_exactAt`):
  cond and both branches are oracle leaves. The selector is
  two-stage: a query-free `rfind'` stage computing the branch
  index (0 = else, 1 = then) by rounds on the cond value, then a
  query-remap stage (`.comp .query fIdxCode`, `fIdxCode`
  query-free) querying the branch leaf's index. Total queries 2 =
  lazy count, value exact, at sufficient fuel, every oracle.
  This refutes any blanket "rfind-headed selectors always leak"
  claim: the leak in the prec route came from evaluating branch
  *programs*; here branch values are single queries remapped
  query-freely from the index.

Boundary for general branches: if both branches are arbitrary
circuits, the second stage must run the branch program selected
by the index — a value-conditional on a Nat input. If that stage
is prec-headed, section 16's obstruction applies to it verbatim
(the counting form, with the index in place of the cond flag);
if it is rfind-headed again, the round table must encode
(branch, value) in the stop index and the predicate code must
spend the chosen branch's queries only on its own rounds — the
input-conditional leak for the predicate at the off-branch round
inputs is the same phenomenon one level down, and a general
all-shapes impossibility theorem is NOT claimed here (the
leaf construction shows the shape class is not uniformly
obstructed; the traced prefix invariant for arbitrary
two-stage selectors remains open, narrowed to the stage-2
conditional). -/

/-- First-round factorization for `rfind'`: the predicate at the
starting index is always evaluated, and its queries are paid. -/
theorem OEvalnQ_rfind_first : ∀ (O : Nat → Bool) (F : Nat) (rf : OCode)
    (a m y q : Nat),
    OEvalnQ O F (.rfind' rf) (Nat.pair a m) = some (y, q) →
    ∃ x qx, OEvalnQ O F rf (Nat.pair a m) = some (x, qx)
      ∧ qx ≤ q ∧ (x = 0 → y = m ∧ q = qx) := by
  intro O F
  induction F with
  | zero =>
    intro rf a m y q h
    simp [OEvalnQ] at h
  | succ F ihk =>
    intro rf a m y q h
    by_cases hg : Nat.pair a m ≤ F
    · have hex : ∃ x qx, OEvalnQ O (F + 1) rf (Nat.pair a m)
          = some (x, qx) := by
        cases hrf : OEvalnQ O (F + 1) rf (Nat.pair a m) with
        | none => simp [OEvalnQ, hg, hrf] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          exact ⟨x, qx, rfl⟩
      obtain ⟨x, qx, hrf⟩ := hex
      · by_cases hx0 : x = 0
        · have hh : OEvalnQ O (F + 1) (.rfind' rf) (Nat.pair a m)
              = some (m, qx) := by
            simp [OEvalnQ, hg, hrf, hx0]
          rw [hh] at h
          have hcomp := Prod.mk.injEq .. |>.mp (Option.some.inj h)
          exact ⟨x, qx, hrf, by omega,
            fun _ => ⟨hcomp.1.symm, hcomp.2.symm⟩⟩
        · cases hrec : OEvalnQ O F (.rfind' rf) (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, hg, hrf, hrec, hx0] at h
          | some p3 =>
            obtain ⟨res, qr⟩ := p3
            have hh : OEvalnQ O (F + 1) (.rfind' rf) (Nat.pair a m)
                = some (res, qx + qr) := by
              simp [OEvalnQ, hg, hrf, hrec, hx0]
            rw [hh] at h
            have hcomp := Prod.mk.injEq .. |>.mp (Option.some.inj h)
            exact ⟨x, qx, hrf, by omega,
              fun hx => absurd hx hx0⟩
    · simp [OEvalnQ, hg] at h

/-- `constNat` at arbitrary input (guard-bounded). -/
theorem constNat_eval_at : ∀ (k F x : Nat) (O : Nat → Bool),
    1 ≤ F → x ≤ F - 1 → k ≤ F - 1 →
    OEvalnQ O F (constNat k) x = some (k, 0) := by
  intro k
  induction k with
  | zero =>
    intro F x O hF hx _
    exact OEvalnQ_zero_some O F hF x hx
  | succ k ih =>
    intro F x O hF hx hk
    have h1 := OEvalnQ_comp_some O F hF .succ (constNat k) x k (k + 1) 0 0
      hx (by omega)
      (ih F x O hF hx (by omega))
      (OEvalnQ_succ_some O F hF k (by omega))
    simpa [constNat] using h1

/-- Identity code evaluation (pair of projections). -/
theorem idCode_eval (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) :
    OEvalnQ O F (.pair .left .right) x = some (x, 0) := by
  have h1 := OEvalnQ_pair_some O F hF .left .right x _ _ _ _
    hx (OEvalnQ_left_some O F hF x hx) (OEvalnQ_right_some O F hF x hx)
  simpa [Nat.pair_unpair] using h1

/-- Rfind predicate code: returns the flag component `a` at round
`m = 0` (stop iff `a = 0`), and 0 at round `m = 1` (stop). -/
def rfCode : OCode := .prec (.pair .left .right) .zero

theorem rfCode_eval00 (O : Nat → Bool) (F : Nat) (hF : 3 ≤ F) :
    OEvalnQ O F rfCode (Nat.pair 0 0) = some (0, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  show OEvalnQ O (F' + 1) (.prec (.pair .left .right) .zero)
    (Nat.pair 0 0) = some (0, 0)
  apply OEvalnQ_prec_zero_some O F' _ _ 0 0 0
  · have e : Nat.pair 0 0 = 0 := rfl
    omega
  · exact idCode_eval O _ (by omega) 0 (by omega)

theorem rfCode_eval10 (O : Nat → Bool) (F : Nat) (hF : 3 ≤ F) :
    OEvalnQ O F rfCode (Nat.pair 1 0) = some (1, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  show OEvalnQ O (F' + 1) (.prec (.pair .left .right) .zero)
    (Nat.pair 1 0) = some (1, 0)
  apply OEvalnQ_prec_zero_some O F' _ _ 1 1 0
  · have e : Nat.pair 1 0 = 2 := by decide
    omega
  · exact idCode_eval O _ (by omega) 1 (by omega)

theorem rfCode_eval11 (O : Nat → Bool) (F : Nat) (hF : 4 ≤ F) :
    OEvalnQ O F rfCode (Nat.pair 1 1) = some (0, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
  show OEvalnQ O (F' + 2) (.prec (.pair .left .right) .zero)
    (Nat.pair 1 1) = some (0, 0)
  have e11 : Nat.pair 1 1 = 3 := by decide
  have e10 : Nat.pair 1 0 = 2 := by decide
  have hg1 : Nat.pair 1 1 ≤ F' + 1 := by omega
  have hg0 : Nat.pair 1 0 ≤ F' := by omega
  have hcf : OEvalnQ O (F' + 2) (.pair .left .right) 1 = some (1, 0) :=
    idCode_eval O _ (by omega) 1 (by omega)
  have hprec : OEvalnQ O (F' + 1)
      (.prec (.pair .left .right) .zero) (Nat.pair 1 0) = some (1, 0) :=
    OEvalnQ_prec_zero_some O F' _ _ _ _ _ hg0
      (idCode_eval O _ (by omega) 1 (by omega))
  have hcg : OEvalnQ O (F' + 2) (.zero : OCode)
      (Nat.pair 1 (Nat.pair 0 1)) = some (0, 0) := by
    apply OEvalnQ_zero_some O _ (by omega)
    have e1 : Nat.pair 0 1 = 1 := rfl
    rw [e1]
    have e2 : Nat.pair 1 1 = 3 := by decide
    omega
  have hfin := OEvalnQ_prec_one_some O F' _ _ 1 1 0 1 0 0 0
    hg1 hcf hprec hcg
  simpa [show Nat.pair 0 1 = 1 from rfl] using hfin

/-- Rfind stage: searches from round `cv`, returns index `cv`,
zero queries (predicate query-free). -/
theorem rfind_rfCode_eval (O : Nat → Bool) (F : Nat) (hF : 5 ≤ F)
    (cv : Nat) (hcv : cv ≤ 1) :
    OEvalnQ O F (.rfind' rfCode) (Nat.pair cv 0) = some (cv, 0) := by
  interval_cases cv
  · have hrf := rfCode_eval00 O F (by omega)
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hg : (guard (Nat.pair 0 0 ≤ F') : Option Unit) = some () := by
      simp [show Nat.pair 0 0 ≤ F' by
        have e : Nat.pair 0 0 = 0 := rfl; omega]
    simp only [OEvalnQ, hg, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
      Option.map_bind]
    simp [hrf]
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨F'', rfl⟩ : ∃ F'', F' = F'' + 1 := ⟨F' - 1, by omega⟩
    have hrf1 := rfCode_eval10 O (F'' + 1 + 1) (by omega)
    have hrf2 := rfCode_eval11 O (F'' + 1) (by omega)
    have e10 : Nat.pair 1 0 = 2 := by decide
    have e11 : Nat.pair 1 1 = 3 := by decide
    have hg : (guard (Nat.pair 1 0 ≤ F'' + 1) : Option Unit) = some () := by
      simp [show Nat.pair 1 0 ≤ F'' + 1 by omega]
    have hg2 : (guard (Nat.pair 1 1 ≤ F'') : Option Unit) = some () := by
      simp [show Nat.pair 1 1 ≤ F'' by omega]
    have hrec : OEvalnQ O (F'' + 1) (.rfind' rfCode) (Nat.pair 1 1)
        = some (1, 0) := by
      simp [OEvalnQ, hg2, hrf2]
    simp [OEvalnQ, hg, hrf1, hrec]

/-- Index-to-query-index remap (query-free prec). -/
def fIdxCode (jX jY : Nat) : OCode :=
  .comp (.prec (constNat jY) (constNat jX))
    (.pair .zero (.pair .left .right))

theorem fIdxCode_eval (O : Nat → Bool) (F jX jY idx : Nat)
    (hjX : jX + 2 ≤ F) (hjY : jY + 2 ≤ F)
    (hjX2 : Nat.pair 0 (Nat.pair 0 jY) ≤ F - 1) (hidx : idx ≤ 1) :
    OEvalnQ O F (fIdxCode jX jY) idx
      = some ((if idx = 0 then jY else jX), 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
  have e01 : Nat.pair 0 1 = 1 := rfl
  have e00 : Nat.pair 0 0 = 0 := rfl
  interval_cases idx
  · have hpair : OEvalnQ O (F' + 2) (.pair .zero (.pair .left .right)) 0
        = some (Nat.pair 0 0, 0) := by
      have h1 := OEvalnQ_pair_some O (F' + 2) (by omega) .zero
        (.pair .left .right) 0 _ _ _ _ (by omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
        (idCode_eval O _ (by omega) 0 (by omega))
      simpa using h1
    have hprec : OEvalnQ O (F' + 2) (.prec (constNat jY) (constNat jX))
        (Nat.pair 0 0) = some (jY, 0) :=
      OEvalnQ_prec_zero_some O (F' + 1) _ _ _ _ _
        (by omega)
        (constNat_eval_at jY (F' + 2) 0 O (by omega) (by omega) (by omega))
    show OEvalnQ O (F' + 2) (.comp (.prec (constNat jY) (constNat jX))
      (.pair .zero (.pair .left .right))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ 0 _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp
  · have hpair : OEvalnQ O (F' + 2) (.pair .zero (.pair .left .right)) 1
        = some (Nat.pair 0 1, 0) := by
      have h1 := OEvalnQ_pair_some O (F' + 2) (by omega) .zero
        (.pair .left .right) 1 _ _ _ _ (by omega)
        (OEvalnQ_zero_some O _ (by omega) 1 (by omega))
        (idCode_eval O _ (by omega) 1 (by omega))
      simpa using h1
    have hprec : OEvalnQ O (F' + 2) (.prec (constNat jY) (constNat jX))
        (Nat.pair 0 1) = some (jX, 0) := by
      have hfin := OEvalnQ_prec_one_some O F' (constNat jY) (constNat jX)
        0 jY 0 jY 0 jX 0 (by omega)
        (constNat_eval_at jY (F' + 2) 0 O (by omega) (by omega) (by omega))
        (OEvalnQ_prec_zero_some O F' (constNat jY) (constNat jX) 0 jY 0
          (by omega)
          (constNat_eval_at jY (F' + 1) 0 O (by omega) (by omega) (by omega)))
        (constNat_eval_at jX (F' + 2) (Nat.pair 0 (Nat.pair 0 jY)) O
          (by omega) hjX2 (by omega))
      simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
    show OEvalnQ O (F' + 2) (.comp (.prec (constNat jY) (constNat jX))
      (.pair .zero (.pair .left .right))) 1 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ 1 _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp

/-- Rfind-headed selector for leaf cond/branches (see header). -/
def rfindSelLeaf (c0 c1 c2 : Nat) : OCode :=
  .comp (.comp .query (fIdxCode c1 c2))
    (.comp (.rfind' rfCode)
      (.pair (.comp (.pair .left .right) (.comp .query (constNat c0)))
        .zero))

/-- EXACTNESS (Task 2 construction): the rfind-headed selector is
lazy-exact on leaf cond/branches at sufficient fuel. -/
theorem rfindSelLeaf_exactAt (O : Nat → Bool) (acode c0 c1 c2 : Nat) :
    ExactAt (rfindSelLeaf c0 c1 c2) O acode
      (.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2)) := by
  refine ⟨Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
    + (c0 + c1 + c2 + 10), ?_⟩
  have hF5 : 5 ≤ Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
      + (c0 + c1 + c2 + 10) := by omega
  have hc0le : c0 ≤ Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
      + (c0 + c1 + c2 + 10) - 1 := by omega
  have hc1le : c1 + 2 ≤ Nat.pair 0 (Nat.pair 0 c1)
      + Nat.pair 0 (Nat.pair 0 c2) + (c0 + c1 + c2 + 10) := by omega
  have hc2le : c2 + 2 ≤ Nat.pair 0 (Nat.pair 0 c1)
      + Nat.pair 0 (Nat.pair 0 c2) + (c0 + c1 + c2 + 10) := by omega
  have hcvle : (if O c0 then 1 else 0) ≤ 1 := by
    cases O c0 <;> simp
  have hpaircv : Nat.pair (if O c0 then 1 else 0) 0 ≤ 3 :=
    pair_le_three_of_le_one _ _ hcvle (by omega)
  have hcond : OEvalnQ O
      (Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
        + (c0 + c1 + c2 + 10))
      (.comp (.pair .left .right) (.comp .query (constNat c0))) 0
      = some ((if O c0 then 1 else 0), 1) := by
    have h1 := OEvalnQ_comp_some O _ (by omega)
      (.pair .left .right) (.comp .query (constNat c0)) 0
      (if O c0 then 1 else 0) (if O c0 then 1 else 0) 1 0
      (by omega) (by omega)
      (OEvalnQ_comp_some O _ (by omega) .query (constNat c0) 0 c0 _ 0 1
        (by omega) (by omega)
        (constNat_eval_at c0 _ 0 O (by omega) (by omega) hc0le)
        (OEvalnQ_query_some O _ (by omega) c0 (by omega)))
      (idCode_eval O _ (by omega) _ (by omega))
    simpa using h1
  have hpair : OEvalnQ O
      (Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
        + (c0 + c1 + c2 + 10))
      (.pair (.comp (.pair .left .right) (.comp .query (constNat c0)))
        .zero) 0
      = some (Nat.pair (if O c0 then 1 else 0) 0, 1) := by
    have h1 := OEvalnQ_pair_some O _ (by omega) _ .zero 0 _ _ _ _
      (by omega) hcond (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
    simpa using h1
  have hrfind : OEvalnQ O
      (Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
        + (c0 + c1 + c2 + 10))
      (.comp (.rfind' rfCode)
        (.pair (.comp (.pair .left .right) (.comp .query (constNat c0)))
          .zero)) 0
      = some ((if O c0 then 1 else 0), 1) := by
    have h1 := OEvalnQ_comp_some O _ (by omega) (.rfind' rfCode)
      (.pair (.comp (.pair .left .right) (.comp .query (constNat c0)))
        .zero) 0 _ _ _ _ (by omega) (by omega) hpair
      (rfind_rfCode_eval O _ hF5 _ hcvle)
    simpa using h1
  have hfIdx := fIdxCode_eval O _ c1 c2 (if O c0 then 1 else 0)
    hc1le hc2le (by omega) hcvle
  have hu_le : (if (if O c0 then 1 else 0) = 0 then c2 else c1)
      ≤ Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
        + (c0 + c1 + c2 + 10) - 1 := by
    by_cases h0 : O c0 <;> simp [h0] <;> omega
  have hstage : OEvalnQ O
      (Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
        + (c0 + c1 + c2 + 10))
      (.comp .query (fIdxCode c1 c2)) (if O c0 then 1 else 0)
      = some ((if O (if (if O c0 then 1 else 0) = 0 then c2 else c1)
          then 1 else 0), 1) := by
    have h1 := OEvalnQ_comp_some O _ (by omega) .query (fIdxCode c1 c2)
      (if O c0 then 1 else 0) _ _ 0 1 (by omega) hu_le hfIdx
      (OEvalnQ_query_some O _ (by omega) _ hu_le)
    simpa using h1
  have hwhole := OEvalnQ_comp_some O _ (by omega)
    (.comp .query (fIdxCode c1 c2))
    (.comp (.rfind' rfCode)
      (.pair (.comp (.pair .left .right) (.comp .query (constNat c0)))
        .zero)) 0 _ _ _ _ (by omega) (by omega) hrfind hstage
  show OEvalnQ O _ (.comp (.comp .query (fIdxCode c1 c2))
    (.comp (.rfind' rfCode)
      (.pair (.comp (.pair .left .right) (.comp .query (constNat c0)))
        .zero))) 0 = _
  rw [hwhole]
  simp only [evalC_iteC, evalC]
  by_cases h0 : O c0 <;> by_cases h1 : O c1 <;> by_cases h2 : O c2 <;>
    simp [h0, h1, h2]


/-! ## 18. (loop_bridgecoding_07, Task 1) Two-stage rfind selectors: characterization and prec-stage2 obstruction

Two-stage selector shape (loop_06 leaf construction generalized):
`twoStageRfSel cc rf S = .comp S (.comp (.rfind' rf) (.pair
(.comp idCode cc) .zero))`: cond code `cc` evaluated once (wrapped
in the identity pair code), rfind stage searches from round 0
with flag component `a = condbit`, stage-2 code `S` receives the
stop index. Exactness is characterized pointwise:

- `twoStageRfSel_exact_iff_at`: with `cc` cond-exact and the rfind
  stage returning `(condbit, 0)` (zero queries) at sufficient
  fuel, the selector is lazy-exact at the iteC node iff `S` is
  exact at input `condbit` for the chosen branch. Both directions
  by factorization (comp/pair inv lemmas + monotonicity).
- Corollary (both branches): cond attaining both values (false at
  O₀, true at O₁) upgrades this to `S@0` exact for `y` at O₀ and
  `S@1` exact for `x` at O₁.
- `precStage2_exact_imp` / `precStage2_exact_imp_strong`: if the
  stage-2 code is prec-headed (`.prec byc bcg`, input = index),
  section 16's counting/dependence obstruction applies at stage 2
  verbatim: pointwise `2*qElse ≤ qThen`, two-oracle
  `2*qElse + 1 ≤ qThen` (step bcg spends a genuine query).
  Hypotheses are stated in the theorems (byc exact at input 0 at
  the relevant oracles is the else-exactness input, exactly as
  `yc` exactness in section 16). -/

/-- Exactness of a code at a specific Nat input (stage-2 form). -/
def ExactAtInput (code : OCode) (inp : Nat) (O : Nat → Bool)
    (acode : Nat) (c : Circ) : Prop :=
  ∃ F, OEvalnQ O F code inp
    = some ((if (evalC O (assign acode) c).1 then 1 else 0),
      (evalC O (assign acode) c).2.1)

/-- Two-stage rfind selector: cond code, rfind predicate, stage-2. -/
def twoStageRfSel (cc rf S : OCode) : OCode :=
  .comp S (.comp (.rfind' rf)
    (.pair (.comp (.pair .left .right) cc) .zero))

/-- Characterization (per oracle): the two-stage selector is
lazy-exact at the iteC node iff stage 2 is exact at the stop
index for the chosen branch. -/
theorem twoStageRfSel_exact_iff_at {cc rf S : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond)
    (hrf : ∃ F, OEvalnQ O F (.rfind' rf)
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O (assign acode) cond).1 then 1 else 0), 0)) :
    ExactAt (twoStageRfSel cc rf S) O acode (.iteC cond x y)
      ↔ ExactAtInput S (if (evalC O (assign acode) cond).1 then 1 else 0)
          O acode (if (evalC O (assign acode) cond).1 then x else y) := by
  obtain ⟨Fc, hcF0⟩ := hc
  obtain ⟨Fr, hrFF⟩ := hrf
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  constructor
  · intro hw
    obtain ⟨Fw, hwF0⟩ := hw
    set F := max (max Fw Fc) Fr + 2 with hFdef
    have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
    have hcF := OEvalnQ_mono Fc F (by omega) _ 0 O _ hcF0
    have hrF := OEvalnQ_mono Fr F (by omega) _ _ O _ hrFF
    have hF1 : 1 ≤ F := by omega
    have hFcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
        ≤ F - 1 := by omega
    obtain ⟨u1, v1, qu1, qv1, hinnerF, hSF, hv1eq, hqwhole⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
    obtain ⟨u2, v2, qu2, qv2, hpairF, hrfindF, hv2eq, hqu1⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hinnerF
    obtain ⟨ua, uz, qa, qz, hAF, hzF, hu2eq, hqu2⟩ :=
      OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
    obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
    obtain ⟨u4, v4, qu4, qv4, hccF, hidF, hv4eq, hqu3⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hAF
    have hcc : (u4, qu4) = ((if (evalC O (assign acode) cond).1 then 1 else 0),
        (evalC O (assign acode) cond).2.1) :=
      Option.some.inj (hccF.symm.trans hcF)
    obtain ⟨hu4, hqu4⟩ := Prod.mk.injEq .. |>.mp hcc
    have hidEq : OEvalnQ O F (.pair .left .right) u4 = some (u4, 0) :=
      idCode_eval O F hF1 u4 (by rw [hu4]; omega)
    have hvv : (v4, qv4) = (u4, 0) :=
      Option.some.inj (hidF.symm.trans hidEq)
    obtain ⟨hv4, hqv4⟩ := Prod.mk.injEq .. |>.mp hvv
    have hu2 : u2 = Nat.pair
        (if (evalC O (assign acode) cond).1 then 1 else 0) 0 := by
      rw [hu2eq, hv4eq, hv4, hu4, hu0]
    rw [hu2] at hrfindF
    have hrcomp : (v2, qv2) = ((if (evalC O (assign acode) cond).1 then 1 else 0), 0) :=
      Option.some.inj (hrfindF.symm.trans hrF)
    obtain ⟨hv2, hqv2⟩ := Prod.mk.injEq .. |>.mp hrcomp
    rw [hv2eq, hv2] at hSF
    refine ⟨F, ?_⟩
    have hqite : (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1
          + (evalC O (assign acode)
            (if (evalC O (assign acode) cond).1 then x else y)).2.1 := by
      cases hc0 : (evalC O (assign acode) cond).1 <;>
        simp [evalC_iteC, hc0]
    have hvite : (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
        = (if (evalC O (assign acode)
            (if (evalC O (assign acode) cond).1 then x else y)).1
          then 1 else 0) := by
      cases hc0 : (evalC O (assign acode) cond).1 <;>
        simp [evalC_iteC, hc0]
    have hqS : qv1 = (evalC O (assign acode)
        (if (evalC O (assign acode) cond).1 then x else y)).2.1 := by
      omega
    have hvS : v1 = (if (evalC O (assign acode)
        (if (evalC O (assign acode) cond).1 then x else y)).1
        then 1 else 0) :=
      hv1eq.symm.trans hvite
    rw [hvS, hqS] at hSF
    exact hSF
  · intro hS
    obtain ⟨FS, hSF0⟩ := hS
    refine ⟨max (max FS Fc) Fr + 4, ?_⟩
    have hF1 : 1 ≤ max (max FS Fc) Fr + 4 := by omega
    have hFcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
        ≤ max (max FS Fc) Fr + 4 - 1 := by omega
    have hSF := OEvalnQ_mono FS (max (max FS Fc) Fr + 4) (by omega) _ _ O _
      hSF0
    have hcF := OEvalnQ_mono Fc (max (max FS Fc) Fr + 4) (by omega) _ 0 O _
      hcF0
    have hrF := OEvalnQ_mono Fr (max (max FS Fc) Fr + 4) (by omega) _ _ O _
      hrFF
    have hA : OEvalnQ O (max (max FS Fc) Fr + 4)
        (.comp (.pair .left .right) cc) 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
          (evalC O (assign acode) cond).2.1) := by
      have h1 := OEvalnQ_comp_some O _ (by omega) (.pair .left .right) cc 0
        (if (evalC O (assign acode) cond).1 then 1 else 0)
        (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1 0
        (by omega) hFcv hcF
        (idCode_eval O _ (by omega) _ (by omega))
      simpa using h1
    have hpair : OEvalnQ O (max (max FS Fc) Fr + 4)
        (.pair (.comp (.pair .left .right) cc) .zero) 0
        = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0,
          (evalC O (assign acode) cond).2.1) := by
      have h1 := OEvalnQ_pair_some O _ (by omega) _ .zero 0 _ _ _ _
        (by omega) hA (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      simpa using h1
    have hpaircv : Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0
        ≤ 3 := pair_le_three_of_le_one _ _ hcvle (by omega)
    have hinner : OEvalnQ O (max (max FS Fc) Fr + 4)
        (.comp (.rfind' rf)
          (.pair (.comp (.pair .left .right) cc) .zero)) 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
          (evalC O (assign acode) cond).2.1) := by
      have h1 := OEvalnQ_comp_some O _ (by omega) (.rfind' rf) _ 0
        (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0)
        (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1 0
        (by omega) (by omega) hpair hrF
      simpa using h1
    have hwhole := OEvalnQ_comp_some O _ (by omega) S
      (.comp (.rfind' rf)
        (.pair (.comp (.pair .left .right) cc) .zero)) 0
      (if (evalC O (assign acode) cond).1 then 1 else 0) _ _ _ (by omega)
      (by omega) hinner hSF
    show OEvalnQ O _ (.comp S (.comp (.rfind' rf)
      (.pair (.comp (.pair .left .right) cc) .zero))) 0 = _
    rw [hwhole]
    cases hc0 : (evalC O (assign acode) cond).1 <;>
      simp [evalC_iteC, hc0]

/-- Both-values corollary: cond attaining both values upgrades the
iff to branchwise exactness of stage 2 at the two indices. -/
theorem twoStageRfSel_exact_both {cc rf S : OCode} {acode : Nat}
    {cond x y : Circ} {O₀ O₁ : Nat → Bool}
    (hc₀ : ExactAt cc O₀ acode cond) (hc₁ : ExactAt cc O₁ acode cond)
    (hrf₀ : ∃ F, OEvalnQ O₀ F (.rfind' rf)
      (Nat.pair (if (evalC O₀ (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O₀ (assign acode) cond).1 then 1 else 0), 0))
    (hrf₁ : ∃ F, OEvalnQ O₁ F (.rfind' rf)
      (Nat.pair (if (evalC O₁ (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O₁ (assign acode) cond).1 then 1 else 0), 0))
    (hcond₀ : (evalC O₀ (assign acode) cond).1 = false)
    (hcond₁ : (evalC O₁ (assign acode) cond).1 = true)
    (hw₀ : ExactAt (twoStageRfSel cc rf S) O₀ acode (.iteC cond x y))
    (hw₁ : ExactAt (twoStageRfSel cc rf S) O₁ acode (.iteC cond x y)) :
    ExactAtInput S 0 O₀ acode y ∧ ExactAtInput S 1 O₁ acode x := by
  have h0 := (twoStageRfSel_exact_iff_at hc₀ hrf₀).mp hw₀
  have h1 := (twoStageRfSel_exact_iff_at hc₁ hrf₁).mp hw₁
  simp [hcond₀] at h0
  simp [hcond₁] at h1
  exact ⟨h0, h1⟩

/-- Prec-headed stage 2, counting form: exactness forces
`2*qElse ≤ qThen` (section 16 applies at stage 2). -/
theorem precStage2_exact_imp {cc rf byc bcg : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond)
    (hrf : ∃ F, OEvalnQ O F (.rfind' rf)
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O (assign acode) cond).1 then 1 else 0), 0))
    (hbyc : ExactAtInput byc 0 O acode y)
    (hw : ExactAt (twoStageRfSel cc rf (.prec byc bcg)) O acode
      (.iteC cond x y))
    (hcond : (evalC O (assign acode) cond).1 = true) :
    2 * (evalC O (assign acode) y).2.1
      ≤ (evalC O (assign acode) x).2.1 := by
  have hS1 := (twoStageRfSel_exact_iff_at hc hrf).mp hw
  simp [hcond] at hS1
  obtain ⟨F₁, hF₁⟩ := hS1
  obtain ⟨Fb, hFb⟩ := hbyc
  set F := max F₁ Fb with hFdef
  have hSF1 := OEvalnQ_mono F₁ F (by omega) _ 1 O _ hF₁
  have hFbF := OEvalnQ_mono Fb F (by omega) _ 0 O _ hFb
  obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, _hstepF, hz', hq⟩ :=
    OEvalnQ_prec_one_inv O F byc bcg 0 _ _ hSF1
  have hqb : qb = (evalC O (assign acode) y).2.1 :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hFbF))).2
  have hbase : base = (if (evalC O (assign acode) y).1 then 1 else 0) :=
    (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hFbF))).1
  obtain ⟨v2, qv2, hcf2, _, hqi⟩ :=
    OEvalnQ_prec_zero_inv O (F - 1) byc bcg 0 _ _ hrecF
  have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ 0 O _ hcf2
  have hqi2 : qi = qb := by
    have h1 : (v2, qv2) = (base, qb) :=
      Option.some.inj (hcf2F.symm.trans hcfF)
    rw [hqi]
    exact (Prod.mk.injEq .. |>.mp h1).2
  omega

/-- Prec-headed stage 2, strong two-oracle form. -/
theorem precStage2_exact_imp_strong {cc rf byc bcg : OCode}
    {O₁ O₂ : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hc₁ : ExactAt cc O₁ acode cond) (hc₂ : ExactAt cc O₂ acode cond)
    (hrf₁ : ∃ F, OEvalnQ O₁ F (.rfind' rf)
      (Nat.pair (if (evalC O₁ (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O₁ (assign acode) cond).1 then 1 else 0), 0))
    (hrf₂ : ∃ F, OEvalnQ O₂ F (.rfind' rf)
      (Nat.pair (if (evalC O₂ (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O₂ (assign acode) cond).1 then 1 else 0), 0))
    (hbyc₁ : ExactAtInput byc 0 O₁ acode y)
    (hbyc₂ : ExactAtInput byc 0 O₂ acode y)
    (hw₁ : ExactAt (twoStageRfSel cc rf (.prec byc bcg)) O₁ acode
      (.iteC cond x y))
    (hw₂ : ExactAt (twoStageRfSel cc rf (.prec byc bcg)) O₂ acode
      (.iteC cond x y))
    (hcond₁ : (evalC O₁ (assign acode) cond).1 = true)
    (hcond₂ : (evalC O₂ (assign acode) cond).1 = true)
    (hqc : (evalC O₁ (assign acode) cond).2.1
      = (evalC O₂ (assign acode) cond).2.1)
    (hqy : (evalC O₁ (assign acode) y).2.1
      = (evalC O₂ (assign acode) y).2.1)
    (hvy : (evalC O₁ (assign acode) y).1 = (evalC O₂ (assign acode) y).1)
    (hvx : (evalC O₁ (assign acode) x).1 ≠ (evalC O₂ (assign acode) x).1) :
    2 * (evalC O₁ (assign acode) y).2.1 + 1
      ≤ (evalC O₁ (assign acode) x).2.1 := by
  -- factor S@1 at both oracles via prec_one_inv
  have hfac : ∀ (O' : Nat → Bool) (hc' : ExactAt cc O' acode cond)
      (hrf' : ∃ F, OEvalnQ O' F (.rfind' rf)
        (Nat.pair (if (evalC O' (assign acode) cond).1 then 1 else 0) 0)
        = some ((if (evalC O' (assign acode) cond).1 then 1 else 0), 0))
      (hbyc' : ExactAtInput byc 0 O' acode y)
      (hw' : ExactAt (twoStageRfSel cc rf (.prec byc bcg)) O' acode
        (.iteC cond x y))
      (hcond' : (evalC O' (assign acode) cond).1 = true),
      ∃ (F qz : Nat),
        OEvalnQ O' F bcg (Nat.pair 0 (Nat.pair 0
          (if (evalC O' (assign acode) y).1 then 1 else 0)))
          = some ((if (evalC O' (assign acode) x).1 then 1 else 0), qz)
        ∧ (evalC O' (assign acode) cond).2.1
          + 2 * (evalC O' (assign acode) y).2.1 + qz
          = (evalC O' (assign acode) cond).2.1
            + (evalC O' (assign acode) x).2.1 := by
    intro O' hc' hrf' hbyc' hw' hcond'
    have hS1 := (twoStageRfSel_exact_iff_at hc' hrf').mp hw'
    simp [hcond'] at hS1
    obtain ⟨F₁, hF₁⟩ := hS1
    obtain ⟨Fb, hFb⟩ := hbyc'
    set F := max F₁ Fb with hFdef
    have hSF1 := OEvalnQ_mono F₁ F (by omega) _ 1 O' _ hF₁
    have hFbF := OEvalnQ_mono Fb F (by omega) _ 0 O' _ hFb
    obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hq⟩ :=
      OEvalnQ_prec_one_inv O' F byc bcg 0 _ _ hSF1
    have hqb : qb = (evalC O' (assign acode) y).2.1 :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hFbF))).2
    have hbase : base
        = (if (evalC O' (assign acode) y).1 then 1 else 0) :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hFbF))).1
    obtain ⟨v2, qv2, hcf2, hiv, hqi⟩ :=
      OEvalnQ_prec_zero_inv O' (F - 1) byc bcg 0 _ _ hrecF
    have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ 0 O' _ hcf2
    have h1 : (v2, qv2) = (base, qb) :=
      Option.some.inj (hcf2F.symm.trans hcfF)
    have hqi2 : qi = qb := by
      rw [hqi]
      exact (Prod.mk.injEq .. |>.mp h1).2
    have hi : i = (if (evalC O' (assign acode) y).1 then 1 else 0) :=
      hiv.trans ((Prod.mk.injEq .. |>.mp h1).1.trans hbase)
    rw [hi] at hstepF
    have hz'2 : z' = (if (evalC O' (assign acode) x).1 then 1 else 0) :=
      hz'.symm
    refine ⟨F, qz, ?_, ?_⟩
    · rw [hz'2] at hstepF
      exact hstepF
    · omega
  obtain ⟨F₁, qz₁, hcg₁, hq₁⟩ := hfac O₁ hc₁ hrf₁ hbyc₁ hw₁ hcond₁
  obtain ⟨F₂, qz₂, hcg₂, hq₂⟩ := hfac O₂ hc₂ hrf₂ hbyc₂ hw₂ hcond₂
  have hvybit : (if (evalC O₁ (assign acode) y).1 then 1 else 0)
      = (if (evalC O₂ (assign acode) y).1 then 1 else 0) := by rw [hvy]
  have hvxbit : (if (evalC O₁ (assign acode) x).1 then 1 else 0)
      ≠ (if (evalC O₂ (assign acode) x).1 then 1 else 0) := by
    cases hx1 : (evalC O₁ (assign acode) x).1 <;>
      cases hx2 : (evalC O₂ (assign acode) x).1 <;> simp_all
  have hqz₁ : 1 ≤ qz₁ := by
    by_contra hcon
    push_neg at hcon
    have hqz10 : qz₁ = 0 := by omega
    rw [hqz10] at hcg₁
    have hcg₂' := queries_zero_independent F₁ bcg
      (Nat.pair 0 (Nat.pair 0
        (if (evalC O₁ (assign acode) y).1 then 1 else 0))) O₁
      (if (evalC O₁ (assign acode) x).1 then 1 else 0) hcg₁ O₂
    rw [hvybit] at hcg₂'
    have hmono := OEvalnQ_mono F₁ (max F₁ F₂) (Nat.le_max_left _ _) _ _ O₂ _
      hcg₂'
    have hmono2 := OEvalnQ_mono F₂ (max F₁ F₂) (Nat.le_max_right _ _) _ _ O₂ _
      hcg₂
    have hzz : (if (evalC O₁ (assign acode) x).1 then 1 else 0)
        = (if (evalC O₂ (assign acode) x).1 then 1 else 0) :=
      congrArg Prod.fst (Option.some.inj (hmono.symm.trans hmono2))
    exact hvxbit hzz
  omega

/-! ## 19. (loop_bridgecoding_07, Task 2) Conditional execution and the routing counterexample

Conditional execution of ONE arbitrary program by a flag is
possible (prec with query-free base): `condExecCode` runs `P` at
input 0 iff the flag code returns 1, spending exactly the flag
queries plus `P`'s queries on the taken arm and only the flag
queries on the untaken arm (kernel, `condExec_eval_true/false`).
Choice between TWO costly programs is the prec-headed stage-2
obstruction of section 18.

The naive input-conditional leak lemma ("any code whose result
at input pair 0 0 depends on oracle index j spends a query at
input pair 1 0") is FALSE: `routeP` below (query-free routing
code into a prec with query-free base) spends 1 query (at index
2) at input `pair 0 0` with result depending on index 2, and 0
queries at input `pair 1 0` (kernel,
`condRoute_counterexample`). Hence a general traced-prefix
obstruction for arbitrary codings cannot be based on that naive
lemma; it would need per-index traced counts through the
routing/prec factorization. No such general theorem is claimed. -/

/-- Conditional execution: run `P` at 0 iff flag evaluates to 1. -/
def condExecCode (P flag : OCode) : OCode :=
  .comp (.prec .zero (.comp P .zero)) (.pair .zero flag)

theorem condExec_eval_true {P flag : OCode} {O : Nat → Bool}
    {v qp qf F : Nat} (hF : 4 ≤ F)
    (hP : OEvalnQ O F P 0 = some (v, qp))
    (hflag : OEvalnQ O F flag 0 = some (1, qf)) :
    OEvalnQ O F (condExecCode P flag) 0 = some (v, qf + qp) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
  have e01 : Nat.pair 0 1 = 1 := rfl
  have e00 : Nat.pair 0 0 = 0 := rfl
  have epair00 : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl
  have hpair : OEvalnQ O (F' + 2) (.pair .zero flag) 0
      = some (Nat.pair 0 1, 0 + qf) :=
    OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega)) hflag
  have hprec : OEvalnQ O (F' + 2) (.prec .zero (.comp P .zero))
      (Nat.pair 0 1) = some (v, 0 + 0 + qp) := by
    have hstep : OEvalnQ O (F' + 2) (.comp P .zero)
        (Nat.pair 0 (Nat.pair 0 0)) = some (v, qp) := by
      have h1 : OEvalnQ O (F' + 2) (.comp P .zero)
          (Nat.pair 0 (Nat.pair 0 0)) = some (v, 0 + qp) :=
        OEvalnQ_comp_some O (F' + 2) (by omega) P .zero
          (Nat.pair 0 (Nat.pair 0 0)) 0 v 0 qp (by omega) (by omega)
          (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hP
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O F' .zero (.comp P .zero)
      0 0 0 0 0 v qp (by omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (OEvalnQ_prec_zero_some O F' .zero (.comp P .zero) 0 0 0 (by omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))) hstep
    simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
  have hwhole := OEvalnQ_comp_some O _ (by omega) _ _ 0 _ _ _ _
    (by omega) (by omega) hpair hprec
  simpa [condExecCode] using hwhole

theorem condExec_eval_false {P flag : OCode} {O : Nat → Bool}
    {qf F : Nat} (hF : 4 ≤ F)
    (hflag : OEvalnQ O F flag 0 = some (0, qf)) :
    OEvalnQ O F (condExecCode P flag) 0 = some (0, qf) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := rfl
  have hpair : OEvalnQ O (F' + 1) (.pair .zero flag) 0
      = some (Nat.pair 0 0, 0 + qf) :=
    OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega)) hflag
  have hprec : OEvalnQ O (F' + 1) (.prec .zero (.comp P .zero))
      (Nat.pair 0 0) = some (0, 0) :=
    OEvalnQ_prec_zero_some O F' _ _ 0 0 0 (by omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
  have hwhole := OEvalnQ_comp_some O _ (by omega) _ _ 0 _ _ _ _
    (by omega) (by omega) hpair hprec
  simpa [condExecCode] using hwhole

/-- Query-free routing code for the counterexample: maps
`pair 0 0` to `pair 0 1` and `pair 1 0` to `pair 0 0`. -/
def routeCode : OCode :=
  .comp (.prec (constNat 1) .zero) (.pair .zero .left)

theorem routeCode_eval00 (O : Nat → Bool) (F : Nat) (hF : 4 ≤ F) :
    OEvalnQ O F routeCode (Nat.pair 0 0) = some (1, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := rfl
  have hpair : OEvalnQ O (F' + 1) (.pair .zero .left) (Nat.pair 0 0)
      = some (Nat.pair 0 0, 0) := by
    have h1 : OEvalnQ O (F' + 1) (.pair .zero .left) (Nat.pair 0 0)
        = some (Nat.pair 0 ((Nat.pair 0 0).unpair.1), 0 + 0) :=
      OEvalnQ_pair_some O (F' + 1) (by omega) .zero .left (Nat.pair 0 0) 0
        ((Nat.pair 0 0).unpair.1) 0 0 (by omega)
        (OEvalnQ_zero_some O _ (by omega) _ (by omega))
        (OEvalnQ_left_some O _ (by omega) _ (by omega))
    simpa [Nat.unpair_pair] using h1
  have hprec : OEvalnQ O (F' + 1) (.prec (constNat 1) .zero)
      (Nat.pair 0 0) = some (1, 0) :=
    OEvalnQ_prec_zero_some O F' _ _ 0 1 0 (by omega)
      (constNat_eval_at 1 (F' + 1) 0 O (by omega) (by omega) (by omega))
  have hwhole := OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) hpair hprec
  simpa [routeCode] using hwhole

theorem routeCode_eval10 (O : Nat → Bool) (F : Nat) (hF : 4 ≤ F) :
    OEvalnQ O F routeCode (Nat.pair 1 0) = some (0, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
  have e01 : Nat.pair 0 1 = 1 := rfl
  have e10 : Nat.pair 1 0 = 2 := by decide
  have e00 : Nat.pair 0 0 = 0 := rfl
  have epair01 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
  have hpair : OEvalnQ O (F' + 2) (.pair .zero .left) (Nat.pair 1 0)
      = some (Nat.pair 0 1, 0) := by
    have h1 : OEvalnQ O (F' + 2) (.pair .zero .left) (Nat.pair 1 0)
        = some (Nat.pair 0 ((Nat.pair 1 0).unpair.1), 0 + 0) :=
      OEvalnQ_pair_some O (F' + 2) (by omega) .zero .left (Nat.pair 1 0) 0
        ((Nat.pair 1 0).unpair.1) 0 0 (by omega)
        (OEvalnQ_zero_some O _ (by omega) _ (by omega))
        (OEvalnQ_left_some O _ (by omega) _ (by omega))
    simpa [Nat.unpair_pair] using h1
  have hprec : OEvalnQ O (F' + 2) (.prec (constNat 1) .zero)
      (Nat.pair 0 1) = some (0, 0) := by
    have hfin := OEvalnQ_prec_one_some O F' (constNat 1) .zero
      0 1 0 1 0 0 0 (by omega)
      (constNat_eval_at 1 (F' + 2) 0 O (by omega) (by omega) (by omega))
      (OEvalnQ_prec_zero_some O F' (constNat 1) .zero 0 1 0 (by omega)
        (constNat_eval_at 1 (F' + 1) 0 O (by omega) (by omega) (by omega)))
      (OEvalnQ_zero_some O _ (by omega) _ (by omega))
    simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
  have hwhole := OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) hpair hprec
  simpa [routeCode] using hwhole

/-- Routing counterexample program: at input `pair 0 0` it spends
one query (at index 2, result depends on it); at input
`pair 1 0` it spends zero queries. -/
def routeP : OCode :=
  .comp (.prec .zero (.comp .query (constNat 2))) routeCode

theorem routeP_pair00 (O : Nat → Bool) (F : Nat) (hF : 6 ≤ F) :
    OEvalnQ O F routeP (Nat.pair 0 0)
      = some ((if O 2 then 1 else 0), 1) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
  have e01 : Nat.pair 0 1 = 1 := rfl
  have e00 : Nat.pair 0 0 = 0 := rfl
  have epair00 : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl
  have hprec : OEvalnQ O (F' + 2)
      (.prec .zero (.comp .query (constNat 2))) 1
      = some ((if O 2 then 1 else 0), 1) := by
    have hstep : OEvalnQ O (F' + 2)
        (.comp .query (constNat 2)) (Nat.pair 0 (Nat.pair 0 0))
        = some ((if O 2 then 1 else 0), 1) := by
      have h1 : OEvalnQ O (F' + 2) (.comp .query (constNat 2))
          (Nat.pair 0 (Nat.pair 0 0)) = some ((if O 2 then 1 else 0), 0 + 1) :=
        OEvalnQ_comp_some O (F' + 2) (by omega) .query (constNat 2)
          (Nat.pair 0 (Nat.pair 0 0)) 2 (if O 2 then 1 else 0) 0 1
          (by omega) (by omega)
          (constNat_eval_at 2 (F' + 2) (Nat.pair 0 (Nat.pair 0 0)) O
            (by omega) (by omega) (by omega))
          (OEvalnQ_query_some O _ (by omega) 2 (by omega))
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O F' .zero
      (.comp .query (constNat 2)) 0 0 0 0 0 (if O 2 then 1 else 0) 1
      (by omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (OEvalnQ_prec_zero_some O F' .zero (.comp .query (constNat 2)) 0 0 0
        (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega))) hstep
    have e : Nat.pair 0 1 = 1 := rfl
    rw [e] at hfin
    simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
  have hwhole := OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) (routeCode_eval00 O (F' + 2) (by omega)) hprec
  simpa [routeP] using hwhole

theorem routeP_pair10 (O : Nat → Bool) (F : Nat) (hF : 6 ≤ F) :
    OEvalnQ O F routeP (Nat.pair 1 0) = some (0, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := rfl
  have e10 : Nat.pair 1 0 = 2 := by decide
  have hprec : OEvalnQ O (F' + 1)
      (.prec .zero (.comp .query (constNat 2))) 0 = some (0, 0) :=
    OEvalnQ_prec_zero_some O F' _ _ 0 0 0 (by omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
  have hwhole := OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) (routeCode_eval10 O (F' + 1) (by omega)) hprec
  simpa [routeP] using hwhole

/-- The naive input-conditional leak lemma is FALSE (see header):
`routeP` depends on oracle index 2 at input `pair 0 0` (result
flips with `O 2`, one query spent) and spends zero queries at
input `pair 1 0`. -/
theorem condRoute_counterexample :
    (∀ (O : Nat → Bool) (F : Nat), 6 ≤ F →
      OEvalnQ O F routeP (Nat.pair 0 0)
        = some ((if O 2 then 1 else 0), 1))
    ∧ (∀ (O : Nat → Bool) (F : Nat), 6 ≤ F →
      OEvalnQ O F routeP (Nat.pair 1 0) = some (0, 0)) :=
  ⟨fun O F hF => routeP_pair00 O F hF,
   fun O F hF => routeP_pair10 O F hF⟩


/-! ## 20. (loop_bridgecoding_08, Task 1) Routed coding class: exactness characterization

Routed selector (generalizing loop_07 `routeP`): the cond value
is computed once, routed query-freely to a prec input
`pair (A cv) (m' cv)`, and the prec arms are an arbitrary base
code `B0` and step code `B1`:
`routedSelCode cc route B0 B1 = .comp (.prec B0 B1) (.comp route
(.pair .zero cc))`, with route function `A m' : Nat -> Nat`
satisfying `m' k <= 1` for `k <= 1` (hypothesis `hm'`; routing to
higher prec levels is a different, level-dependent class not
covered here). `RoutedArmExact` states the per-arm exactness
conditions; `routedSel_exact_iff_at` proves routed exactness at
an oracle is equivalent to them, by factorization. The
traced-prefix content: the route output depends only on the cond
value (hypothesis form: for every oracle the route result is
`pair (A cv) (m' cv)` with 0 queries), never on unchosen-branch
answers; unchosen-branch queries are avoided exactly when the
routed arm that runs on the taken path is the chosen branch's
code with the lazy count (the `m' cv = 0` arm, one base
evaluation) or, on the prec-step arm, when the doubled base
count is absorbed by the step equation `2*qb + qz ==qChosen`.
`routedSel_route_independent` records the route-function
independence statement. -/

/-- Routed selector code: prec over (B0, B1) fed by a routed
cond evaluation. -/
def routedSelCode (cc route B0 B1 : OCode) : OCode :=
  .comp (.prec B0 B1) (.comp route (.pair .zero cc))

/-- Per-arm exactness conditions for a routed selector. -/
def RoutedArmExact (A m' : Nat → Nat) (B0 B1 : OCode) (O : Nat → Bool)
    (acode : Nat) (cond x y : Circ) : Prop :=
  ((evalC O (assign acode) cond).1 = false →
    (m' 0 = 0 ∧ ExactAtInput B0 (A 0) O acode y)
    ∨ (m' 0 = 1 ∧ ∃ (F qb i qz : Nat),
        OEvalnQ O F B0 (A 0) = some (i, qb)
        ∧ OEvalnQ O F B1 (Nat.pair (A 0) (Nat.pair 0 i))
          = some ((if (evalC O (assign acode) y).1 then 1 else 0), qz)
        ∧ 2 * qb + qz = (evalC O (assign acode) y).2.1))
  ∧ ((evalC O (assign acode) cond).1 = true →
    (m' 1 = 1 ∧ ∃ (F qb i qz : Nat),
        OEvalnQ O F B0 (A 1) = some (i, qb)
        ∧ OEvalnQ O F B1 (Nat.pair (A 1) (Nat.pair 0 i))
          = some ((if (evalC O (assign acode) x).1 then 1 else 0), qz)
        ∧ 2 * qb + qz = (evalC O (assign acode) x).2.1)
    ∨ (m' 1 = 0 ∧ ExactAtInput B0 (A 1) O acode x))

/-- Routed exactness characterization (per oracle). -/
theorem routedSel_exact_iff_at {cc route B0 B1 : OCode} {A m' : Nat → Nat}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hm' : ∀ k : Nat, k ≤ 1 → m' k ≤ 1)
    (hc : ExactAt cc O acode cond)
    (hroute : ∃ F, OEvalnQ O F route
      (Nat.pair 0 (if (evalC O (assign acode) cond).1 then 1 else 0))
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)), 0)) :
    ExactAt (routedSelCode cc route B0 B1) O acode (.iteC cond x y)
      ↔ RoutedArmExact A m' B0 B1 O acode cond x y := by
  obtain ⟨Fc, hcF0⟩ := hc
  obtain ⟨Fr, hrFF⟩ := hroute
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  constructor
  · intro hw
    obtain ⟨Fw, hwF0⟩ := hw
    set F := max (max Fw Fc) Fr + 2 with hFdef
    have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
    have hcF := OEvalnQ_mono Fc F (by omega) _ 0 O _ hcF0
    have hrF := OEvalnQ_mono Fr F (by omega) _ _ O _ hrFF
    have hF1 : 1 ≤ F := by omega
    have hFcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
        ≤ F - 1 := by omega
    obtain ⟨u1, v1, qu1, qv1, hrouteCompF, hprecF, hv1eq, hqwhole⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
    obtain ⟨u2, v2, qu2, qv2, hpairF, hrouteF, hv2eq, hqu1⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hrouteCompF
    obtain ⟨u0, u3, q0, q3, hzF, hccF, hu2eq, hqu2⟩ :=
      OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
    obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
    have hcc : (u3, q3) = ((if (evalC O (assign acode) cond).1 then 1 else 0),
        (evalC O (assign acode) cond).2.1) :=
      Option.some.inj (hccF.symm.trans hcF)
    obtain ⟨hu3, hq3⟩ := Prod.mk.injEq .. |>.mp hcc
    have hrouteComp : (v2, qv2) = (Nat.pair
        (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)), 0) := by
      have hu2' : u2 = Nat.pair 0
          (if (evalC O (assign acode) cond).1 then 1 else 0) := by
        rw [hu2eq, hu0, hu3]
      rw [hu2'] at hrouteF
      exact Option.some.inj (hrouteF.symm.trans hrF)
    obtain ⟨hv2, hqv2⟩ := Prod.mk.injEq .. |>.mp hrouteComp
    have hu1 : u1 = Nat.pair
        (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)) := by
      rw [hv2eq, hv2]
    rw [hu1] at hprecF
    have hqite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
        (evalC O (assign acode) (.iteC cond x y)).2.1
          = (evalC O (assign acode) cond).2.1
            + (if hv then (evalC O (assign acode) x).2.1
              else (evalC O (assign acode) y).2.1) := by
      intro hv hvv
      cases hv <;> simp [evalC_iteC, hvv]
    have hvite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
        (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
          = (if (evalC O (assign acode)
              (if hv then x else y)).1 then 1 else 0) := by
      intro hv hvv
      cases hv <;> simp [evalC_iteC, hvv]
    have hqtot : (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1 + qv1 := by
      omega
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · -- cond true: chosen = x, cv = 1
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc0]
      have hm1le : m' 1 ≤ 1 := hm' 1 (by norm_num)
      have hqv1val : v1 = (if (evalC O (assign acode) x).1 then 1 else 0) := by
        have h2 := hvite true hc0
        simp at h2
        exact hv1eq.symm.trans h2
      constructor
      · intro h
        simp [hc0] at h
      · intro _
        by_cases hm0 : m' 1 = 0
        · rw [hcv, hm0] at hprecF
          obtain ⟨vB, qB, hB0F, hvB, hqB⟩ :=
            OEvalnQ_prec_zero_inv O F B0 B1 (A 1) _ _ hprecF
          refine Or.inr ⟨hm0, F, ?_⟩
          have hvB2 : vB = (if (evalC O (assign acode) x).1 then 1 else 0) :=
            hvB.symm.trans hqv1val
          have hq1 : qv1 = (evalC O (assign acode) x).2.1 := by
            have hqi := hqite true hc0
            simp at hqi
            omega
          have hqB2 : qB = (evalC O (assign acode) x).2.1 := by omega
          rw [hvB2, hqB2] at hB0F
          exact hB0F
        · have hm1 : m' 1 = 1 := by omega
          rw [hcv, hm1] at hprecF
          obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hqprec⟩ :=
            OEvalnQ_prec_one_inv O F B0 B1 (A 1) _ _ hprecF
          obtain ⟨v2', qv2', hcf2, hiv, hqi⟩ :=
            OEvalnQ_prec_zero_inv O (F - 1) B0 B1 (A 1) _ _ hrecF
          have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ _ O _ hcf2
          have hqi2 : qi = qb := by
            have h1p : (v2', qv2') = (base, qb) :=
              Option.some.inj (hcf2F.symm.trans hcfF)
            rw [hqi]
            exact (Prod.mk.injEq .. |>.mp h1p).2
          have hz'2 : z' = (if (evalC O (assign acode) x).1 then 1 else 0) := by
            have h1 : v1 = (if (evalC O (assign acode) x).1 then 1 else 0) :=
              hqv1val
            rw [hz'] at h1
            exact h1
          refine Or.inl ⟨hm1, F, qb, base, qz, hcfF, ?_, ?_⟩
          · have hi : i = base := by
              have h1p : (v2', qv2') = (base, qb) :=
                Option.some.inj (hcf2F.symm.trans hcfF)
              exact hiv.trans ((Prod.mk.injEq .. |>.mp h1p).1)
            rw [hz'2, hi] at hstepF
            exact hstepF
          · have hqi' := hqite true hc0
            simp at hqi'
            omega
    · -- cond false: chosen = y, cv = 0
      have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc0f]
      have hm0le : m' 0 ≤ 1 := hm' 0 (by norm_num)
      have hqv1val : v1 = (if (evalC O (assign acode) y).1 then 1 else 0) := by
        have h2 := hvite false hc0f
        simp at h2
        exact hv1eq.symm.trans h2
      constructor
      · intro _
        by_cases hm0 : m' 0 = 0
        · rw [hcv, hm0] at hprecF
          obtain ⟨vB, qB, hB0F, hvB, hqB⟩ :=
            OEvalnQ_prec_zero_inv O F B0 B1 (A 0) _ _ hprecF
          refine Or.inl ⟨hm0, F, ?_⟩
          have hvB2 : vB = (if (evalC O (assign acode) y).1 then 1 else 0) :=
            hvB.symm.trans hqv1val
          have hq1 : qv1 = (evalC O (assign acode) y).2.1 := by
            have hqi := hqite false hc0f
            simp at hqi
            omega
          have hqB2 : qB = (evalC O (assign acode) y).2.1 := by omega
          rw [hvB2, hqB2] at hB0F
          exact hB0F
        · have hm1 : m' 0 = 1 := by omega
          rw [hcv, hm1] at hprecF
          obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hqprec⟩ :=
            OEvalnQ_prec_one_inv O F B0 B1 (A 0) _ _ hprecF
          obtain ⟨v2', qv2', hcf2, hiv, hqi⟩ :=
            OEvalnQ_prec_zero_inv O (F - 1) B0 B1 (A 0) _ _ hrecF
          have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ _ O _ hcf2
          have hqi2 : qi = qb := by
            have h1p : (v2', qv2') = (base, qb) :=
              Option.some.inj (hcf2F.symm.trans hcfF)
            rw [hqi]
            exact (Prod.mk.injEq .. |>.mp h1p).2
          have hz'2 : z' = (if (evalC O (assign acode) y).1 then 1 else 0) := by
            have h1 : v1 = (if (evalC O (assign acode) y).1 then 1 else 0) :=
              hqv1val
            rw [hz'] at h1
            exact h1
          refine Or.inr ⟨hm1, F, qb, base, qz, hcfF, ?_, ?_⟩
          · have hi : i = base := by
              have h1p : (v2', qv2') = (base, qb) :=
                Option.some.inj (hcf2F.symm.trans hcfF)
              exact hiv.trans ((Prod.mk.injEq .. |>.mp h1p).1)
            rw [hz'2, hi] at hstepF
            exact hstepF
          · have hqi' := hqite false hc0f
            simp at hqi'
            omega
      · intro h
        simp [hc0f] at h
  · intro hArm
    obtain ⟨Fbig_test, _⟩ : True ∧ True := ⟨trivial, trivial⟩
    -- assemble at fuel Fbig (defined below via refine)
    have hpairAll : ∀ Fbig : Nat, max Fc Fr ≤ Fbig → 4 ≤ Fbig →
        OEvalnQ O Fbig (.pair .zero cc) 0
          = some (Nat.pair 0
              (if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1)
        ∧ OEvalnQ O Fbig (.comp route (.pair .zero cc)) 0
          = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
              (m' (if (evalC O (assign acode) cond).1 then 1 else 0)),
            (evalC O (assign acode) cond).2.1) := by
      intro Fbig hFbig hFbig4
      have hcF := OEvalnQ_mono Fc Fbig (by omega) _ 0 O _ hcF0
      have hrF := OEvalnQ_mono Fr Fbig (by omega) _ _ O _ hrFF
      have hpaircv : Nat.pair 0
          (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 3 :=
        pair_le_three_of_le_one 0 _ (by norm_num) hcvle
      have hpair : OEvalnQ O Fbig (.pair .zero cc) 0
          = some (Nat.pair 0
              (if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1) := by
        have h1 := OEvalnQ_pair_some O Fbig (by omega) .zero cc 0 _ _ _ _
          (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega)) hcF
        simpa using h1
      refine ⟨hpair, ?_⟩
      have h1 := OEvalnQ_comp_some O Fbig (by omega) route
        (.pair .zero cc) 0 _ _ _ _ (by omega) (by omega) hpair hrF
      simpa using h1
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc0]
      have hArm1 := hArm.2 hc0
      cases hArm1 with
      | inl hfact =>
        obtain ⟨hm1, Fb, qb, i, qz, hB0F, hB1F, hqeq⟩ := hfact
        set Fbig := Nat.pair (A 0) (m' 0) + Nat.pair (A 1) (m' 1)
          + (max (max Fb Fc) Fr) + 4 with hFbigdef
        obtain ⟨hpair, hrouteComp⟩ := hpairAll Fbig (by omega) (by omega)
        refine ⟨Fbig, ?_⟩
        have hB0F' := OEvalnQ_mono Fb Fbig (by omega) _ _ O _ hB0F
        have hB1F' := OEvalnQ_mono Fb Fbig (by omega) _ _ O _ hB1F
        have e0lt1 : Nat.pair (A 1) 0 ≤ Nat.pair (A 1) (m' 1) := by
          rw [hm1]
          exact le_of_lt (Nat.pair_lt_pair_right _ (by norm_num))
        have hprec : OEvalnQ O Fbig (.prec B0 B1)
            (Nat.pair (A 1) 1)
            = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              qb + qb + qz) := by
          have h1 := OEvalnQ_prec_one_some O (Fbig - 2) B0 B1 (A 1)
            i qb i qb (if (evalC O (assign acode) x).1 then 1 else 0) qz
            (by
              have e : Nat.pair (A 1) 1 = Nat.pair (A 1) (m' 1) := by
                rw [hm1]
              omega)
            hB0F'
            (OEvalnQ_prec_zero_some O (Fbig - 2) B0 B1 (A 1) i qb
              (by omega)
              (OEvalnQ_mono Fb (Fbig - 1) (by omega) _ _ O _ hB0F))
            hB1F'
          have hF'eq : Fbig - 2 + 2 = Fbig := by omega
          rw [hF'eq] at h1
          simpa using h1
        have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
            (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
            = Nat.pair (A 1) (m' 1) := by rw [hcv]
        have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
          (.comp route (.pair .zero cc)) 0 _ _ _ _ (by omega) (by omega)
          hrouteComp (by
            rw [show Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
                (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
                = Nat.pair (A 1) 1 by simp [hc0, hm1]]
            exact hprec)
        show OEvalnQ O Fbig (.comp (.prec B0 B1)
          (.comp route (.pair .zero cc))) 0 = _
        rw [hwhole]
        simp [evalC_iteC, hc0, hqeq]
        omega
      | inr hzero =>
        obtain ⟨hm0, FB, hBF⟩ := hzero
        set Fbig := Nat.pair (A 0) (m' 0) + Nat.pair (A 1) (m' 1)
          + (max (max FB Fc) Fr) + 4 with hFbigdef
        obtain ⟨hpair, hrouteComp⟩ := hpairAll Fbig (by omega) (by omega)
        refine ⟨Fbig, ?_⟩
        have hBF' := OEvalnQ_mono FB Fbig (by omega) _ _ O _ hBF
        have hprec : OEvalnQ O Fbig (.prec B0 B1) (Nat.pair (A 1) 0)
            = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              (evalC O (assign acode) x).2.1) :=
          OEvalnQ_prec_zero_some O (Fbig - 1) B0 B1 (A 1) _ _ (by
            have e : Nat.pair (A 1) 0 = Nat.pair (A 1) (m' 1) := by
              rw [hm0]
            omega)
            (OEvalnQ_mono FB Fbig (by omega) _ _ O _ hBF)
        have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
            (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
            = Nat.pair (A 1) (m' 1) := by rw [hcv]
        have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
          (.comp route (.pair .zero cc)) 0 _ _ _ _ (by omega) (by omega)
          hrouteComp (by
            rw [show Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
                (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
                = Nat.pair (A 1) 0 by simp [hc0, hm0]]
            exact hprec)
        show OEvalnQ O Fbig (.comp (.prec B0 B1)
          (.comp route (.pair .zero cc))) 0 = _
        rw [hwhole]
        simp [evalC_iteC, hc0]
    · have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc0f]
      have hArm0 := hArm.1 hc0f
      cases hArm0 with
      | inl hzero =>
        obtain ⟨hm0, FB, hBF⟩ := hzero
        set Fbig := Nat.pair (A 0) (m' 0) + Nat.pair (A 1) (m' 1)
          + (max (max FB Fc) Fr) + 4 with hFbigdef
        obtain ⟨hpair, hrouteComp⟩ := hpairAll Fbig (by omega) (by omega)
        refine ⟨Fbig, ?_⟩
        have hBF' := OEvalnQ_mono FB Fbig (by omega) _ _ O _ hBF
        have hprec : OEvalnQ O Fbig (.prec B0 B1) (Nat.pair (A 0) 0)
            = some ((if (evalC O (assign acode) y).1 then 1 else 0),
              (evalC O (assign acode) y).2.1) :=
          OEvalnQ_prec_zero_some O (Fbig - 1) B0 B1 (A 0) _ _ (by
            have e : Nat.pair (A 0) 0 = Nat.pair (A 0) (m' 0) := by
              rw [hm0]
            omega)
            (OEvalnQ_mono FB Fbig (by omega) _ _ O _ hBF)
        have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
            (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
            = Nat.pair (A 0) (m' 0) := by rw [hcv]
        have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
          (.comp route (.pair .zero cc)) 0 _ _ _ _ (by omega) (by omega)
          hrouteComp (by
            rw [show Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
                (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
                = Nat.pair (A 0) 0 by simp [hc0f, hm0]]
            exact hprec)
        show OEvalnQ O Fbig (.comp (.prec B0 B1)
          (.comp route (.pair .zero cc))) 0 = _
        rw [hwhole]
        simp [evalC_iteC, hc0f]
      | inr hfact =>
        obtain ⟨hm1, Fb, qb, i, qz, hB0F, hB1F, hqeq⟩ := hfact
        set Fbig := Nat.pair (A 0) (m' 0) + Nat.pair (A 1) (m' 1)
          + (max (max Fb Fc) Fr) + 4 with hFbigdef
        obtain ⟨hpair, hrouteComp⟩ := hpairAll Fbig (by omega) (by omega)
        refine ⟨Fbig, ?_⟩
        have hB0F' := OEvalnQ_mono Fb Fbig (by omega) _ _ O _ hB0F
        have hB1F' := OEvalnQ_mono Fb Fbig (by omega) _ _ O _ hB1F
        have e0lt0 : Nat.pair (A 0) 0 ≤ Nat.pair (A 0) (m' 0) := by
          rw [hm1]
          exact le_of_lt (Nat.pair_lt_pair_right _ (by norm_num))
        have hprec : OEvalnQ O Fbig (.prec B0 B1)
            (Nat.pair (A 0) 1)
            = some ((if (evalC O (assign acode) y).1 then 1 else 0),
              qb + qb + qz) := by
          have h1 := OEvalnQ_prec_one_some O (Fbig - 2) B0 B1 (A 0)
            i qb i qb (if (evalC O (assign acode) y).1 then 1 else 0) qz
            (by
              have e : Nat.pair (A 0) 1 = Nat.pair (A 0) (m' 0) := by
                rw [hm1]
              omega)
            hB0F'
            (OEvalnQ_prec_zero_some O (Fbig - 2) B0 B1 (A 0) i qb (by omega)
              (OEvalnQ_mono Fb (Fbig - 1) (by omega) _ _ O _ hB0F))
            hB1F'
          have hF'eq : Fbig - 2 + 2 = Fbig := by omega
          rw [hF'eq] at h1
          simpa using h1
        have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
            (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
            = Nat.pair (A 0) (m' 0) := by rw [hcv]
        have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
          (.comp route (.pair .zero cc)) 0 _ _ _ _ (by omega) (by omega)
          hrouteComp (by
            rw [show Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
                (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
                = Nat.pair (A 0) 1 by simp [hc0f, hm1]]
            exact hprec)
        show OEvalnQ O Fbig (.comp (.prec B0 B1)
          (.comp route (.pair .zero cc))) 0 = _
        rw [hwhole]
        simp [evalC_iteC, hc0f, hqeq]
        omega

/-- Route independence (traced-prefix condition on the route
function): equal cond values give equal route results, at zero
queries, whatever the unchosen branch answers are. -/
theorem routedSel_route_independent {route : OCode} {A m' : Nat → Nat}
    {O₁ O₂ : Nat → Bool} {acode : Nat} {cond : Circ}
    (hroute : ∀ O : Nat → Bool, ∃ F, OEvalnQ O F route
      (Nat.pair 0 (if (evalC O (assign acode) cond).1 then 1 else 0))
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)), 0))
    (hcv : (if (evalC O₁ (assign acode) cond).1 then 1 else 0)
      = (if (evalC O₂ (assign acode) cond).1 then 1 else 0)) :
    ∃ (F₁ F₂ : Nat),
      OEvalnQ O₁ F₁ route
          (Nat.pair 0 (if (evalC O₁ (assign acode) cond).1 then 1 else 0))
        = some (Nat.pair (A (if (evalC O₁ (assign acode) cond).1 then 1 else 0))
          (m' (if (evalC O₁ (assign acode) cond).1 then 1 else 0)), 0)
      ∧ OEvalnQ O₂ F₂ route
          (Nat.pair 0 (if (evalC O₂ (assign acode) cond).1 then 1 else 0))
        = some (Nat.pair (A (if (evalC O₁ (assign acode) cond).1 then 1 else 0))
          (m' (if (evalC O₁ (assign acode) cond).1 then 1 else 0)), 0) := by
  obtain ⟨F₁, h₁⟩ := hroute O₁
  obtain ⟨F₂, h₂⟩ := hroute O₂
  refine ⟨F₁, F₂, h₁, ?_⟩
  have hrr : (Nat.pair (A (if (evalC O₂ (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O₂ (assign acode) cond).1 then 1 else 0)), 0)
      = (Nat.pair (A (if (evalC O₁ (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O₁ (assign acode) cond).1 then 1 else 0)), 0) := by
    rw [hcv]
  rw [← hrr]
  exact h₂

/-! ## 21. (loop_bridgecoding_08, Task 2) Full rfind assembly: two-stage with progL prec stage-2 is lazy-exact iff leakZeroAt

Stage-2 code `precSelProgL acode x y`: prec selector with
else-base `progL acode y` and step `.comp (progL acode x) .zero`
(loop_07 precSelGen shape with progL subcodes), fed the stop
index by the pair wrapper. Pointwise at the stop indices:

- `precSelProgL_eval00`: exact at input 0 for `y` iff
  `leakZeroAt y` (prec zero arm = progL y at 0; progL_exact_iff).
- `precSelProgL_eval11`: exact at input 1 for `x` iff
  `leakZeroAt x ∧ lazyQ y = 0` (prec one arm: progL y paid twice
  (base + recursion), progL x once via zero-reset step; counting
  + loop_04 characterization).

Assembled (`twoStageFull_exact_iff_leakZeroAt`): with cond code
`progL acode cond` (exact at the oracle) and an index-stage rfind
returning `(condbit, 0)`, the full two-stage selector is
lazy-exact at the iteC node iff `leakZeroAt` of the whole iteC
circuit — i.e. the progL pointwise characterization (loop_04)
transported through the rfind index stage with NO additional
leak beyond progL's own. -/

/-- Prec-headed progL stage-2 selector on a stop index. -/
def precSelProgL (acode : Nat) (x y : Circ) : OCode :=
  .comp (.prec (progL acode y) (.comp (progL acode x) .zero))
    (.pair .zero (.pair .left .right))

theorem precSelProgL_eval00 (acode : Nat) (x y : Circ) (O : Nat → Bool) :
    ExactAtInput (precSelProgL acode x y) 0 O acode y
      ↔ leakZeroAt O (assign acode) y := by
  constructor
  · intro hS00
    obtain ⟨F, hF⟩ := hS00
    have hF1 : 1 ≤ F := by
      by_contra hcon
      push_neg at hcon
      have hF0 : F = 0 := by omega
      rw [hF0] at hF
      simp [OEvalnQ] at hF
    obtain ⟨u1, v1, qu1, qv1, hpairF, hprecF, hv1eq, hqwhole⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hF
    obtain ⟨u0, u2, q0, q2, hzF, hidF, hu1eq, hqu1⟩ :=
      OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
    obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
    have hidEq : OEvalnQ O F (.pair .left .right) 0 = some (0, 0) :=
      idCode_eval O F hF1 0 (by omega)
    have hcomp : (u2, q2) = (0, 0) :=
      Option.some.inj (hidF.symm.trans hidEq)
    obtain ⟨hu2, hq2⟩ := Prod.mk.injEq .. |>.mp hcomp
    have hu1 : u1 = Nat.pair 0 0 := by
      rw [hu1eq, hu0, hu2]
    rw [hu1] at hprecF
    obtain ⟨vB, qB, hB0F, hvB, hqB⟩ :=
      OEvalnQ_prec_zero_inv O F _ _ 0 _ _ hprecF
    have hprogL : ∃ F', OEvalnQ O F' (progL acode y) 0
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) y).2.1) := by
      refine ⟨F, ?_⟩
      have hval : vB = (if (evalC O (assign acode) y).1 then 1 else 0) :=
        (hv1eq.trans hvB).symm
      have hqq : qB = (evalC O (assign acode) y).2.1 := by omega
      rw [hval, hqq] at hB0F
      exact hB0F
    exact (progL_exact_iff_leakZeroAt y O acode).mp hprogL
  · intro hz
    obtain ⟨Fp, hFp⟩ := (progL_exact_iff_leakZeroAt y O acode).mpr hz
    refine ⟨max Fp 4 + 1, ?_⟩
    have hFp' := OEvalnQ_mono Fp (max Fp 4 + 1) (by omega) _ 0 O _ hFp
    have e00 : Nat.pair 0 0 = 0 := rfl
    have hpair : OEvalnQ O (max Fp 4 + 1) (.pair .zero (.pair .left .right)) 0
        = some (Nat.pair 0 0, 0) := by
      have h1 := OEvalnQ_pair_some O (max Fp 4 + 1) (by omega) .zero
        (.pair .left .right) 0 _ _ _ _ (by omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
        (idCode_eval O _ (by omega) 0 (by omega))
      simpa using h1
    have hprec : OEvalnQ O (max Fp 4 + 1)
        (.prec (progL acode y) (.comp (progL acode x) .zero))
        (Nat.pair 0 0)
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) y).2.1) :=
      OEvalnQ_prec_zero_some O (max Fp 4) _ _ 0 _ _ (by omega) hFp'
    have hwhole := OEvalnQ_comp_some O (max Fp 4 + 1) (by omega) _ _ 0 _ _ _ _
      (by omega) (by omega) hpair hprec
    simpa [precSelProgL] using hwhole

theorem precSelProgL_eval11 (acode : Nat) (x y : Circ) (O : Nat → Bool) :
    ExactAtInput (precSelProgL acode x y) 1 O acode x
      ↔ leakZeroAt O (assign acode) x ∧ lazyQ O (assign acode) y = 0 := by
  constructor
  · intro hS11
    obtain ⟨F0, hF0⟩ := hS11
    have hF01 : 1 ≤ F0 := by
      by_contra hcon
      push_neg at hcon
      have hF00 : F0 = 0 := by omega
      rw [hF00] at hF0
      simp [OEvalnQ] at hF0
    obtain ⟨Fx, hFx⟩ := progL_correct x O acode
    obtain ⟨Fy, hFy⟩ := progL_correct y O acode
    set F := max (max F0 Fx) Fy + 1 with hFdef
    have hF := OEvalnQ_mono F0 F (by omega) _ 1 O _ hF0
    have hFxF := OEvalnQ_mono Fx F (by omega) _ 0 O _ hFx
    have hFyF := OEvalnQ_mono Fy F (by omega) _ 0 O _ hFy
    have hFyF1 := OEvalnQ_mono Fy (F - 1) (by omega) _ 0 O _ hFy
    obtain ⟨u1, v1, qu1, qv1, hpairF, hprecF, hv1eq, hqwhole⟩ :=
      OEvalnQ_comp_inv O F _ _ 1 _ _ hF
    obtain ⟨u0, u2, q0, q2, hzF, hidF, hu1eq, hqu1⟩ :=
      OEvalnQ_pair_inv O F _ _ 1 _ _ hpairF
    obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 1 _ _ hzF
    have hidEq : OEvalnQ O F (.pair .left .right) 1 = some (1, 0) :=
      idCode_eval O F (by omega) 1 (by omega)
    have hcomp : (u2, q2) = (1, 0) :=
      Option.some.inj (hidF.symm.trans hidEq)
    obtain ⟨hu2, hq2⟩ := Prod.mk.injEq .. |>.mp hcomp
    have hu1 : u1 = Nat.pair 0 1 := by
      rw [hu1eq, hu0, hu2]
    rw [hu1] at hprecF
    obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hqprec⟩ :=
      OEvalnQ_prec_one_inv O F _ _ 0 _ _ hprecF
    have hqb : qb = lazyQ O (assign acode) y :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hFyF))).2
    have hbase : base = (if (evalC O (assign acode) y).1 then 1 else 0) :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hcfF.symm.trans hFyF))).1
    obtain ⟨v2, qv2, hcf2, hiv, hqi⟩ :=
      OEvalnQ_prec_zero_inv O (F - 1) _ _ 0 _ _ hrecF
    have hcf2F := OEvalnQ_mono (F - 1) F (by omega) _ 0 O _ hcf2
    have h1p : (v2, qv2) = (base, qb) :=
      Option.some.inj (hcf2F.symm.trans hcfF)
    have hqi2 : qi = qb := by
      rw [hqi]
      exact (Prod.mk.injEq .. |>.mp h1p).2
    obtain ⟨u3, v3, qz0, qx2, hzstep, hstep2, _, hqz⟩ :=
      OEvalnQ_comp_inv O F _ _ _ _ _ hstepF
    obtain ⟨hu3, hqz0⟩ := OEvalnQ_zero_inv O F _ _ _ hzstep
    rw [hu3] at hstep2
    have hqx2 : qx2 = lazyQ O (assign acode) x :=
      (Prod.mk.injEq .. |>.mp (Option.some.inj (hstep2.symm.trans hFxF))).2
    have htot : qv1 = qb + qi + qz := hqprec
    have hchar := lazyQ_eq_evalC_add_leak x O (assign acode)
    have hqy0 : lazyQ O (assign acode) y = 0 := by omega
    have hleakx : leakQ O (assign acode) x = 0 := by omega
    exact ⟨(leakQ_eq_zero_iff x O (assign acode)).mp hleakx, hqy0⟩
  · intro hz
    obtain ⟨Fx, hFx⟩ := (progL_exact_iff_leakZeroAt x O acode).mpr hz.1
    obtain ⟨Fy, hFy⟩ := progL_correct y O acode
    rw [hz.2] at hFy
    refine ⟨max Fx Fy + 4, ?_⟩
    have hFxF := OEvalnQ_mono Fx (max Fx Fy + 4) (by omega) _ 0 O _ hFx
    have hFyF := OEvalnQ_mono Fy (max Fx Fy + 4) (by omega) _ 0 O _ hFy
    have hFyF1 := OEvalnQ_mono Fy (max Fx Fy + 3) (by omega) _ 0 O _ hFy
    have e00 : Nat.pair 0 0 = 0 := rfl
    have e01 : Nat.pair 0 1 = 1 := rfl
    have hpair : OEvalnQ O (max Fx Fy + 4)
        (.pair .zero (.pair .left .right)) 1
        = some (Nat.pair 0 1, 0) := by
      have h1 := OEvalnQ_pair_some O (max Fx Fy + 4) (by omega) .zero
        (.pair .left .right) 1 _ _ _ _ (by omega)
        (OEvalnQ_zero_some O _ (by omega) 1 (by omega))
        (idCode_eval O _ (by omega) 1 (by omega))
      simpa using h1
    have hprec : OEvalnQ O (max Fx Fy + 4)
        (.prec (progL acode y) (.comp (progL acode x) .zero))
        (Nat.pair 0 1)
        = some ((if (evalC O (assign acode) x).1 then 1 else 0),
          (evalC O (assign acode) x).2.1) := by
      have hpairx : Nat.pair 0 (Nat.pair 0
            (if (evalC O (assign acode) y).1 then 1 else 0)) ≤ 3 := by
        by_cases hy : (evalC O (assign acode) y).1 <;> simp [hy] <;> decide
      have hstep : OEvalnQ O (max Fx Fy + 4)
          (.comp (progL acode x) .zero)
          (Nat.pair 0 (Nat.pair 0
            (if (evalC O (assign acode) y).1 then 1 else 0)))
          = some ((if (evalC O (assign acode) x).1 then 1 else 0),
            (evalC O (assign acode) x).2.1) := by
        have h1 := OEvalnQ_comp_some O (max Fx Fy + 4) (by omega)
          (progL acode x) .zero
          (Nat.pair 0 (Nat.pair 0
            (if (evalC O (assign acode) y).1 then 1 else 0))) 0
          (if (evalC O (assign acode) x).1 then 1 else 0) 0
          (evalC O (assign acode) x).2.1
          (by omega) (by omega)
          (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hFxF
        simpa using h1
      have hfin := OEvalnQ_prec_one_some O (max Fx Fy + 2)
        (progL acode y) (.comp (progL acode x) .zero)
        0 (if (evalC O (assign acode) y).1 then 1 else 0) 0
        (if (evalC O (assign acode) y).1 then 1 else 0) 0
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (evalC O (assign acode) x).2.1
        (by omega) hFyF
        (OEvalnQ_prec_zero_some O (max Fx Fy + 2) _ _ 0 _ _ (by omega) hFyF1)
        hstep
      have hF'eq : max Fx Fy + 2 + 2 = max Fx Fy + 4 := by omega
      rw [hF'eq] at hfin
      simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
    have hwhole := OEvalnQ_comp_some O (max Fx Fy + 4) (by omega)
      (.prec (progL acode y) (.comp (progL acode x) .zero))
      (.pair .zero (.pair .left .right)) 1 (Nat.pair 0 1) _ _ _
      (by omega) (by omega) hpair hprec
    simpa [precSelProgL] using hwhole

/-- FULL ASSEMBLY: the two-stage selector with progL cond code,
index rfind and progL prec stage-2 is lazy-exact at the iteC node
iff the pointwise leak condition of the whole node holds. -/
theorem twoStageFull_exact_iff_leakZeroAt {rf : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt (progL acode cond) O acode cond)
    (hrf : ∃ F, OEvalnQ O F (.rfind' rf)
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0)
      = some ((if (evalC O (assign acode) cond).1 then 1 else 0), 0)) :
    ExactAt (twoStageRfSel (progL acode cond) rf (precSelProgL acode x y))
        O acode (.iteC cond x y)
      ↔ leakZeroAt O (assign acode) (.iteC cond x y) := by
  have hcondleak : leakZeroAt O (assign acode) cond :=
    (progL_exact_iff_leakZeroAt cond O acode).mp hc
  rw [twoStageRfSel_exact_iff_at hc hrf]
  by_cases hc0 : (evalC O (assign acode) cond).1 = true
  · simp [leakZeroAt, hc0] at ⊢
    rw [precSelProgL_eval11]
    constructor
    · intro h
      exact ⟨hcondleak, h.1, h.2⟩
    · intro h
      exact ⟨h.2.1, h.2.2⟩
  · have hc0f : (evalC O (assign acode) cond).1 = false := by
      cases h : (evalC O (assign acode) cond).1 with
      | false => rfl
      | true => exact absurd h hc0
    simp [leakZeroAt, hc0f] at ⊢
    rw [precSelProgL_eval00]
    constructor
    · intro h
      exact ⟨hcondleak, h⟩
    · intro h
      exact h.2


/-! ## 22. (loop_bridgecoding_09, Task 1) Traced-prefix invariant for arbitrary codings, and an exotic exact selector refuting the unconditional leak implication

Arbitrary coding functions `code : Nat -> Circ -> OCode` (oracle-
independent by type: the code does not depend on `O`; no
compositionality is assumed):

- `CodingValuePreserving code`: at every `(O, acode, c)` some fuel
  gives the evalC value bit (some query count `q`).
- `HasLazyTrace code` (loop_05): successful evaluations are
  unchanged by oracle changes agreeing on `traceC` of the circuit.
- `CodingExact code`: `ExactAt` at every `(O, acode, c)`
  (value bit and lazy evalC query count).

Traced-prefix invariant (the part that IS general):
`HasLazyTrace_exactAt_iteC` says an exact coding evaluation at an
`iteC` node is preserved under any oracle agreeing on
`traceC cond ++ traceC chosen` (`traceC_iteC_split`): only the
cond trace and the taken-branch trace can matter; no hypothesis
on the unchosen branch is needed. The query count then splits as
cond-traced plus chosen-branch-traced (the exact count in
`ExactAt` under the changed oracle is still the lazy count).

The leak implication is NOT general (exotic refutation): the
`choiceCode X Y` below evaluates, at input 1, `X @ 0` and nothing
of `Y`; at input 0, `Y @ 0` and nothing of `X`. Construction:
`yChoiceCode Y` runs `Y` iff its input is 0 (prec with query-free
base `.zero`, flag `1 - inp` from query-free `notProg`);
`pickCode X` at input `pair r flag` returns `r` (0 queries) if
`flag = 0` and `X @ 0` if `flag = 1` (prec whose base is the
identity code, step = `.comp X .zero`); `choiceCode` pairs the
`yChoice` result with the input flag and picks. Hence
`lazySelCode cc X Y = .comp (choiceCode X Y) cc` is lazy-exact at
an `iteC` node whenever the three subcodes are exact at the same
point (`lazySelCode_exact`), with NO leak condition on the
unchosen branch. Counterexample (`lazySel_exact_not_imp_leakZeroAt`):
leaf cond/branches under the all-true oracle with `progL` leaf
subcodes: exact, but `leakZeroAt` of the node is false
(`lazyQ y = 1` on the then path). So exactness of an arbitrary
(value-preserving, oracle-independent) coding at `iteC` does NOT
force the `progL` leakZeroAt condition; the obstruction is
specific to the prec/eager/routed mechanisms (sections 14, 16,
18, 20). -/

/-- Two evaluations of the same code/input agree on value and
query count (fuel independence at common fuel). -/
theorem OEvalnQ_some_unique {O : Nat → Bool} {F₁ F₂ : Nat} {code : OCode}
    {x z₁ q₁ z₂ q₂ : Nat}
    (h₁ : OEvalnQ O F₁ code x = some (z₁, q₁))
    (h₂ : OEvalnQ O F₂ code x = some (z₂, q₂)) : z₁ = z₂ ∧ q₁ = q₂ := by
  have h₁m := OEvalnQ_mono F₁ (max F₁ F₂) (Nat.le_max_left F₁ F₂) code x O
    (z₁, q₁) h₁
  have h₂m := OEvalnQ_mono F₂ (max F₁ F₂) (Nat.le_max_right F₁ F₂) code x O
    (z₂, q₂) h₂
  have h := Option.some.inj (h₁m.symm.trans h₂m)
  exact Prod.mk.injEq .. |>.mp h

/-- Trace split at an `iteC` node: cond trace plus taken-branch
trace (definitional). -/
theorem traceC_iteC_split (O a : Nat → Bool) (cond x y : Circ) :
    traceC O a (.iteC cond x y)
      = traceC O a cond
        ++ (if (evalC O a cond).1 then traceC O a x else traceC O a y) :=
  rfl

/-- Value-preservation for an arbitrary coding function (at
sufficient fuel, some query count). -/
def CodingValuePreserving (code : Nat → Circ → OCode) : Prop :=
  ∀ (O : Nat → Bool) (acode : Nat) (c : Circ), ∃ F z q,
    OEvalnQ O F (code acode c) 0
      = some (z, q) ∧ z = (if (evalC O (assign acode) c).1 then 1 else 0)

/-- Traced-prefix invariant for arbitrary codings: a lazy-traced
exact coding evaluation at an `iteC` node is preserved by any
oracle agreeing on the cond trace plus chosen-branch trace. -/
theorem HasLazyTrace_exactAt_iteC {code : Nat → Circ → OCode}
    (hcode : HasLazyTrace code) {O O' : Nat → Bool} {acode : Nat}
    {cond x y : Circ}
    (hex : ExactAt (code acode (.iteC cond x y)) O acode (.iteC cond x y))
    (hO' : ∀ k ∈ traceC O (assign acode) (.iteC cond x y), O' k = O k) :
    ExactAt (code acode (.iteC cond x y)) O' acode (.iteC cond x y) := by
  obtain ⟨F, hF⟩ := hex
  have hev := (evalC_trace_eq_of_agreeTrace (.iteC cond x y) O (assign acode)
    O' (assign acode) hO' (fun k _ => rfl)).1
  refine ⟨F, ?_⟩
  rw [hcode (.iteC cond x y) O O' acode F _ _ hF hO']
  rw [hev]

/-- Y-half choice: at input 0 runs `Y @ 0`; at input 1 returns
`(0, 0)` without evaluating `Y` (prec with query-free base). -/
def yChoiceCode (Y : OCode) : OCode :=
  .comp (.prec .zero (.comp Y .zero)) (.pair .zero notProg)

theorem yChoiceCode_eval0 {Y : OCode} {O : Nat → Bool} {vy qy : Nat}
    (hY : ∃ F, OEvalnQ O F Y 0 = some (vy, qy)) :
    ∃ F, OEvalnQ O F (yChoiceCode Y) 0 = some (vy, qy) := by
  obtain ⟨Fy, hFy⟩ := hY
  refine ⟨Fy + 10, ?_⟩
  have hYF := OEvalnQ_mono Fy (Fy + 10) (by omega) Y 0 O (vy, qy) hFy
  have hpair : OEvalnQ O (Fy + 10) (.pair .zero notProg) 0
      = some (Nat.pair 0 1, 0) := by
    have h1 := OEvalnQ_pair_some O (Fy + 10) (by omega) .zero notProg 0 0
      (1 - 0) 0 0 (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (notProg_eval O (Fy + 10) 0 (by omega) (by omega))
    simpa using h1
  have hprec : OEvalnQ O (Fy + 10) (.prec .zero (.comp Y .zero))
      (Nat.pair 0 1) = some (vy, 0 + 0 + qy) := by
    have hstep : OEvalnQ O (Fy + 10) (.comp Y .zero)
        (Nat.pair 0 (Nat.pair 0 0)) = some (vy, qy) := by
      have h1 := OEvalnQ_comp_some O (Fy + 10) (by omega) Y .zero
        (Nat.pair 0 (Nat.pair 0 0)) 0 vy 0 qy
        (by have e : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl; omega)
        (by omega) (OEvalnQ_zero_some O _ (by omega) _ (by
          have e : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl; omega)) hYF
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O (Fy + 8) .zero (.comp Y .zero)
      0 0 0 0 0 vy qy
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (OEvalnQ_prec_zero_some O (Fy + 8) .zero (.comp Y .zero) 0 0 0
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))) hstep
    exact hfin
  have hwhole := OEvalnQ_comp_some O (Fy + 10) (by omega) _ _ 0 _ _ _ _
    (by omega) (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpair hprec
  simpa [yChoiceCode] using hwhole

theorem yChoiceCode_eval1 {Y : OCode} {O : Nat → Bool} :
    ∃ F, OEvalnQ O F (yChoiceCode Y) 1 = some (0, 0) := by
  refine ⟨10, ?_⟩
  have hpair : OEvalnQ O 10 (.pair .zero notProg) 1
      = some (Nat.pair 0 0, 0) := by
    have h1 := OEvalnQ_pair_some O 10 (by omega) .zero notProg 1 0
      (1 - 1) 0 0 (by omega) (OEvalnQ_zero_some O _ (by omega) 1 (by omega))
      (notProg_eval O 10 1 (by omega) (by omega))
    simpa using h1
  have hprec : OEvalnQ O 10 (.prec .zero (.comp Y .zero))
      (Nat.pair 0 0) = some (0, 0) :=
    OEvalnQ_prec_zero_some O 9 .zero (.comp Y .zero) 0 0 0
      (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
  have hwhole := OEvalnQ_comp_some O 10 (by omega) _ _ 1 _ _ _ _
    (by omega) (by have e : Nat.pair 0 0 = 0 := rfl; omega) hpair hprec
  simpa [yChoiceCode] using hwhole

/-- Pick-half choice: at input `pair r 0` returns `r` (0 queries);
at `pair r 1` runs `X @ 0` ignoring `r` (prec, identity base). -/
def pickCode (X : OCode) : OCode :=
  .comp (.prec (.pair .left .right) (.comp X .zero)) (.pair .left .right)

theorem pickCode_eval_pair0 {X : OCode} {O : Nat → Bool} {F r : Nat}
    (hF : 3 ≤ F) (hr : r ≤ F - 1) (hpair : Nat.pair r 0 ≤ F - 1) :
    OEvalnQ O F (pickCode X) (Nat.pair r 0) = some (r, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
  have harr : OEvalnQ O (F' + 3) (.pair .left .right) (Nat.pair r 0)
      = some (Nat.pair r 0, 0) :=
    idCode_eval O _ (by omega) _ (by omega)
  have hprec : OEvalnQ O (F' + 3)
      (.prec (.pair .left .right) (.comp X .zero)) (Nat.pair r 0)
      = some (r, 0) := by
    have h1 := OEvalnQ_prec_zero_some O (F' + 2) (.pair .left .right)
      (.comp X .zero) r r 0 (by omega)
      (idCode_eval O _ (by omega) r (by omega))
    simpa using h1
  have hwhole := OEvalnQ_comp_some O (F' + 3) (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) harr hprec
  simpa [pickCode] using hwhole

theorem pickCode_eval_pair1 {X : OCode} {O : Nat → Bool} {F r vx qx : Nat}
    (hF : 4 ≤ F) (hr : r ≤ F - 2) (hpair1 : Nat.pair r 1 ≤ F - 1)
    (hpair0 : Nat.pair r 0 ≤ F - 2)
    (hpairstep : Nat.pair r (Nat.pair 0 r) ≤ F - 1)
    (hX : OEvalnQ O F X 0 = some (vx, qx)) :
    OEvalnQ O F (pickCode X) (Nat.pair r 1) = some (vx, qx) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 4 := ⟨F - 4, by omega⟩
  have harr : OEvalnQ O (F' + 4) (.pair .left .right) (Nat.pair r 1)
      = some (Nat.pair r 1, 0) :=
    idCode_eval O _ (by omega) _ (by omega)
  have hprec : OEvalnQ O (F' + 4)
      (.prec (.pair .left .right) (.comp X .zero)) (Nat.pair r 1)
      = some (vx, 0 + 0 + qx) := by
    have hstep : OEvalnQ O (F' + 4) (.comp X .zero)
        (Nat.pair r (Nat.pair 0 r)) = some (vx, qx) := by
      have h1 := OEvalnQ_comp_some O (F' + 4) (by omega) X .zero
        (Nat.pair r (Nat.pair 0 r)) 0 vx 0 qx (by omega) (by omega)
        (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hX
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O (F' + 2) (.pair .left .right)
      (.comp X .zero) r r 0 r 0 vx qx (by omega)
      (idCode_eval O _ (by omega) r (by omega))
      (OEvalnQ_prec_zero_some O (F' + 2) (.pair .left .right)
        (.comp X .zero) r r 0 (by omega)
        (idCode_eval O _ (by omega) r (by omega))) hstep
    exact hfin
  have hwhole := OEvalnQ_comp_some O (F' + 4) (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) harr hprec
  simpa [pickCode] using hwhole

/-- Two-program lazy choice at input `inp ∈ {0, 1}`: runs exactly
the selected subcode at input 0, with exactly its query count. -/
def choiceCode (X Y : OCode) : OCode :=
  .comp (pickCode X) (.pair (yChoiceCode Y) (.pair .left .right))

theorem choiceCode_eval0 {X Y : OCode} {O : Nat → Bool} {vy qy : Nat}
    (hY : ∃ F, OEvalnQ O F Y 0 = some (vy, qy)) :
    ∃ F, OEvalnQ O F (choiceCode X Y) 0 = some (vy, qy) := by
  obtain ⟨Fy2, hYc⟩ := yChoiceCode_eval0 hY
  set Fbig := Fy2 + vy + Nat.pair vy 0 + Nat.pair vy 1
    + Nat.pair vy (Nat.pair 0 vy) + 10 with hFdef
  refine ⟨Fbig, ?_⟩
  have hYcF := OEvalnQ_mono Fy2 Fbig (by omega) _ 0 O _ hYc
  have hpair : OEvalnQ O Fbig
      (.pair (yChoiceCode Y) (.pair .left .right)) 0
      = some (Nat.pair vy 0, qy + 0) := by
    have hid0 : OEvalnQ O Fbig (.pair .left .right) 0 = some (0, 0) :=
      idCode_eval O Fbig (by omega) 0 (by omega)
    have h1 := OEvalnQ_pair_some O Fbig (by omega) _ _ 0 _ _ _ _
      (by omega) hYcF hid0
    simpa using h1
  have hpick : OEvalnQ O Fbig (pickCode X) (Nat.pair vy 0)
      = some (vy, 0) :=
    pickCode_eval_pair0 (by omega) (by omega) (by omega)
  have hwhole := OEvalnQ_comp_some O Fbig (by omega) _ _ 0 _ _ _ _
    (by omega) (by omega) hpair hpick
  simpa [choiceCode] using hwhole

theorem choiceCode_eval1 {X Y : OCode} {O : Nat → Bool} {vx qx : Nat}
    (hX : ∃ F, OEvalnQ O F X 0 = some (vx, qx)) :
    ∃ F, OEvalnQ O F (choiceCode X Y) 1 = some (vx, qx) := by
  obtain ⟨Fx, hFx⟩ := hX
  obtain ⟨Fy2, hYc⟩ := yChoiceCode_eval1 (Y := Y) (O := O)
  set Fbig := Fx + Fy2 + 10 with hFdef
  refine ⟨Fbig, ?_⟩
  have hXF := OEvalnQ_mono Fx Fbig (by omega) X 0 O (vx, qx) hFx
  have hYcF := OEvalnQ_mono Fy2 Fbig (by omega) _ 1 O _ hYc
  have hid1 : OEvalnQ O Fbig (.pair .left .right) 1 = some (1, 0) :=
    idCode_eval O Fbig (by omega) 1 (by omega)
  have hpair : OEvalnQ O Fbig
      (.pair (yChoiceCode Y) (.pair .left .right)) 1
      = some (Nat.pair 0 1, 0 + 0) := by
    have h1 := OEvalnQ_pair_some O Fbig (by omega) _ _ 1 _ _ _ _
      (by omega) hYcF hid1
    simpa using h1
  have hpick : OEvalnQ O Fbig (pickCode X) (Nat.pair 0 1)
      = some (vx, qx) :=
    pickCode_eval_pair1 (by omega)
      (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      (by have e : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl; omega) hXF
  have hwhole := OEvalnQ_comp_some O Fbig (by omega) _ _ 1 _ _ _ _
    (by omega) (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpair hpick
  simpa [choiceCode] using hwhole

/-- Lazy selector for one `iteC` node over arbitrary exact
subcodes: cond code feeding the two-program lazy choice. -/
def lazySelCode (cc X Y : OCode) : OCode :=
  .comp (choiceCode X Y) cc

/-- EXOTIC EXACTNESS (Task 1): `lazySelCode` is lazy-exact at the
`iteC` node whenever the cond/branch subcodes are exact at the
same point. No leak condition on either branch. -/
theorem lazySelCode_exact {cc X Y : OCode} {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y) :
    ExactAt (lazySelCode cc X Y) O acode (.iteC cond x y) := by
  obtain ⟨Fc, hcF⟩ := hc
  by_cases hc0 : (evalC O (assign acode) cond).1 = true
  · obtain ⟨Fch, hch⟩ := choiceCode_eval1 (X := X) (Y := Y) (O := O) hX
    refine ⟨max Fc Fch + 10, ?_⟩
    have hcF' := OEvalnQ_mono Fc (max Fc Fch + 10) (by omega) cc 0 O _ hcF
    have hchF := OEvalnQ_mono Fch (max Fc Fch + 10) (by omega) _ 1 O _ hch
    have hwhole := OEvalnQ_comp_some O (max Fc Fch + 10) (by omega)
      (choiceCode X Y) cc 0 _ _ _ _ (by omega)
      (by have e : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
            simp [hc0]
          omega)
      hcF' (by
        have e : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
          simp [hc0]
        rw [e]
        exact hchF)
    show OEvalnQ O (max Fc Fch + 10) (.comp (choiceCode X Y) cc) 0 = _
    rw [hwhole]
    simp [evalC_iteC, hc0]
  · have hc0f : (evalC O (assign acode) cond).1 = false := by
      cases h : (evalC O (assign acode) cond).1 with
      | false => rfl
      | true => exact absurd h hc0
    obtain ⟨Fch, hch⟩ := choiceCode_eval0 (X := X) (Y := Y) (O := O) hY
    refine ⟨max Fc Fch + 10, ?_⟩
    have hcF' := OEvalnQ_mono Fc (max Fc Fch + 10) (by omega) cc 0 O _ hcF
    have hchF := OEvalnQ_mono Fch (max Fc Fch + 10) (by omega) _ 0 O _ hch
    have hwhole := OEvalnQ_comp_some O (max Fc Fch + 10) (by omega)
      (choiceCode X Y) cc 0 _ _ _ _
      (by omega)
      (by have e : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
            simp [hc0f]
          omega)
      hcF' (by
        have e : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
          simp [hc0f]
        rw [e]
        exact hchF)
    show OEvalnQ O (max Fc Fch + 10) (.comp (choiceCode X Y) cc) 0 = _
    rw [hwhole]
    simp [evalC_iteC, hc0f]

/-- COUNTEREXAMPLE to the unconditional leak implication: with
leaf subcodes under the all-true oracle, `lazySelCode` over
`progL` leaf codes is exact at the `iteC` node, while
`leakZeroAt` of the node is false (then-path pays `lazyQ y = 1`
in `progL`, zero in the exotic selector). -/
theorem lazySel_exact_not_imp_leakZeroAt (acode : Nat) :
    ExactAt (lazySelCode (progL acode (.oracleLeaf 0))
        (progL acode (.oracleLeaf 1)) (progL acode (.oracleLeaf 2)))
      (fun _ => true) acode
      (.iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2))
    ∧ ¬ leakZeroAt (fun _ => true) (assign acode)
        (.iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2)) := by
  have hsub : ∀ k : Nat, ExactAt (progL acode (.oracleLeaf k))
      (fun _ => true) acode (.oracleLeaf k) := by
    intro k
    obtain ⟨F, hF⟩ := (progL_exact_iff_leakZeroAt (.oracleLeaf k)
      (fun _ => true) acode).mpr (by simp [leakZeroAt])
    exact ⟨F, hF⟩
  refine ⟨lazySelCode_exact (hsub 0) (hsub 1) (hsub 2), ?_⟩
  simp [leakZeroAt, evalC, lazyQ]

/-! ## 23. (loop_bridgecoding_09, Task 2) Routed generalization: arbitrary prec level `m'`, prec-chain characterization and counting

Loop_08 routed the cond value to prec level `m' cv ≤ 1`
(hypothesis `hm'`) and characterized step-arm exactness by
`2*qb + qz = qChosen`. Here `hm'` is dropped. `RoutedArmExactGen`
says, per cond value, that the prec evaluation at the routed
level `m' cv` returns the chosen branch's value bit and lazy
count; equivalently (`precChain_iff_eval`) a `PrecChain` of
length `m' cv`: level 0 is one base evaluation; level `m+1`
adds a direct base evaluation, the level-`m` recursion, and a
step evaluation at `pair a (pair m i)`, counts adding. The
counting theorem `precChain_count` gives the generalized
equation

  `q = (m + 1) * qb + (sum of the m step counts)`,

with `qb` the (fuel-independent) base count: at level 1 this is
`2*qb + qz` (loop_08), at level 2 it is `3*qb + qz₁ + qz₂`.
`routedGen_exact_iff_at` proves routed exactness (with exact
cond code and the usual query-free route evaluation) iff
`RoutedArmExactGen`, for arbitrary `m'` — no level hypothesis.
`precChain1_iff`state the level-1 chain in loop_08 routed-arm
form, and `routedArmExact_iff_gen` recovers loop_08
`RoutedArmExact` exactly under the old `m' k ≤ 1` hypothesis. -/

/-- Successful evaluations of `.prec cf cg` at level `m + 1`
(assembly form). -/
theorem OEvalnQ_prec_succ_some (O : Nat → Bool) (F' : Nat) (cf cg : OCode)
    (a base qb i qi z qz m : Nat)
    (hg : Nat.pair a (m + 1) ≤ F' + 1)
    (hcf : OEvalnQ O (F' + 2) cf a = some (base, qb))
    (hprec : OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a m) = some (i, qi))
    (hcg : OEvalnQ O (F' + 2) cg (Nat.pair a (Nat.pair m i)) = some (z, qz)) :
    OEvalnQ O (F' + 2) (.prec cf cg) (Nat.pair a (m + 1))
      = some (z, qb + qi + qz) := by
  unfold OEvalnQ
  simp [hg, hcf, hprec, hcg, Nat.unpaired, Nat.unpair_pair]

/-- Successful evaluations of `.prec cf cg` at level `m + 1`
(factorization form). -/
theorem OEvalnQ_prec_succ_inv : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a m z q : Nat),
    OEvalnQ O F (.prec cf cg) (Nat.pair a (m + 1)) = some (z, q) →
    ∃ base qb i qi z' qz, OEvalnQ O F cf a = some (base, qb)
      ∧ OEvalnQ O (F - 1) (.prec cf cg) (Nat.pair a m) = some (i, qi)
      ∧ OEvalnQ O F cg (Nat.pair a (Nat.pair m i)) = some (z', qz)
      ∧ z = z' ∧ q = qb + qi + qz := by
  intro O F cf cg a m z q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F1 =>
    cases F1 with
    | zero =>
      have hge : 1 ≤ Nat.pair a (m + 1) :=
        le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Nat.right_le_pair a (m + 1))
      simp [OEvalnQ, show ¬ Nat.pair a (m + 1) ≤ 0 by omega] at h
    | succ F' =>
      by_cases hg : Nat.pair a (m + 1) ≤ F' + 1
      · unfold OEvalnQ at h
        simp only [hg, Nat.unpaired, Nat.unpair_pair, Option.bind_some,
          Option.map_bind] at h
        cases hcf : OEvalnQ O (F' + 2) cf a with
        | none => simp [hcf] at h
        | some p =>
          obtain ⟨base, qb⟩ := p
          cases hprec : OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a m) with
          | none => simp [hcf, hprec] at h
          | some p2 =>
            obtain ⟨i, qi⟩ := p2
            cases hcg : OEvalnQ O (F' + 2) cg (Nat.pair a (Nat.pair m i)) with
            | none => simp [hcf, hprec, hcg] at h
            | some p3 =>
              obtain ⟨z', qz⟩ := p3
              simp [hcf, hprec, hcg] at h
              have hzz := h
              exact ⟨base, qb, i, qi, z', qz, rfl, hprec, hcg, hzz.1.symm,
                hzz.2.symm⟩
      · simp [OEvalnQ, hg] at h

/-- Prec-chain of length `m`: the traced subevaluations of a
`.prec B0 B1` evaluation at level `m`. -/
def PrecChain (B0 B1 : OCode) (O : Nat → Bool) (a : Nat) :
    Nat → Nat → Nat → Prop
  | 0, z, q => ∃ F, OEvalnQ O F B0 a = some (z, q)
  | m + 1, z, q => ∃ F base qb i qi qz,
      OEvalnQ O F B0 a = some (base, qb)
      ∧ PrecChain B0 B1 O a m i qi
      ∧ OEvalnQ O F B1 (Nat.pair a (Nat.pair m i)) = some (z, qz)
      ∧ q = qb + qi + qz

/-- A prec-chain of length `m` is exactly a successful prec
evaluation at level `m`. -/
theorem precChain_iff_eval {B0 B1 : OCode} {O : Nat → Bool} :
    ∀ (m a z q : Nat),
    PrecChain B0 B1 O a m z q
      ↔ ∃ F, OEvalnQ O F (.prec B0 B1) (Nat.pair a m) = some (z, q) := by
  intro m
  induction m with
  | zero =>
    intro a z q
    constructor
    · rintro ⟨F, hF⟩
      refine ⟨max F (Nat.pair a 0) + 1, ?_⟩
      exact OEvalnQ_prec_zero_some O (max F (Nat.pair a 0)) B0 B1 a z q
        (by omega) (OEvalnQ_mono F _ (by omega) _ _ O _ hF)
    · rintro ⟨F, hF⟩
      obtain ⟨v, qv, hB, hv, hq⟩ :=
        OEvalnQ_prec_zero_inv O F B0 B1 a z q hF
      exact ⟨F, by rw [hv, hq]; exact hB⟩
  | succ m ih =>
    intro a z q
    constructor
    · rintro ⟨F, base, qb, i, qi, qz, hB, hchain, hstep, hq⟩
      obtain ⟨Fr, hFr⟩ := (ih a i qi).mp hchain
      set F2 := F + Fr + Nat.pair a (m + 1) + Nat.pair a m
        + Nat.pair a (Nat.pair m i) with hF2def
      refine ⟨F2 + 2, ?_⟩
      have hB' := OEvalnQ_mono F (F2 + 2) (by omega) _ _ O _ hB
      have hstep' := OEvalnQ_mono F (F2 + 2) (by omega) _ _ O _ hstep
      have hFr' := OEvalnQ_mono Fr (F2 + 1) (by omega) _ _ O _ hFr
      have h := OEvalnQ_prec_succ_some O F2 B0 B1 a base qb i qi z qz m
        (by omega) hB' hFr' hstep'
      rw [hq]
      exact h
    · rintro ⟨F, hF⟩
      obtain ⟨base, qb, i, qi, z', qz, hB, hrec, hstep, hz, hq⟩ :=
        OEvalnQ_prec_succ_inv O F B0 B1 a m z q hF
      refine ⟨F, base, qb, i, qi, qz, hB, (ih a i qi).mpr ⟨F - 1, hrec⟩,
        ?_, hq⟩
      rw [hz]
      exact hstep

/-- Counting for prec-chains (generalized routed step equation):
the count at level `m` is `(m + 1)` times the base count plus
the sum of the `m` step counts. -/
theorem precChain_count {B0 B1 : OCode} {O : Nat → Bool} :
    ∀ (m a z q : Nat),
    PrecChain B0 B1 O a m z q →
    ∃ (qb : Nat) (steps : List Nat) (v : Nat),
      steps.length = m ∧ q = (m + 1) * qb + steps.sum
      ∧ ∃ F, OEvalnQ O F B0 a = some (v, qb) := by
  intro m
  induction m with
  | zero =>
    intro a z q h
    obtain ⟨F, hF⟩ := h
    exact ⟨q, [], z, rfl, by simp, ⟨F, hF⟩⟩
  | succ m ih =>
    intro a z q h
    obtain ⟨F, base, qb, i, qi, qz, hB, hchain, hstep, hq⟩ := h
    obtain ⟨qb', steps, v', hlen, hqi, ⟨F2, hB2⟩⟩ := ih a i qi hchain
    obtain ⟨_, hqq⟩ := OEvalnQ_some_unique hB hB2
    refine ⟨qb, steps ++ [qz], base, ?_, ?_, ⟨F, hB⟩⟩
    · simp [hlen]
    · have hsum : (steps ++ [qz]).sum = steps.sum + qz := by simp
      rw [hsum]
      rw [← hqq] at hqi
      have hmul : (m + 1 + 1) * qb = qb + (m + 1) * qb := by ring
      rw [hmul]
      omega

/-- Level-1 prec-chain in routed-arm form (loop_08 step arm). -/
theorem precChain1_iff {B0 B1 : OCode} {O : Nat → Bool} {a z q : Nat} :
    PrecChain B0 B1 O a 1 z q ↔
    ∃ F qb i qz, OEvalnQ O F B0 a = some (i, qb)
      ∧ OEvalnQ O F B1 (Nat.pair a (Nat.pair 0 i)) = some (z, qz)
      ∧ 2 * qb + qz = q := by
  constructor
  · rintro ⟨F, base, qb, i, qi, qz, hB, hchain, hstep, hq⟩
    obtain ⟨F2, hB2⟩ := hchain
    obtain ⟨hvi, hqq⟩ := OEvalnQ_some_unique hB hB2
    refine ⟨F, qb, i, qz, ?_, hstep, by omega⟩
    rw [hvi] at hB
    exact hB
  · rintro ⟨F, qb, i, qz, hB0, hB1, hq⟩
    exact ⟨F, i, qb, i, qb, qz, hB0, ⟨F, hB0⟩, hB1, by omega⟩

/-- Generalized per-arm routed conditions (arbitrary prec
level `m'`, no `m' k ≤ 1` hypothesis). -/
def RoutedArmExactGen (A m' : Nat → Nat) (B0 B1 : OCode) (O : Nat → Bool)
    (acode : Nat) (cond x y : Circ) : Prop :=
  ((evalC O (assign acode) cond).1 = false →
    PrecChain B0 B1 O (A 0) (m' 0)
      (if (evalC O (assign acode) y).1 then 1 else 0)
      (evalC O (assign acode) y).2.1)
  ∧ ((evalC O (assign acode) cond).1 = true →
    PrecChain B0 B1 O (A 1) (m' 1)
      (if (evalC O (assign acode) x).1 then 1 else 0)
      (evalC O (assign acode) x).2.1)

/-- Generalized routed characterization (per oracle, arbitrary
`m'`): routed exactness iff the prec-chain conditions hold at
the routed levels. -/
theorem routedGen_exact_iff_at {cc route B0 B1 : OCode} {A m' : Nat → Nat}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond)
    (hroute : ∃ F, OEvalnQ O F route
      (Nat.pair 0 (if (evalC O (assign acode) cond).1 then 1 else 0))
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)), 0)) :
    ExactAt (routedSelCode cc route B0 B1) O acode (.iteC cond x y)
      ↔ RoutedArmExactGen A m' B0 B1 O acode cond x y := by
  obtain ⟨Fc, hcF0⟩ := hc
  obtain ⟨Fr, hrFF⟩ := hroute
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  constructor
  · intro hw
    obtain ⟨Fw, hwF0⟩ := hw
    set F := max (max Fw Fc) Fr + 2 with hFdef
    have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
    have hcF := OEvalnQ_mono Fc F (by omega) _ 0 O _ hcF0
    have hrF := OEvalnQ_mono Fr F (by omega) _ _ O _ hrFF
    have hF1 : 1 ≤ F := by omega
    have hFcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
        ≤ F - 1 := by omega
    obtain ⟨u1, v1, qu1, qv1, hrouteCompF, hprecF, hv1eq, hqwhole⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
    obtain ⟨u2, v2, qu2, qv2, hpairF, hrouteF, hv2eq, hqu1⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hrouteCompF
    obtain ⟨u0, u3, q0, q3, hzF, hccF, hu2eq, hqu2⟩ :=
      OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
    obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
    have hcc : (u3, q3) = ((if (evalC O (assign acode) cond).1 then 1 else 0),
        (evalC O (assign acode) cond).2.1) :=
      Option.some.inj (hccF.symm.trans hcF)
    obtain ⟨hu3, hq3⟩ := Prod.mk.injEq .. |>.mp hcc
    have hrouteComp : (v2, qv2) = (Nat.pair
        (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)), 0) := by
      have hu2' : u2 = Nat.pair 0
          (if (evalC O (assign acode) cond).1 then 1 else 0) := by
        rw [hu2eq, hu0, hu3]
      rw [hu2'] at hrouteF
      exact Option.some.inj (hrouteF.symm.trans hrF)
    obtain ⟨hv2, hqv2⟩ := Prod.mk.injEq .. |>.mp hrouteComp
    have hu1 : u1 = Nat.pair
        (A (if (evalC O (assign acode) cond).1 then 1 else 0))
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)) := by
      rw [hv2eq, hv2]
    rw [hu1] at hprecF
    have hqite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
        (evalC O (assign acode) (.iteC cond x y)).2.1
          = (evalC O (assign acode) cond).2.1
            + (if hv then (evalC O (assign acode) x).2.1
              else (evalC O (assign acode) y).2.1) := by
      intro hv hvv
      cases hv <;> simp [evalC_iteC, hvv]
    have hvite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
        (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
          = (if (evalC O (assign acode)
              (if hv then x else y)).1 then 1 else 0) := by
      intro hv hvv
      cases hv <;> simp [evalC_iteC, hvv]
    have hqtot : (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1 + qv1 := by
      omega
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc0]
      have hqv1val : v1 = (if (evalC O (assign acode) x).1 then 1 else 0) := by
        have h2 := hvite true hc0
        simp at h2
        exact hv1eq.symm.trans h2
      have hq1 : qv1 = (evalC O (assign acode) x).2.1 := by
        have hqi := hqite true hc0
        simp at hqi
        omega
      constructor
      · intro h
        simp [hc0] at h
      · intro _
        rw [hcv, hqv1val, hq1] at hprecF
        exact (precChain_iff_eval (m' 1) (A 1) _ _).mpr ⟨F, hprecF⟩
    · have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc0f]
      have hqv1val : v1 = (if (evalC O (assign acode) y).1 then 1 else 0) := by
        have h2 := hvite false hc0f
        simp at h2
        exact hv1eq.symm.trans h2
      have hq1 : qv1 = (evalC O (assign acode) y).2.1 := by
        have hqi := hqite false hc0f
        simp at hqi
        omega
      constructor
      · intro _
        rw [hcv, hqv1val, hq1] at hprecF
        exact (precChain_iff_eval (m' 0) (A 0) _ _).mpr ⟨F, hprecF⟩
      · intro h
        simp [hc0f] at h
  · intro hArm
    have hpairAll : ∀ Fbig : Nat, max Fc Fr ≤ Fbig → 4 ≤ Fbig →
        OEvalnQ O Fbig (.pair .zero cc) 0
          = some (Nat.pair 0
              (if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1)
        ∧ OEvalnQ O Fbig (.comp route (.pair .zero cc)) 0
          = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
              (m' (if (evalC O (assign acode) cond).1 then 1 else 0)),
            (evalC O (assign acode) cond).2.1) := by
      intro Fbig hFbig hFbig4
      have hcF := OEvalnQ_mono Fc Fbig (by omega) _ 0 O _ hcF0
      have hrF := OEvalnQ_mono Fr Fbig (by omega) _ _ O _ hrFF
      have hpaircv : Nat.pair 0
          (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 3 :=
        pair_le_three_of_le_one 0 _ (by norm_num) hcvle
      have hpair : OEvalnQ O Fbig (.pair .zero cc) 0
          = some (Nat.pair 0
              (if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1) := by
        have h1 := OEvalnQ_pair_some O Fbig (by omega) .zero cc 0 _ _ _ _
          (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega)) hcF
        simpa using h1
      refine ⟨hpair, ?_⟩
      have h1 := OEvalnQ_comp_some O Fbig (by omega) route
        (.pair .zero cc) 0 _ _ _ _ (by omega) (by omega) hpair hrF
      simpa using h1
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc0]
      obtain ⟨Fp, hpF⟩ :=
        (precChain_iff_eval (m' 1) (A 1) _ _).mp (hArm.2 hc0)
      set Fbig := Nat.pair (A 0) (m' 0) + Nat.pair (A 1) (m' 1)
        + (max (max Fp Fc) Fr) + 4 with hFbigdef
      obtain ⟨_, hrouteComp⟩ := hpairAll Fbig (by omega) (by omega)
      refine ⟨Fbig, ?_⟩
      have hpF' := OEvalnQ_mono Fp Fbig (by omega) _ _ O _ hpF
      have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
          = Nat.pair (A 1) (m' 1) := by rw [hcv]
      have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
        (.comp route (.pair .zero cc)) 0 _ _ _ _ (by omega) (by omega)
        hrouteComp (by rw [hpairA]; exact hpF')
      show OEvalnQ O Fbig (.comp (.prec B0 B1)
        (.comp route (.pair .zero cc))) 0 = _
      rw [hwhole]
      simp [evalC_iteC, hc0]
    · have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc0f]
      obtain ⟨Fp, hpF⟩ :=
        (precChain_iff_eval (m' 0) (A 0) _ _).mp (hArm.1 hc0f)
      set Fbig := Nat.pair (A 0) (m' 0) + Nat.pair (A 1) (m' 1)
        + (max (max Fp Fc) Fr) + 4 with hFbigdef
      obtain ⟨_, hrouteComp⟩ := hpairAll Fbig (by omega) (by omega)
      refine ⟨Fbig, ?_⟩
      have hpF' := OEvalnQ_mono Fp Fbig (by omega) _ _ O _ hpF
      have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0))
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0))
          = Nat.pair (A 0) (m' 0) := by rw [hcv]
      have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
        (.comp route (.pair .zero cc)) 0 _ _ _ _ (by omega) (by omega)
        hrouteComp (by rw [hpairA]; exact hpF')
      show OEvalnQ O Fbig (.comp (.prec B0 B1)
        (.comp route (.pair .zero cc))) 0 = _
      rw [hwhole]
      simp [evalC_iteC, hc0f]

/-- Recovery of loop_08 under the old hypothesis: for
`m' k ≤ 1`, `RoutedArmExact` (loop_08) is equivalent to the
generalized `RoutedArmExactGen` (no hypothesis when going from
the old form to the new; the level bound is used in the other
direction to case on `m' = 0 ∨ m' = 1`). -/
theorem routedArmExact_iff_gen {A m' : Nat → Nat} {B0 B1 : OCode}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hm' : ∀ k : Nat, k ≤ 1 → m' k ≤ 1) :
    RoutedArmExact A m' B0 B1 O acode cond x y
      ↔ RoutedArmExactGen A m' B0 B1 O acode cond x y := by
  constructor
  · intro h
    constructor
    · intro hf
      have hm0le : m' 0 ≤ 1 := hm' 0 (by norm_num)
      rcases h.1 hf with ⟨hm0, hEx⟩ | ⟨hm1, F, qb, i, qz, hB0, hB1, hqeq⟩
      · rw [hm0]
        exact hEx
      · rw [hm1]
        exact precChain1_iff.mpr ⟨F, qb, i, qz, hB0, hB1, hqeq⟩
    · intro ht
      have hm1le : m' 1 ≤ 1 := hm' 1 (by norm_num)
      rcases h.2 ht with ⟨hm1, F, qb, i, qz, hB0, hB1, hqeq⟩ | ⟨hm0, hEx⟩
      · rw [hm1]
        exact precChain1_iff.mpr ⟨F, qb, i, qz, hB0, hB1, hqeq⟩
      · rw [hm0]
        exact hEx
  · intro h
    constructor
    · intro hf
      have hm0le : m' 0 ≤ 1 := hm' 0 (by norm_num)
      have h01 : m' 0 = 0 ∨ m' 0 = 1 := by omega
      rcases h01 with hm0 | hm0
      · refine Or.inl ⟨hm0, ?_⟩
        have hchain := h.1 hf
        rw [hm0] at hchain
        exact hchain
      · refine Or.inr ⟨hm0, ?_⟩
        have hchain := h.1 hf
        rw [hm0] at hchain
        obtain ⟨F, qb, i, qz, hB0, hB1, hqeq⟩ := precChain1_iff.mp hchain
        exact ⟨F, qb, i, qz, hB0, hB1, hqeq⟩
    · intro ht
      have hm1le : m' 1 ≤ 1 := hm' 1 (by norm_num)
      have h01 : m' 1 = 0 ∨ m' 1 = 1 := by omega
      rcases h01 with hm0 | hm1
      · refine Or.inr ⟨hm0, ?_⟩
        have hchain := h.2 ht
        rw [hm0] at hchain
        exact hchain
      · refine Or.inl ⟨hm1, ?_⟩
        have hchain := h.2 ht
        rw [hm1] at hchain
        obtain ⟨F, qb, i, qz, hB0, hB1, hqeq⟩ := precChain1_iff.mp hchain
        exact ⟨F, qb, i, qz, hB0, hB1, hqeq⟩

#print axioms OEvalnQ_some_unique
#print axioms HasLazyTrace_exactAt_iteC
#print axioms yChoiceCode_eval0
#print axioms yChoiceCode_eval1
#print axioms pickCode_eval_pair0
#print axioms pickCode_eval_pair1
#print axioms choiceCode_eval0
#print axioms choiceCode_eval1
#print axioms lazySelCode_exact
#print axioms lazySel_exact_not_imp_leakZeroAt
#print axioms OEvalnQ_prec_succ_some
#print axioms OEvalnQ_prec_succ_inv
#print axioms precChain_iff_eval
#print axioms precChain_count
#print axioms precChain1_iff
#print axioms routedGen_exact_iff_at
#print axioms routedArmExact_iff_gen

/-! ## 24. (loop_bridgecoding_10, Task 1) General-branch rfind: arbitrary stage 2 over the concrete rfCode index stage

Loop_07 `twoStageRfSel_exact_iff_at` already characterizes an
arbitrary stage-2 code `S` against a hypothesis-form rfind
stage, and loop_08 `twoStageFull_exact_iff_leakZeroAt` plugged
in the progL prec stage-2. Here the remaining instantiations:

- `twoStageRfSel_rfCode_iff`: the index stage is the CONCRETE
  `rfCode` of loop_06 (`rfind_rfCode_eval`: returns the cond
  bit at 0 queries from round 0), so for arbitrary `S`:
  two-stage exactness at an oracle iff `S` is exact at the stop
  index for the chosen branch. Query counts split as
  index-stage queries (0 beyond cond) + stage-2 queries at the
  stop index — the `ExactAt` count on the nose.
- `twoStageRfSel_choice_exact`: stage 2 = loop_09 `choiceCode
  X Y` (arbitrary branch codes, general Circ now): with exact
  `cc`, `X`, `Y`, the rfind-headed selector is lazy-exact at
  the node for branches of any shape (the rfindSelLeaf
  construction of loop_06 generalized from leaf branches, via
  query-remap at stage 1 replaced by `choiceCode` dispatch at
  the stop index).
- `twoStageRfSel_rfCode_prec_imp` /
  `_prec_imp_strong`: prec-headed stage-2 corollaries — the
  loop_07 `precStage2_exact_imp(_strong)` obstructions (which
  are loop_06 `precSelGen` at stage 2) stated for the concrete
  rfCode index stage. -/

/-- Concrete rfCode index stage for arbitrary stage 2. -/
theorem twoStageRfSel_rfCode_iff {cc S : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) :
    ExactAt (twoStageRfSel cc rfCode S) O acode (.iteC cond x y)
      ↔ ExactAtInput S (if (evalC O (assign acode) cond).1 then 1 else 0)
          O acode (if (evalC O (assign acode) cond).1 then x else y) := by
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  exact twoStageRfSel_exact_iff_at hc
    ⟨5, rfind_rfCode_eval O 5 (by norm_num) _ hcvle⟩

/-- General branches through the rfCode index stage with the
loop_09 two-program choice as stage 2: exact whenever the
cond/branch subcodes are exact. -/
theorem twoStageRfSel_choice_exact {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y) :
    ExactAt (twoStageRfSel cc rfCode (choiceCode X Y)) O acode
      (.iteC cond x y) := by
  rw [twoStageRfSel_rfCode_iff hc]
  by_cases hc0 : (evalC O (assign acode) cond).1 = true
  · have e1 : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
      simp [hc0]
    have ex : (if (evalC O (assign acode) cond).1 then x else y) = x := by
      simp [hc0]
    rw [e1, ex]
    exact choiceCode_eval1 hX
  · have hc0f : (evalC O (assign acode) cond).1 = false := by
      cases h : (evalC O (assign acode) cond).1 with
      | false => rfl
      | true => exact absurd h hc0
    have e0 : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
      simp [hc0f]
    have ey : (if (evalC O (assign acode) cond).1 then x else y) = y := by
      simp [hc0f]
    rw [e0, ey]
    exact choiceCode_eval0 hY

/-- Prec-headed stage 2 over the concrete rfCode stage,
counting corollary (loop_07 `precStage2_exact_imp`). -/
theorem twoStageRfSel_rfCode_prec_imp {cc byc bcg : OCode}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond)
    (hbyc : ExactAtInput byc 0 O acode y)
    (hw : ExactAt (twoStageRfSel cc rfCode (.prec byc bcg)) O acode
      (.iteC cond x y))
    (hcond : (evalC O (assign acode) cond).1 = true) :
    2 * (evalC O (assign acode) y).2.1
      ≤ (evalC O (assign acode) x).2.1 := by
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  exact precStage2_exact_imp hc
    ⟨5, rfind_rfCode_eval O 5 (by norm_num) _ hcvle⟩ hbyc hw hcond

/-- Prec-headed stage 2 over the concrete rfCode stage, strong
two-oracle corollary (loop_07 `precStage2_exact_imp_strong`). -/
theorem twoStageRfSel_rfCode_prec_imp_strong {cc byc bcg : OCode}
    {O₁ O₂ : Nat → Bool} {acode : Nat} {cond x y : Circ}
    (hc₁ : ExactAt cc O₁ acode cond) (hc₂ : ExactAt cc O₂ acode cond)
    (hbyc₁ : ExactAtInput byc 0 O₁ acode y)
    (hbyc₂ : ExactAtInput byc 0 O₂ acode y)
    (hw₁ : ExactAt (twoStageRfSel cc rfCode (.prec byc bcg)) O₁ acode
      (.iteC cond x y))
    (hw₂ : ExactAt (twoStageRfSel cc rfCode (.prec byc bcg)) O₂ acode
      (.iteC cond x y))
    (hcond₁ : (evalC O₁ (assign acode) cond).1 = true)
    (hcond₂ : (evalC O₂ (assign acode) cond).1 = true)
    (hqc : (evalC O₁ (assign acode) cond).2.1
      = (evalC O₂ (assign acode) cond).2.1)
    (hqy : (evalC O₁ (assign acode) y).2.1
      = (evalC O₂ (assign acode) y).2.1)
    (hvy : (evalC O₁ (assign acode) y).1 = (evalC O₂ (assign acode) y).1)
    (hvx : (evalC O₁ (assign acode) x).1 ≠ (evalC O₂ (assign acode) x).1) :
    2 * (evalC O₁ (assign acode) y).2.1 + 1
      ≤ (evalC O₁ (assign acode) x).2.1 := by
  have hcvle₁ : (if (evalC O₁ (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O₁ (assign acode) cond).1 <;> simp
  have hcvle₂ : (if (evalC O₂ (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O₂ (assign acode) cond).1 <;> simp
  exact precStage2_exact_imp_strong hc₁ hc₂
    ⟨5, rfind_rfCode_eval O₁ 5 (by norm_num) _ hcvle₁⟩
    ⟨5, rfind_rfCode_eval O₂ 5 (by norm_num) _ hcvle₂⟩
    hbyc₁ hbyc₂ hw₁ hw₂ hcond₁ hcond₂ hqc hqy hvy hvx

/-! ## 25. (loop_bridgecoding_10, Task 2) Routing by (cond value, cond query count)

Loop_09 routing sees only the cond value `cv`. Here the route
may also see the cond query count `qc = (evalC cond).2.1`. The
count is only available to the route if some subcode outputs
`pair cv qc` as its VALUE while spending exactly `qc` queries
(a count-tracking cond code; stated as the hypothesis `hct`,
existence not claimed — inside a single `comp`, `OEvalnQ`'s
count component is summed, not passed). Selector:
`routedSelCode2 ct route B0 B1 = .comp (.prec B0 B1)
(.comp route ct)` with route functions
`A m' : Nat → Nat → Nat` on `(cv, qc)`.

- `RoutedArmExactGen2`: per cond value, the prec-chain at
  routed level `m' cv qc` (base input `A cv qc`) returns the
  chosen branch bit and lazy count.
- `routedGen2_exact_iff_at`: exactness iff `RoutedArmExactGen2`
  (both directions, arbitrary `m'`, no level hypothesis), by
  the same factorization as loop_09 with the count tracked
  through `hct`.
- Leak reading (`routedGen2_exact_imp_count`): exactness on
  the then path forces `(m' 1 qc + 1) * qb ≤ qx` where `qb` is
  B0's count at `A 1 qc` (precChain_count). Routing by count
  to a higher prec level multiplies the base copies: e.g.
  `qb = 1`, `qx = 1`, route sends `(1, qc)` to level 1 gives
  `2 ≤ 1`, impossible — count-routing leaks exactly through
  the `(m' + 1) * qb` term (`routedGen2_not_exact_of_count`). -/

/-- Selector routed by (cond value, cond query count), via a
count-tracking cond code `ct`. -/
def routedSelCode2 (ct route B0 B1 : OCode) : OCode :=
  .comp (.prec B0 B1) (.comp route ct)

/-- Per-arm conditions for count-routed selectors. -/
def RoutedArmExactGen2 (A m' : Nat → Nat → Nat) (B0 B1 : OCode)
    (O : Nat → Bool) (acode : Nat) (cond x y : Circ) : Prop :=
  ((evalC O (assign acode) cond).1 = false →
    PrecChain B0 B1 O (A 0 (evalC O (assign acode) cond).2.1)
      (m' 0 (evalC O (assign acode) cond).2.1)
      (if (evalC O (assign acode) y).1 then 1 else 0)
      (evalC O (assign acode) y).2.1)
  ∧ ((evalC O (assign acode) cond).1 = true →
    PrecChain B0 B1 O (A 1 (evalC O (assign acode) cond).2.1)
      (m' 1 (evalC O (assign acode) cond).2.1)
      (if (evalC O (assign acode) x).1 then 1 else 0)
      (evalC O (assign acode) x).2.1)

/-- Count-routed exactness characterization (per oracle). -/
theorem routedGen2_exact_iff_at {ct route B0 B1 : OCode}
    {A m' : Nat → Nat → Nat} {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ}
    (hct : ∃ F, OEvalnQ O F ct 0
      = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1,
        (evalC O (assign acode) cond).2.1))
    (hroute : ∃ F, OEvalnQ O F route
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1)
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1), 0)) :
    ExactAt (routedSelCode2 ct route B0 B1) O acode (.iteC cond x y)
      ↔ RoutedArmExactGen2 A m' B0 B1 O acode cond x y := by
  obtain ⟨Fct, hctF0⟩ := hct
  obtain ⟨Fr, hrFF⟩ := hroute
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  constructor
  · intro hw
    obtain ⟨Fw, hwF0⟩ := hw
    set F := max (max Fw Fct) Fr + 2 with hFdef
    have hwF := OEvalnQ_mono Fw F (by omega) _ 0 O _ hwF0
    have hctF := OEvalnQ_mono Fct F (by omega) _ 0 O _ hctF0
    have hrF := OEvalnQ_mono Fr F (by omega) _ _ O _ hrFF
    have hF1 : 1 ≤ F := by omega
    obtain ⟨u1, v1, qu1, qv1, hrouteCompF, hprecF, hv1eq, hqwhole⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hwF
    obtain ⟨u2, v2, qu2, qv2, hctF', hrouteF, hv2eq, hqu1⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hrouteCompF
    have hctv : (u2, qu2) = ((Nat.pair
        (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1),
        (evalC O (assign acode) cond).2.1) :=
      Option.some.inj (hctF'.symm.trans hctF)
    obtain ⟨hu2, hqu2⟩ := Prod.mk.injEq .. |>.mp hctv
    have hrouteComp : (v2, qv2) = (Nat.pair
        (A (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1)
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1), 0) := by
      rw [hu2] at hrouteF
      exact Option.some.inj (hrouteF.symm.trans hrF)
    obtain ⟨hv2, hqv2⟩ := Prod.mk.injEq .. |>.mp hrouteComp
    have hu1 : u1 = Nat.pair
        (A (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1)
        (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1) := by
      rw [hv2eq, hv2]
    rw [hu1] at hprecF
    have hqite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
        (evalC O (assign acode) (.iteC cond x y)).2.1
          = (evalC O (assign acode) cond).2.1
            + (if hv then (evalC O (assign acode) x).2.1
              else (evalC O (assign acode) y).2.1) := by
      intro hv hvv
      cases hv <;> simp [evalC_iteC, hvv]
    have hvite : ∀ hv : Bool, (evalC O (assign acode) cond).1 = hv →
        (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
          = (if (evalC O (assign acode)
              (if hv then x else y)).1 then 1 else 0) := by
      intro hv hvv
      cases hv <;> simp [evalC_iteC, hvv]
    have hqtot : (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1 + qv1 := by
      omega
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc0]
      have hqv1val : v1 = (if (evalC O (assign acode) x).1 then 1 else 0) := by
        have h2 := hvite true hc0
        simp at h2
        exact hv1eq.symm.trans h2
      have hq1 : qv1 = (evalC O (assign acode) x).2.1 := by
        have hqi := hqite true hc0
        simp at hqi
        omega
      constructor
      · intro h
        simp [hc0] at h
      · intro _
        rw [hcv, hqv1val, hq1] at hprecF
        exact (precChain_iff_eval
          (m' 1 (evalC O (assign acode) cond).2.1)
          (A 1 (evalC O (assign acode) cond).2.1) _ _).mpr ⟨F, hprecF⟩
    · have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc0f]
      have hqv1val : v1 = (if (evalC O (assign acode) y).1 then 1 else 0) := by
        have h2 := hvite false hc0f
        simp at h2
        exact hv1eq.symm.trans h2
      have hq1 : qv1 = (evalC O (assign acode) y).2.1 := by
        have hqi := hqite false hc0f
        simp at hqi
        omega
      constructor
      · intro _
        rw [hcv, hqv1val, hq1] at hprecF
        exact (precChain_iff_eval
          (m' 0 (evalC O (assign acode) cond).2.1)
          (A 0 (evalC O (assign acode) cond).2.1) _ _).mpr ⟨F, hprecF⟩
      · intro h
        simp [hc0f] at h
  · intro hArm
    have hrouteAll : ∀ Fbig : Nat, max Fct Fr ≤ Fbig → 4 ≤ Fbig →
        Nat.pair 0 (evalC O (assign acode) cond).2.1 ≤ Fbig - 1 →
        Nat.pair 1 (evalC O (assign acode) cond).2.1 ≤ Fbig - 1 →
        OEvalnQ O Fbig (.comp route ct) 0
          = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
                (evalC O (assign acode) cond).2.1)
              (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
                (evalC O (assign acode) cond).2.1),
            (evalC O (assign acode) cond).2.1) := by
      intro Fbig hFbig hFbig4 e0 e1
      have hctF := OEvalnQ_mono Fct Fbig (by omega) _ 0 O _ hctF0
      have hrF := OEvalnQ_mono Fr Fbig (by omega) _ _ O _ hrFF
      have hpaircv : Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1 ≤ Fbig - 1 := by
        cases hcv0 : (evalC O (assign acode) cond).1 <;> simp [hcv0]
        · exact e0
        · exact e1
      have h1 := OEvalnQ_comp_some O Fbig (by omega) route ct 0 _ _ _ _
        (by omega) hpaircv hctF hrF
      simpa using h1
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc0]
      obtain ⟨Fp, hpF⟩ :=
        (precChain_iff_eval (m' 1 (evalC O (assign acode) cond).2.1)
          (A 1 (evalC O (assign acode) cond).2.1) _ _).mp (hArm.2 hc0)
      set Fbig := Nat.pair (A 0 (evalC O (assign acode) cond).2.1)
            (m' 0 (evalC O (assign acode) cond).2.1)
          + Nat.pair (A 1 (evalC O (assign acode) cond).2.1)
            (m' 1 (evalC O (assign acode) cond).2.1)
          + Nat.pair 0 (evalC O (assign acode) cond).2.1
          + Nat.pair 1 (evalC O (assign acode) cond).2.1
          + (max (max Fp Fct) Fr) + 4 with hFbigdef
      have hrouteComp := hrouteAll Fbig (by omega) (by omega) (by omega) (by omega)
      refine ⟨Fbig, ?_⟩
      have hpF' := OEvalnQ_mono Fp Fbig (by omega) _ _ O _ hpF
      have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          = Nat.pair (A 1 (evalC O (assign acode) cond).2.1)
            (m' 1 (evalC O (assign acode) cond).2.1) := by rw [hcv]
      have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
        (.comp route ct) 0 _ _ _ _ (by omega) (by omega)
        hrouteComp (by rw [hpairA]; exact hpF')
      show OEvalnQ O Fbig (.comp (.prec B0 B1) (.comp route ct)) 0 = _
      rw [hwhole]
      simp [evalC_iteC, hc0]
    · have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc0f]
      obtain ⟨Fp, hpF⟩ :=
        (precChain_iff_eval (m' 0 (evalC O (assign acode) cond).2.1)
          (A 0 (evalC O (assign acode) cond).2.1) _ _).mp (hArm.1 hc0f)
      set Fbig := Nat.pair (A 0 (evalC O (assign acode) cond).2.1)
            (m' 0 (evalC O (assign acode) cond).2.1)
          + Nat.pair (A 1 (evalC O (assign acode) cond).2.1)
            (m' 1 (evalC O (assign acode) cond).2.1)
          + Nat.pair 0 (evalC O (assign acode) cond).2.1
          + Nat.pair 1 (evalC O (assign acode) cond).2.1
          + (max (max Fp Fct) Fr) + 4 with hFbigdef
      have hrouteComp := hrouteAll Fbig (by omega) (by omega) (by omega) (by omega)
      refine ⟨Fbig, ?_⟩
      have hpF' := OEvalnQ_mono Fp Fbig (by omega) _ _ O _ hpF
      have hpairA : Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          = Nat.pair (A 0 (evalC O (assign acode) cond).2.1)
            (m' 0 (evalC O (assign acode) cond).2.1) := by rw [hcv]
      have hwhole := OEvalnQ_comp_some O Fbig (by omega) (.prec B0 B1)
        (.comp route ct) 0 _ _ _ _ (by omega) (by omega)
        hrouteComp (by rw [hpairA]; exact hpF')
      show OEvalnQ O Fbig (.comp (.prec B0 B1) (.comp route ct)) 0 = _
      rw [hwhole]
      simp [evalC_iteC, hc0f]

/-- Counting leak for count-routing on the then path:
exactness forces `(m' 1 qc + 1) * qb ≤ qx`. -/
theorem routedGen2_exact_imp_count {ct route B0 B1 : OCode}
    {A m' : Nat → Nat → Nat} {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ} {v qb : Nat}
    (hct : ∃ F, OEvalnQ O F ct 0
      = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1,
        (evalC O (assign acode) cond).2.1))
    (hroute : ∃ F, OEvalnQ O F route
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1)
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1), 0))
    (hB0 : ∃ F, OEvalnQ O F B0 (A 1 (evalC O (assign acode) cond).2.1)
      = some (v, qb))
    (hcond : (evalC O (assign acode) cond).1 = true)
    (hex : ExactAt (routedSelCode2 ct route B0 B1) O acode
      (.iteC cond x y)) :
    (m' 1 (evalC O (assign acode) cond).2.1 + 1) * qb
      ≤ (evalC O (assign acode) x).2.1 := by
  have hchain := ((routedGen2_exact_iff_at hct hroute).mp hex).2 hcond
  obtain ⟨qb', steps, v', _, hqx, ⟨F', hB0'⟩⟩ := precChain_count _ _ _ _ hchain
  obtain ⟨Fb, hFb⟩ := hB0
  obtain ⟨_, hqq⟩ := OEvalnQ_some_unique hFb hB0'
  rw [← hqq] at hqx
  omega

/-- Count-routing mismatch obstruction: if the routed level
already forces more base copies than the lazy count allows,
the count-routed selector is not exact. -/
theorem routedGen2_not_exact_of_count {ct route B0 B1 : OCode}
    {A m' : Nat → Nat → Nat} {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ} {v qb : Nat}
    (hct : ∃ F, OEvalnQ O F ct 0
      = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1,
        (evalC O (assign acode) cond).2.1))
    (hroute : ∃ F, OEvalnQ O F route
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1)
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1), 0))
    (hB0 : ∃ F, OEvalnQ O F B0 (A 1 (evalC O (assign acode) cond).2.1)
      = some (v, qb))
    (hcond : (evalC O (assign acode) cond).1 = true)
    (hmis : (evalC O (assign acode) x).2.1
      < (m' 1 (evalC O (assign acode) cond).2.1 + 1) * qb) :
    ¬ ExactAt (routedSelCode2 ct route B0 B1) O acode (.iteC cond x y) := by
  intro hex
  have hle := routedGen2_exact_imp_count hct hroute hB0 hcond hex
  omega

#print axioms twoStageRfSel_rfCode_iff
#print axioms twoStageRfSel_choice_exact
#print axioms twoStageRfSel_rfCode_prec_imp
#print axioms twoStageRfSel_rfCode_prec_imp_strong
#print axioms routedGen2_exact_iff_at
#print axioms routedGen2_exact_imp_count
#print axioms routedGen2_not_exact_of_count

/-! ## 26. (loop_bridgecoding_11, Task 1a) Traced queries of arbitrary coding evaluations: the traced evaluator `evalT`

For an arbitrary oracle-independent coding function
`code : Nat → Circ → OCode` (no compositionality: the code at
a circuit may be chosen by inspecting the whole syntax), the
traced queries of one evaluation are defined here by mirroring
`OEvalnQ` with a trace list accumulated through the same
factorization tree (comp/pair/prec/rfind subevaluations in
order; `query` nodes append their index):

- `evalT_spec`: a traced evaluation projects to the `OEvalnQ`
  evaluation, and the trace length is the query count.
- `evalT_of_some`: every successful `OEvalnQ` evaluation has a
  traced evaluation (the trace is the factorization-tree leaf
  queries, in order).
- `evalT_agree`: a traced evaluation is preserved under any
  oracle agreeing on its traced indices (the per-index
  traced-prefix invariance, for arbitrary codes/shapes).
- `exactAt_iff_codeTrace`: per-input characterization —
  exactness of an arbitrary coding at `(O, acode, c)` iff its
  traced evaluation returns the evalC value bit with trace
  length equal to the lazy evalC count.
- `exactAt_of_agree_codeTrace`: exactness at `O` transfers to
  `O'` agreeing on the iteC lazy trace (`traceC`, so evalC is
  unchanged) and on the coding's own traced indices — no
  `HasLazyTrace` hypothesis on the coding needed, the trace is
  read off the actual evaluation. Together with sections 14,
  16, 18, 20, 23, 25 this is the traced-prefix stratum in
  factorization form: exactness is a statement about the
  traced queries the coding actually makes. -/

/-- Traced evaluator: mirrors `OEvalnQ`, additionally returning
the list of queried oracle indices, in evaluation order. -/
def evalT (O : Nat → Bool) : Nat → OCode → Nat → Option (Nat × Nat × List Nat)
  | 0, _ => fun _ => none
  | k + 1, .zero => fun n => do
    guard (n ≤ k)
    return (0, 0, [])
  | k + 1, .succ => fun n => do
    guard (n ≤ k)
    return (Nat.succ n, 0, [])
  | k + 1, .left => fun n => do
    guard (n ≤ k)
    return (n.unpair.1, 0, [])
  | k + 1, .right => fun n => do
    guard (n ≤ k)
    return (n.unpair.2, 0, [])
  | k + 1, .query => fun n => do
    guard (n ≤ k)
    return (if O n then 1 else 0, 1, [n])
  | k + 1, .pair cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx, lx) ← evalT O (k + 1) cf n
    let (y, qy, ly) ← evalT O (k + 1) cg n
    return (Nat.pair x y, qx + qy, lx ++ ly)
  | k + 1, .comp cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx, lx) ← evalT O (k + 1) cg n
    let (y, qy, ly) ← evalT O (k + 1) cf x
    return (y, qx + qy, lx ++ ly)
  | k + 1, .prec cf cg => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m =>
      m.casesOn (evalT O (k + 1) cf a) fun y => do
        let (_base, qb, lb) ← evalT O (k + 1) cf a
        let (i, qi, li) ← evalT O k (.prec cf cg) (Nat.pair a y)
        let (z, qz, lz) ← evalT O (k + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz, lb ++ li ++ lz)
  | k + 1, .rfind' cf => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m => do
      let (x, qx, lx) ← evalT O (k + 1) cf (Nat.pair a m)
      if x = 0 then
        return (m, qx, lx)
      else do
        let (res, qr, lr) ← evalT O k (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr, lx ++ lr)

/-- Traced evaluations project to `OEvalnQ` evaluations, with
trace length the query count. -/
theorem evalT_spec : ∀ (F : Nat) (O : Nat → Bool) (P : OCode) (n z q : Nat)
    (l : List Nat),
    evalT O F P n = some (z, q, l) →
    OEvalnQ O F P n = some (z, q) ∧ l.length = q := by
  intro F
  induction F with
  | zero => intro O P n z q l h; simp [evalT] at h
  | succ k ihk =>
    intro O P
    induction P with
    | zero =>
      intro n z q l h
      by_cases hx : n ≤ k <;> simp [evalT, OEvalnQ, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | succ =>
      intro n z q l h
      by_cases hx : n ≤ k <;> simp [evalT, OEvalnQ, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | left =>
      intro n z q l h
      by_cases hx : n ≤ k <;> simp [evalT, OEvalnQ, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | right =>
      intro n z q l h
      by_cases hx : n ≤ k <;> simp [evalT, OEvalnQ, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | query =>
      intro n z q l h
      by_cases hx : n ≤ k <;> simp [evalT, OEvalnQ, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | pair cf cg ihf ihg =>
      intro n z q l h
      by_cases hx : n ≤ k
      · cases hcf : evalT O (k + 1) cf n with
        | none => simp [evalT, hx, hcf] at h
        | some p =>
          obtain ⟨u, qu, lu⟩ := p
          cases hcg : evalT O (k + 1) cg n with
          | none => simp [evalT, hx, hcf, hcg] at h
          | some p2 =>
            obtain ⟨v, qv, lv⟩ := p2
            obtain ⟨h1, hl1⟩ := ihf n u qu lu hcf
            obtain ⟨h2, hl2⟩ := ihg n v qv lv hcg
            simp [evalT, OEvalnQ, hx, hcf, hcg] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨by simp [OEvalnQ, hx, h1, h2],
              by simp [List.length_append, hl1, hl2]⟩
      · simp [evalT, hx] at h
    | comp cf cg ihf ihg =>
      intro n z q l h
      by_cases hx : n ≤ k
      · cases hcg : evalT O (k + 1) cg n with
        | none => simp [evalT, hx, hcg] at h
        | some p =>
          obtain ⟨u, qu, lu⟩ := p
          cases hcf : evalT O (k + 1) cf u with
          | none => simp [evalT, hx, hcg, hcf] at h
          | some p2 =>
            obtain ⟨v, qv, lv⟩ := p2
            obtain ⟨h1, hl1⟩ := ihg n u qu lu hcg
            obtain ⟨h2, hl2⟩ := ihf u v qv lv hcf
            simp [evalT, OEvalnQ, hx, hcg, hcf] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨by simp [OEvalnQ, hx, h1, h2],
              by simp [List.length_append, hl1, hl2]⟩
      · simp [evalT, hx] at h
    | prec cf cg ihf ihg =>
      intro n z q l h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      by_cases hx : Nat.pair a m ≤ k
      · simp only [evalT, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
          Option.map_bind] at h
        cases m with
        | zero =>
          cases hcf : evalT O (k + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb, lb⟩ := p
            obtain ⟨h1, hl1⟩ := ihf a base qb lb hcf
            simp [evalT, OEvalnQ, hx, hcf] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨by simp [OEvalnQ, hx, h1], by simpa using hl1⟩
        | succ m' =>
          cases hcf : evalT O (k + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb, lb⟩ := p
            cases hprec : evalT O k (.prec cf cg) (Nat.pair a m') with
            | none => simp [hcf, hprec] at h
            | some pp =>
              obtain ⟨i, qi, li⟩ := pp
              cases hcg : evalT O (k + 1) cg (Nat.pair a (Nat.pair m' i)) with
              | none => simp [hcf, hprec, hcg] at h
              | some p3 =>
                obtain ⟨z', qz, lz⟩ := p3
                obtain ⟨h1, hl1⟩ := ihf a base qb lb hcf
                obtain ⟨h2, hl2⟩ := ihk O (.prec cf cg) (Nat.pair a m') i qi li
                  hprec
                obtain ⟨h3, hl3⟩ := ihg (Nat.pair a (Nat.pair m' i)) z' qz lz hcg
                simp [evalT, OEvalnQ, hx, hcf, hprec, hcg] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨by simp [OEvalnQ, hx, h1, h2, h3],
                  by simp [List.length_append, hl1, hl2, hl3]; omega⟩
      · simp [evalT, hx] at h
    | rfind' cf ihf =>
      intro n z q l h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      by_cases hx : Nat.pair a m ≤ k
      · cases hcf : evalT O (k + 1) cf (Nat.pair a m) with
        | none => simp [evalT, hx, hcf] at h
        | some p =>
          obtain ⟨u, qu, lu⟩ := p
          cases u with
          | zero =>
            obtain ⟨h1, hl1⟩ := ihf (Nat.pair a m) 0 qu lu hcf
            simp [evalT, OEvalnQ, hx, hcf, Nat.unpaired] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨by simp [OEvalnQ, hx, h1], by simpa using hl1⟩
          | succ u' =>
            cases hrec : evalT O k (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [evalT, hx, hcf, hrec, Nat.unpaired] at h
            | some p3 =>
              obtain ⟨res, qr, lr⟩ := p3
              obtain ⟨h1, hl1⟩ := ihf (Nat.pair a m) (u' + 1) qu lu hcf
              obtain ⟨h2, hl2⟩ := ihk O (.rfind' cf) (Nat.pair a (m + 1))
                res qr lr hrec
              simp [evalT, OEvalnQ, hx, hcf, hrec, Nat.unpaired] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨by simp [OEvalnQ, hx, h1, h2],
                by simp [List.length_append, hl1, hl2]⟩
      · simp [evalT, hx] at h

/-- Every successful `OEvalnQ` evaluation has a traced
evaluation (read the trace off the factorization tree). -/
theorem evalT_of_some : ∀ (F : Nat) (O : Nat → Bool) (P : OCode) (n z q : Nat),
    OEvalnQ O F P n = some (z, q) →
    ∃ l : List Nat, evalT O F P n = some (z, q, l) := by
  intro F
  induction F with
  | zero => intro O P n z q h; simp [OEvalnQ] at h
  | succ k ihk =>
    intro O P
    induction P with
    | zero =>
      intro n z q h
      by_cases hx : n ≤ k <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp [evalT, hx]⟩
    | succ =>
      intro n z q h
      by_cases hx : n ≤ k <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp [evalT, hx]⟩
    | left =>
      intro n z q h
      by_cases hx : n ≤ k <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp [evalT, hx]⟩
    | right =>
      intro n z q h
      by_cases hx : n ≤ k <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp [evalT, hx]⟩
    | query =>
      intro n z q h
      by_cases hx : n ≤ k <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[n], by simp [evalT, hx]⟩
    | pair cf cg ihf ihg =>
      intro n z q h
      by_cases hx : n ≤ k
      · cases hcf : OEvalnQ O (k + 1) cf n with
        | none => simp [OEvalnQ, hx, hcf] at h
        | some p =>
          obtain ⟨u, qu⟩ := p
          cases hcg : OEvalnQ O (k + 1) cg n with
          | none => simp [OEvalnQ, hx, hcf, hcg] at h
          | some p2 =>
            obtain ⟨v, qv⟩ := p2
            obtain ⟨lu, hlu⟩ := ihf n u qu hcf
            obtain ⟨lv, hlv⟩ := ihg n v qv hcg
            simp [OEvalnQ, hx, hcf, hcg] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨lu ++ lv, by simp [evalT, hx, hlu, hlv]⟩
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro n z q h
      by_cases hx : n ≤ k
      · cases hcg : OEvalnQ O (k + 1) cg n with
        | none => simp [OEvalnQ, hx, hcg] at h
        | some p =>
          obtain ⟨u, qu⟩ := p
          cases hcf : OEvalnQ O (k + 1) cf u with
          | none => simp [OEvalnQ, hx, hcg, hcf] at h
          | some p2 =>
            obtain ⟨v, qv⟩ := p2
            obtain ⟨lu, hlu⟩ := ihg n u qu hcg
            obtain ⟨lv, hlv⟩ := ihf u v qv hcf
            simp [OEvalnQ, hx, hcg, hcf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨lu ++ lv, by simp [evalT, hx, hlu, hlv]⟩
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro n z q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      by_cases hx : Nat.pair a m ≤ k
      · simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
          Option.map_bind] at h
        cases m with
        | zero =>
          cases hcf : OEvalnQ O (k + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            obtain ⟨lb, hlb⟩ := ihf a base qb hcf
            have hcomp : (base, qb) = (z, q) := by
              simpa [hcf] using h
            obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
            exact ⟨lb, by simp [evalT, hx, hlb]⟩
        | succ m' =>
          cases hcf : OEvalnQ O (k + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            cases hprec : OEvalnQ O k (.prec cf cg) (Nat.pair a m') with
            | none => simp [hcf, hprec] at h
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              cases hcg : OEvalnQ O (k + 1) cg
                  (Nat.pair a (Nat.pair m' i)) with
              | none => simp [hcf, hprec, hcg] at h
              | some p3 =>
                obtain ⟨z', qz⟩ := p3
                obtain ⟨lb, hlb⟩ := ihf a base qb hcf
                obtain ⟨li, hli⟩ := ihk O (.prec cf cg) (Nat.pair a m') i qi
                  hprec
                obtain ⟨lz, hlz⟩ := ihg (Nat.pair a (Nat.pair m' i)) z' qz hcg
                have hcomp : (z', qb + qi + qz) = (z, q) := by
                  simpa [hcf, hprec, hcg] using h
                obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
                exact ⟨lb ++ li ++ lz, by simp [evalT, hx, hlb, hli, hlz]⟩
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro n z q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      by_cases hx : Nat.pair a m ≤ k
      · simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
          Option.map_bind] at h
        cases hcf : OEvalnQ O (k + 1) cf (Nat.pair a m) with
        | none => simp [hcf] at h
        | some p =>
          obtain ⟨u, qu⟩ := p
          cases u with
          | zero =>
            obtain ⟨lu, hlu⟩ := ihf (Nat.pair a m) 0 qu hcf
            have hcomp : (m, qu) = (z, q) := by
              simpa [hcf] using h
            obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
            exact ⟨lu, by simp [evalT, hx, hlu, Nat.unpaired]⟩
          | succ u' =>
            cases hrec : OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [hcf, hrec] at h
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              obtain ⟨lu, hlu⟩ := ihf (Nat.pair a m) (u' + 1) qu hcf
              obtain ⟨lr, hlr⟩ := ihk O (.rfind' cf) (Nat.pair a (m + 1))
                res qr hrec
              have hcomp : (res, qu + qr) = (z, q) := by
                simpa [hcf, hrec] using h
              obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
              exact ⟨lu ++ lr, by simp [evalT, hx, hlu, hlr, Nat.unpaired]⟩
      · simp [OEvalnQ, hx] at h

/-- Traced-prefix agreement: evaluations are unchanged by
oracle changes agreeing on the traced indices. -/
theorem evalT_agree : ∀ (F : Nat) (O O' : Nat → Bool) (P : OCode)
    (n z q : Nat) (l : List Nat),
    evalT O F P n = some (z, q, l) →
    (∀ k ∈ l, O' k = O k) →
    evalT O' F P n = some (z, q, l) := by
  intro F
  induction F with
  | zero => intro O O' P n z q l h; simp [evalT] at h
  | succ k ihk =>
    intro O O' P
    induction P with
    | zero =>
      intro n z q l h hag
      by_cases hx : n ≤ k <;> simp [evalT, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | succ =>
      intro n z q l h hag
      by_cases hx : n ≤ k <;> simp [evalT, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | left =>
      intro n z q l h hag
      by_cases hx : n ≤ k <;> simp [evalT, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | right =>
      intro n z q l h hag
      by_cases hx : n ≤ k <;> simp [evalT, hx] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    | query =>
      intro n z q l h hag
      by_cases hx : n ≤ k
      · simp only [evalT, hx, guard_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hOn : O' n = O n := hag n (by simp)
        simp [evalT, hx, hOn]
      · simp [evalT, hx] at h
    | pair cf cg ihf ihg =>
      intro n z q l h hag
      by_cases hx : n ≤ k
      · cases hcf : evalT O (k + 1) cf n with
        | none => simp [evalT, hx, hcf] at h
        | some p =>
          obtain ⟨u, qu, lu⟩ := p
          cases hcg : evalT O (k + 1) cg n with
          | none => simp [evalT, hx, hcf, hcg] at h
          | some p2 =>
            obtain ⟨v, qv, lv⟩ := p2
            have hcomp : (Nat.pair u v, qu + qv, lu ++ lv) = (z, q, l) := by
              simpa [evalT, hx, hcf, hcg] using h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
            have hf' := ihf n u qu lu hcf
              (fun j hj => hag j (List.mem_append_left _ hj))
            have hg' := ihg n v qv lv hcg
              (fun j hj => hag j (List.mem_append_right _ hj))
            simp [evalT, hx, hf', hg']
      · simp [evalT, hx] at h
    | comp cf cg ihf ihg =>
      intro n z q l h hag
      by_cases hx : n ≤ k
      · cases hcg : evalT O (k + 1) cg n with
        | none => simp [evalT, hx, hcg] at h
        | some p =>
          obtain ⟨u, qu, lu⟩ := p
          cases hcf : evalT O (k + 1) cf u with
          | none => simp [evalT, hx, hcg, hcf] at h
          | some p2 =>
            obtain ⟨v, qv, lv⟩ := p2
            have hcomp : (v, qu + qv, lu ++ lv) = (z, q, l) := by
              simpa [evalT, hx, hcg, hcf] using h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
            have hg' := ihg n u qu lu hcg
              (fun j hj => hag j (List.mem_append_left _ hj))
            have hf' := ihf u v qv lv hcf
              (fun j hj => hag j (List.mem_append_right _ hj))
            simp [evalT, hx, hg', hf']
      · simp [evalT, hx] at h
    | prec cf cg ihf ihg =>
      intro n z q l h hag
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      by_cases hx : Nat.pair a m ≤ k
      · simp only [evalT, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
          Option.map_bind] at h
        cases m with
        | zero =>
          cases hcf : evalT O (k + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb, lb⟩ := p
            have hcomp : (base, qb, lb) = (z, q, l) := by
              simpa [hcf] using h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
            have hf' := ihf a _ _ _ hcf hag
            simp [evalT, hx, hf']
        | succ m' =>
          cases hcf : evalT O (k + 1) cf a with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨base, qb, lb⟩ := p
            cases hprec : evalT O k (.prec cf cg) (Nat.pair a m') with
            | none => simp [hcf, hprec] at h
            | some pp =>
              obtain ⟨i, qi, li⟩ := pp
              cases hcg : evalT O (k + 1) cg (Nat.pair a (Nat.pair m' i)) with
              | none => simp [hcf, hprec, hcg] at h
              | some p3 =>
                obtain ⟨z', qz, lz⟩ := p3
                have hcomp : (z', qb + qi + qz, lb ++ li ++ lz) = (z, q, l) := by
                  simpa [hcf, hprec, hcg] using h
                have hmem : ∀ j ∈ lb ++ li ++ lz, O' j = O j := by
                  intro j hj
                  apply hag j
                  have h2 : lb ++ li ++ lz = l :=
                    congrArg Prod.snd (congrArg Prod.snd hcomp)
                  rw [← h2]
                  exact hj
                have hf' := ihf a base qb lb hcf
                  (fun j hj => hmem j (by simp [hj]))
                have hrec' := ihk O O' (.prec cf cg) (Nat.pair a m') i qi li
                  hprec (fun j hj => hmem j (by simp [hj]))
                have hg' := ihg (Nat.pair a (Nat.pair m' i)) z' qz lz hcg
                  (fun j hj => hmem j (by simp [hj]))
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
                simp [evalT, hx, hf', hrec', hg']
      · simp [evalT, hx] at h
    | rfind' cf ihf =>
      intro n z q l h hag
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      by_cases hx : Nat.pair a m ≤ k
      · cases hcf : evalT O (k + 1) cf (Nat.pair a m) with
        | none => simp [evalT, hx, hcf, Nat.unpaired] at h
        | some p =>
          obtain ⟨u, qu, lu⟩ := p
          cases u with
          | zero =>
            have hcomp : (m, qu, lu) = (z, q, l) := by
              simpa [evalT, hx, hcf, Nat.unpaired] using h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
            have hf' := ihf (Nat.pair a m) 0 q l hcf hag
            simp [evalT, hx, hf', Nat.unpaired]
          | succ u' =>
            cases hrec : evalT O k (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [evalT, hx, hcf, hrec, Nat.unpaired] at h
            | some p3 =>
              obtain ⟨res, qr, lr⟩ := p3
              have hcomp : (res, qu + qr, lu ++ lr) = (z, q, l) := by
                simpa [evalT, hx, hcf, hrec, Nat.unpaired] using h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
              have hf' := ihf (Nat.pair a m) (u' + 1) qu lu hcf
                (fun j hj => hag j (List.mem_append_left _ hj))
              have hrec' := ihk O O' (.rfind' cf) (Nat.pair a (m + 1))
                res qr lr hrec
                (fun j hj => hag j (List.mem_append_right _ hj))
              simp [evalT, hx, hf', hrec', Nat.unpaired]
      · simp [evalT, hx] at h

/-- Per-input characterization for arbitrary codings:
exactness iff the traced evaluation returns the value bit
with trace length the lazy count (chosen-branch queries
only, by the traced-prefix agreement reading). -/
theorem exactAt_iff_codeTrace {code : Nat → Circ → OCode}
    {O : Nat → Bool} {acode : Nat} {c : Circ} :
    ExactAt (code acode c) O acode c ↔
    ∃ F z q l, evalT O F (code acode c) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) c).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) c).2.1 := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨l, hl⟩ := evalT_of_some F O _ 0 _ _ hF
    obtain ⟨_, hlen⟩ := evalT_spec F O _ 0 _ _ _ hl
    exact ⟨F, _, _, l, hl, rfl, hlen⟩
  · rintro ⟨F, z, q, l, hl, rfl, hlen⟩
    obtain ⟨h1, hlen2⟩ := evalT_spec F O _ 0 _ _ _ hl
    exact ⟨F, by rw [h1, ← hlen2, hlen]⟩

/-- Exactness transfer for arbitrary codings (no
`HasLazyTrace` hypothesis): agreement on the lazy `traceC` of
the circuit and on the coding's own traced indices preserves
exactness at an `iteC` node. -/
theorem exactAt_of_agree_codeTrace {code : Nat → Circ → OCode}
    {O O' : Nat → Bool} {acode : Nat} {cond x y : Circ}
    {F z q : Nat} {l : List Nat}
    (hT : evalT O F (code acode (.iteC cond x y)) 0 = some (z, q, l))
    (hz : z = (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0))
    (hlen : l.length = (evalC O (assign acode) (.iteC cond x y)).2.1)
    (hC : ∀ k ∈ traceC O (assign acode) (.iteC cond x y), O' k = O k)
    (hL : ∀ k ∈ l, O' k = O k) :
    ExactAt (code acode (.iteC cond x y)) O' acode (.iteC cond x y) := by
  have hev := (evalC_trace_eq_of_agreeTrace (.iteC cond x y) O (assign acode)
    O' (assign acode) hC (fun k _ => rfl)).1
  have hT' := evalT_agree F O O' _ 0 z q l hT hL
  obtain ⟨h1, hlen2⟩ := evalT_spec F O' _ 0 z q l hT'
  refine ⟨F, ?_⟩
  rw [h1, hz, hev, ← hlen2, hlen]

/-! ## 27. (loop_bridgecoding_11, Task 1b) Index-selective exotic coding beyond the routed class

Non-compositional selector: the coding inspects a whole-circuit
index (`encode` of the `iteC` node, computed query-freely as a
Nat function — the coding function itself is arbitrary Lean
code on `Circ`) and parity-selects between `lazySelCode`
(loop_09, exact unconditionally given exact subcodes) and the
prec selector class (loop_05). Index-dependent routing in the
spirit of loop_07 `condRoute_counterexample`, but now both
arms are full selectors and exactness is characterized:

`indexSelCode_exact_iff`: given exact subcodes, the
index-selected coding is lazy-exact at the node iff the index
is even, or the cond is false, or the else-branch lazy count
vanishes — the prec arm's leak condition appears exactly on
the odd indices. Corollary `indexSel_encode_exact_iff`
instantiates the index at `encode (.iteC cond x y)`. -/

/-- Prec-selector exactness assembly (the odd arm of the
index-selective coding): exact when cond is false or the
else-branch count vanishes. -/
theorem precSelCode_exact_of {cc xc yc : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hx : ExactAt xc O acode x)
    (hy : ExactAt yc O acode y)
    (hcondor : (evalC O (assign acode) cond).1 = false
      ∨ (evalC O (assign acode) y).2.1 = 0) :
    ExactAt (precSelCode cc xc yc) O acode (.iteC cond x y) := by
  obtain ⟨Fc, hcF⟩ := hc
  obtain ⟨Fx, hxF⟩ := hx
  obtain ⟨Fy, hyF⟩ := hy
  set Fbig := max (max Fc Fx) Fy + 10 with hFbigdef
  have hcF' := OEvalnQ_mono Fc Fbig (by omega) cc 0 O _ hcF
  have hxF' := OEvalnQ_mono Fx Fbig (by omega) xc 0 O _ hxF
  have hyF' := OEvalnQ_mono Fy Fbig (by omega) yc 0 O _ hyF
  have hpair : OEvalnQ O Fbig (.pair .zero cc) 0
      = some (Nat.pair 0
          (if (evalC O (assign acode) cond).1 then 1 else 0),
        (evalC O (assign acode) cond).2.1) := by
    have h1 := OEvalnQ_pair_some O Fbig (by omega) .zero cc 0 _ _ _ _
      (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega)) hcF'
    simpa using h1
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  have hfalse : (evalC O (assign acode) cond).1 = false →
      ExactAt (precSelCode cc xc yc) O acode (.iteC cond x y) := by
    intro hc0f
    have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
      simp [hc0f]
    have hprec : OEvalnQ O Fbig (.prec yc (.comp xc .zero)) (Nat.pair 0 0)
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) y).2.1) :=
      OEvalnQ_prec_zero_some O (Fbig - 1) yc (.comp xc .zero) 0 _ _
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (OEvalnQ_mono Fy Fbig (by omega) yc 0 O _ hyF)
    refine ⟨Fbig, ?_⟩
    have hwhole := OEvalnQ_comp_some O Fbig (by omega) _ _ 0 _ _ _ _
      (by omega)
      (by have e : Nat.pair 0
            (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
            rw [show (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 from
              by simp [hc0f]]
            rfl
          omega)
      hpair (by rw [hcv]; exact hprec)
    show OEvalnQ O Fbig (.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)) 0 = _
    rw [hwhole]
    simp [evalC_iteC, hc0f]
  rcases hcondor with hc0f | hqy0
  · exact hfalse hc0f
  · by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
        simp [hc0]
      have hyF0 : OEvalnQ O Fbig yc 0
          = some ((if (evalC O (assign acode) y).1 then 1 else 0), 0) := by
        rw [hqy0] at hyF'
        exact hyF'
      have hpairStep : Nat.pair 0 (Nat.pair 0
            (if (evalC O (assign acode) y).1 then 1 else 0)) ≤ 1 := by
        cases h : (evalC O (assign acode) y).1 <;> simp [h] <;> decide
      have hstep : OEvalnQ O Fbig (.comp xc .zero) (Nat.pair 0 (Nat.pair 0
            (if (evalC O (assign acode) y).1 then 1 else 0)))
          = some ((if (evalC O (assign acode) x).1 then 1 else 0),
            (evalC O (assign acode) x).2.1) := by
        have h1 := OEvalnQ_comp_some O Fbig (by omega) xc .zero
          (Nat.pair 0 (Nat.pair 0
            (if (evalC O (assign acode) y).1 then 1 else 0))) 0 _ _
          (evalC O (assign acode) x).2.1 (by omega) (by omega)
          (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hxF'
        simpa using h1
      have hprec : OEvalnQ O Fbig (.prec yc (.comp xc .zero)) (Nat.pair 0 1)
          = some ((if (evalC O (assign acode) x).1 then 1 else 0),
            (evalC O (assign acode) x).2.1) := by
        have hfin := OEvalnQ_prec_one_some O (Fbig - 2) yc (.comp xc .zero)
          0 _ 0 _ 0 _ _ (by have e : Nat.pair 0 1 = 1 := rfl; omega) hyF0
          (OEvalnQ_prec_zero_some O (Fbig - 2) yc (.comp xc .zero) 0 _ 0
            (by have e : Nat.pair 0 0 = 0 := rfl; omega)
            (OEvalnQ_mono Fy (Fbig - 1) (by omega) yc 0 O _
              (by rw [hqy0] at hyF; exact hyF)))
          hstep
        have hF'eq : Fbig - 2 + 2 = Fbig := by omega
        rw [hF'eq] at hfin
        simpa [hqy0] using hfin
      refine ⟨Fbig, ?_⟩
      have hwhole := OEvalnQ_comp_some O Fbig (by omega) _ _ 0 _ _ _ _
        (by omega)
        (by have e : Nat.pair 0
              (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
              rw [show (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 from
                by simp [hc0]]
              rfl
            omega)
        hpair (by rw [hcv]; exact hprec)
      show OEvalnQ O Fbig (.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)) 0 = _
      rw [hwhole]
      simp [evalC_iteC, hc0]
    · have hc0f : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      exact hfalse hc0f

/-- Index-selective selector: parity of a whole-circuit index
chooses between the exotic lazy selector and the prec
selector. -/
def indexSelCode (cc X Y : OCode) (idx : Nat) : OCode :=
  if idx % 2 = 0 then lazySelCode cc X Y else precSelCode cc X Y

/-- Exactness characterization for the index-selective
non-compositional coding. -/
theorem indexSelCode_exact_iff {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ} {idx : Nat}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y) :
    ExactAt (indexSelCode cc X Y idx) O acode (.iteC cond x y)
      ↔ idx % 2 = 0 ∨ (evalC O (assign acode) cond).1 = false
        ∨ (evalC O (assign acode) y).2.1 = 0 := by
  by_cases hev : idx % 2 = 0
  · constructor
    · intro _
      exact Or.inl hev
    · intro _
      have e : indexSelCode cc X Y idx = lazySelCode cc X Y := by
        simp [indexSelCode, hev]
      rw [e]
      exact lazySelCode_exact hc hX hY
  · have hodd : ¬ idx % 2 = 0 := hev
    constructor
    · intro hw
      have e : indexSelCode cc X Y idx = precSelCode cc X Y := by
        simp [indexSelCode, hodd]
      rw [e] at hw
      rcases precSel_exact_imp hc hX hY hw with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro hor
      have e : indexSelCode cc X Y idx = precSelCode cc X Y := by
        simp [indexSelCode, hodd]
      rw [e]
      apply precSelCode_exact_of hc hX hY
      rcases hor with h | h | h
      · exact absurd h hodd
      · exact Or.inl h
      · exact Or.inr h

/-- Whole-circuit-index instantiation: the coding inspects
`encode` of the whole `iteC` node (query-free Nat computation
in the coding function) to select the selector mechanism. -/
theorem indexSel_encode_exact_iff {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y) :
    ExactAt (indexSelCode cc X Y (encode (.iteC cond x y))) O acode
        (.iteC cond x y)
      ↔ encode (.iteC cond x y) % 2 = 0
        ∨ (evalC O (assign acode) cond).1 = false
        ∨ (evalC O (assign acode) y).2.1 = 0 :=
  indexSelCode_exact_iff hc hX hY

/-! ## 28. (loop_bridgecoding_11, Task 2) Stage-2 vanish: traced queries on the unchosen branch

`Stage2Vanish S O acode x y`: `S`'s evaluations at the stop
inputs are invariant under oracle changes agreeing on the
chosen branch's lazy trace — semantically, `S` spends no
traced queries depending on the unchosen branch at either stop
input. Results:

- `twoStageRfSel_exact_of_stage2`: stop-exactness + vanish
  give whole-selector exactness (loop_10 backward; vanish is
  not needed for this direction).
- `twoStageRfSel_exact_imp_stage2exact`: whole exactness
  gives stop-exactness (loop_10 forward).
- `stage2Vanish_not_imp_from_exact` (counterexample): vanish
  does NOT follow from whole-selector exactness for arbitrary
  `S`: at the all-true oracle, `S = .comp .query (constNat 2)`
  is stop-exact for `x = oracleLeaf 1` at input 1 by coincidence
  (querying the unchosen leaf index 2, count and value matching
  at this oracle), the whole two-stage selector is exact, yet
  vanish fails (flipping index 2 alone changes `S`). So the
  remaining shape is exactly per-oracle coincidence at the
  stop input; vanish is the correct strengthening, not a
  consequence.
- `twoStageFull_rfCode_precSelProgL`: loop_08 full assembly
  with the concrete rfCode index stage (prec-headed stage 2,
  `leakZeroAt` iff for the whole node). -/

/-- Stage-2 traced-query vanishing on the unchosen branch
(semantic agreement form). -/
def Stage2Vanish (S : OCode) (O : Nat → Bool) (acode : Nat) (x y : Circ) :
    Prop :=
  (∀ (O' : Nat → Bool) (F z q : Nat),
    (∀ k ∈ traceC O (assign acode) x, O' k = O k) →
    OEvalnQ O F S 1 = some (z, q) → OEvalnQ O' F S 1 = some (z, q))
  ∧ (∀ (O' : Nat → Bool) (F z q : Nat),
    (∀ k ∈ traceC O (assign acode) y, O' k = O k) →
    OEvalnQ O F S 0 = some (z, q) → OEvalnQ O' F S 0 = some (z, q))

/-- Backward: stop-exactness (plus vanish, unused here) gives
whole-selector exactness over the concrete rfCode stage. -/
theorem twoStageRfSel_exact_of_stage2 {cc S : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond)
    (hS : ExactAtInput S (if (evalC O (assign acode) cond).1 then 1 else 0)
      O acode (if (evalC O (assign acode) cond).1 then x else y))
    (_hvan : Stage2Vanish S O acode x y) :
    ExactAt (twoStageRfSel cc rfCode S) O acode (.iteC cond x y) :=
  (twoStageRfSel_rfCode_iff hc).mpr hS

/-- Forward: whole-selector exactness gives stop-exactness
(loop_10); vanish is strictly stronger (counterexample next). -/
theorem twoStageRfSel_exact_imp_stage2exact {cc S : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond)
    (hw : ExactAt (twoStageRfSel cc rfCode S) O acode (.iteC cond x y)) :
    ExactAtInput S (if (evalC O (assign acode) cond).1 then 1 else 0)
      O acode (if (evalC O (assign acode) cond).1 then x else y) :=
  (twoStageRfSel_rfCode_iff hc).mp hw

/-- Loop_08 full assembly over the concrete rfCode stage. -/
theorem twoStageFull_rfCode_precSelProgL {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ}
    (hc : ExactAt (progL acode cond) O acode cond) :
    ExactAt (twoStageRfSel (progL acode cond) rfCode (precSelProgL acode x y))
        O acode (.iteC cond x y)
      ↔ leakZeroAt O (assign acode) (.iteC cond x y) := by
  have hcvle : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
    cases (evalC O (assign acode) cond).1 <;> simp
  exact twoStageFull_exact_iff_leakZeroAt hc
    ⟨5, rfind_rfCode_eval O 5 (by norm_num) _ hcvle⟩

/-- COUNTEREXAMPLE: vanish does not follow from stop-exactness
(per-oracle coincidence at the stop input). -/
theorem stage2Vanish_not_imp_from_exact (acode : Nat) :
    ∃ (S cc : OCode),
      ExactAt (twoStageRfSel cc rfCode S) (fun _ => true) acode
          (.iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2))
      ∧ ExactAtInput S 1 (fun _ => true) acode (.oracleLeaf 1)
      ∧ ¬ Stage2Vanish S (fun _ => true) acode (.oracleLeaf 1) (.oracleLeaf 2) := by
  refine ⟨.comp .query (constNat 2), progL acode (.oracleLeaf 0), ?_, ?_, ?_⟩
  · have hcc : ExactAt (progL acode (.oracleLeaf 0)) (fun _ => true) acode
        (.oracleLeaf 0) := by
      obtain ⟨F, hF⟩ := (progL_exact_iff_leakZeroAt (.oracleLeaf 0)
        (fun _ => true) acode).mpr (by simp [leakZeroAt])
      exact ⟨F, hF⟩
    rw [twoStageRfSel_rfCode_iff hcc]
    have hS1 : OEvalnQ (fun _ => true) 5 (.comp .query (constNat 2)) 1
        = some (1, 1) := by
      have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
        (constNat 2) 1 2 1 0 1 (by omega) (by omega)
        (constNat_eval_at 2 5 1 (fun _ => true) (by omega) (by omega)
          (by omega))
        (OEvalnQ_query_some (fun _ => true) 5 (by omega) 2 (by omega))
      simpa using h1
    have hce : (evalC (fun _ => true) (assign acode) (.oracleLeaf 0)).1 = true := by
      simp [evalC]
    simp only [hce, if_true]
    exact ⟨5, by simpa [evalC] using hS1⟩
  · have hS1 : OEvalnQ (fun _ => true) 5 (.comp .query (constNat 2)) 1
        = some (1, 1) := by
      have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
        (constNat 2) 1 2 1 0 1 (by omega) (by omega)
        (constNat_eval_at 2 5 1 (fun _ => true) (by omega) (by omega)
          (by omega))
        (OEvalnQ_query_some (fun _ => true) 5 (by omega) 2 (by omega))
      simpa using h1
    exact ⟨5, by simpa [evalC] using hS1⟩
  · intro hvan
    have hagree : ∀ k ∈ traceC (fun _ => true) (assign acode) (.oracleLeaf 1),
        (fun j => if j = 2 then false else true) k = (fun _ => true) k := by
      intro k hk
      simp only [traceC, List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [hk]
      simp
    have hS1 : OEvalnQ (fun _ => true) 5 (.comp .query (constNat 2)) 1
        = some (1, 1) := by
      have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
        (constNat 2) 1 2 1 0 1 (by omega) (by omega)
        (constNat_eval_at 2 5 1 (fun _ => true) (by omega) (by omega)
          (by omega))
        (OEvalnQ_query_some (fun _ => true) 5 (by omega) 2 (by omega))
      simpa using h1
    have hS' := hvan.1 (fun j => if j = 2 then false else true) 5 1 1 hagree hS1
    have hS'0 : OEvalnQ (fun j => if j = 2 then false else true) 5
        (.comp .query (constNat 2)) 1 = some (0, 1) := by
      have h1 := OEvalnQ_comp_some (fun j => if j = 2 then false else true) 5
        (by omega) .query (constNat 2) 1 2 0 0 1 (by omega) (by omega)
        (constNat_eval_at 2 5 1 _ (by omega) (by omega) (by omega))
        (OEvalnQ_query_some (fun j => if j = 2 then false else true) 5
          (by omega) 2 (by omega))
      simpa using h1
    rw [hS'0] at hS'
    exact absurd (congrArg Prod.fst (Option.some.inj hS')) (by decide)

#print axioms evalT_spec
#print axioms evalT_of_some
#print axioms evalT_agree
#print axioms exactAt_iff_codeTrace
#print axioms exactAt_of_agree_codeTrace
#print axioms precSelCode_exact_of
#print axioms indexSelCode_exact_iff
#print axioms indexSel_encode_exact_iff
#print axioms twoStageRfSel_exact_of_stage2
#print axioms twoStageRfSel_exact_imp_stage2exact
#print axioms twoStageFull_rfCode_precSelProgL
#print axioms stage2Vanish_not_imp_from_exact

/-! ## 29. (loop_bridgecoding_12, Task 1) Arbitrary choice-of-two codings: traced characterization and the flip-oracle obstruction

Let `Coding : Circ → OCode` be an arbitrary oracle-independent
coding function (the assignment code `acode` is a fixed
parameter of the input encoding; no compositionality is
assumed beyond value preservation at sufficient fuel,
hypothesized where used as `ExactAt` at the relevant points).

Coded traced queries at a point: the trace list `l` of
`evalT O F (Coding c) 0` at any successful fuel (loop_11
`evalT`): the `OEvalnQ` traced indices of the coding's own
evaluation, in factorization order.

- `exactAt_iff_codeTrace_circ` (per-input characterization,
  loop_11 replayed for `Circ → OCode` codings): exactness at
  `(O, acode, c)` iff the coded traced evaluation returns the
  evalC value bit with trace length the lazy evalC count.
  "Traced queries equal the lazy trace queries" is thus in
  count form: same length (and value); list equality is
  strictly stronger and not claimed (remaining shape:
  reordered/redundant traces of the same length — cf. the
  loop_11 stage-2 coincidence family).
- Flip-oracle obstruction (`not_dependsOnFlip_of_exact`):
  flipping one oracle index `j` outside the lazy trace of the
  `iteC` node leaves `evalC` (hence the lazy bit and count)
  unchanged. So if the coding is exact at both `O` and the
  flip, its evaluation cannot depend on `O j`: value/count
  must agree. Contrapositive reading: at exact points, any
  genuine dependence of the coded evaluation on an
  unchosen-branch answer (an index in `traceC` of the unchosen
  branch but outside the node's lazy trace) is impossible.
- `dependsOnFlip_imp_pos_queries`: such dependence spends at
  least one query (`queries_zero_independent` contrapositive).
- `exact_imp_unchosen_not_depend` (corollary): for a coding
  exact at every oracle, on the then path no index of
  `traceC y` outside the node's lazy trace is flip-depended
  on; symmetrically `exact_imp_unchosenElse_not_depend` on
  the else path for `traceC x`. I.e. exactness forces the
  unchosen traced queries to vanish in dependence form:
  traced indices may be visited redundantly only if the
  result does not depend on their answers. -/

/-- Per-input traced characterization for `Circ → OCode`
codings (loop_11 `exactAt_iff_codeTrace` at fixed `acode`). -/
theorem exactAt_iff_codeTrace_circ {Coding : Circ → OCode}
    {O : Nat → Bool} {acode : Nat} {c : Circ} :
    ExactAt (Coding c) O acode c ↔
    ∃ F z q l, evalT O F (Coding c) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) c).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) c).2.1 :=
  exactAt_iff_codeTrace (code := fun _ c => Coding c) (O := O)
    (acode := acode) (c := c)

/-- Input-general traced characterization (stage-2 form). -/
theorem exactAtInput_iff_codeTrace {P : OCode} {inp : Nat}
    {O : Nat → Bool} {acode : Nat} {c : Circ} :
    ExactAtInput P inp O acode c ↔
    ∃ F z q l, evalT O F P inp = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) c).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) c).2.1 := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨l, hl⟩ := evalT_of_some F O _ _ _ _ hF
    obtain ⟨_, hlen⟩ := evalT_spec F O _ _ _ _ _ hl
    exact ⟨F, _, _, l, hl, rfl, hlen⟩
  · rintro ⟨F, z, q, l, hl, rfl, hlen⟩
    obtain ⟨h1, hlen2⟩ := evalT_spec F O _ _ _ _ _ hl
    exact ⟨F, by rw [h1, ← hlen2, hlen]⟩

/-- Flip one oracle index. -/
def flipAt (O : Nat → Bool) (j : Nat) : Nat → Bool :=
  fun k => if k = j then !(O j) else O k

theorem flipAt_agree_of_ne {O : Nat → Bool} {j k : Nat} (h : k ≠ j) :
    flipAt O j k = O k := by
  simp [flipAt, h]

/-- The coded evaluation at a point depends on oracle index
`j` (flip form): flipping `j` changes the value/count pair at
the same fuel. -/
def CodeDependsOnFlip (code : Nat → Circ → OCode) (O : Nat → Bool)
    (acode : Nat) (c : Circ) (j : Nat) : Prop :=
  ∃ (F z q z' q' : Nat),
    OEvalnQ O F (code acode c) 0 = some (z, q)
    ∧ OEvalnQ (flipAt O j) F (code acode c) 0 = some (z', q')
    ∧ (z, q) ≠ (z', q')

/-- Flip-oracle obstruction: exactness at `O` and at the flip
of an index outside the node's lazy trace forbids dependence
on that index. -/
theorem not_dependsOnFlip_of_exact {code : Nat → Circ → OCode}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ} {j : Nat}
    (hj : j ∉ traceC O (assign acode) (.iteC cond x y))
    (hO : ExactAt (code acode (.iteC cond x y)) O acode (.iteC cond x y))
    (hO' : ExactAt (code acode (.iteC cond x y)) (flipAt O j) acode
      (.iteC cond x y)) :
    ¬ CodeDependsOnFlip code O acode (.iteC cond x y) j := by
  rintro ⟨F, z, q, z', q', h1, h2, hne⟩
  have hagree : ∀ k ∈ traceC O (assign acode) (.iteC cond x y),
      flipAt O j k = O k :=
    fun k hk => flipAt_agree_of_ne (fun hkj => hj (hkj ▸ hk))
  have hev := (evalC_trace_eq_of_agreeTrace (.iteC cond x y) O (assign acode)
    (flipAt O j) (assign acode) hagree (fun k _ => rfl)).1
  obtain ⟨F1, hF1⟩ := hO
  obtain ⟨F2, hF2⟩ := hO'
  set Fmax := max (max F F1) F2 with hFmaxdef
  have h1F := OEvalnQ_mono F Fmax (by omega) _ 0 O _ h1
  have h2F := OEvalnQ_mono F Fmax (by omega) _ 0 (flipAt O j) _ h2
  have hF1F := OEvalnQ_mono F1 Fmax (by omega) _ 0 O _ hF1
  have hF2F := OEvalnQ_mono F2 Fmax (by omega) _ 0 (flipAt O j) _ hF2
  have e1 : (z, q) = ((if (evalC O (assign acode) (.iteC cond x y)).1
        then 1 else 0),
      (evalC O (assign acode) (.iteC cond x y)).2.1) :=
    Option.some.inj (h1F.symm.trans hF1F)
  have e2 : (z', q') = ((if (evalC (flipAt O j) (assign acode)
          (.iteC cond x y)).1 then 1 else 0),
      (evalC (flipAt O j) (assign acode) (.iteC cond x y)).2.1) :=
    Option.some.inj (h2F.symm.trans hF2F)
  rw [hev] at e2
  exact hne (e1.trans e2.symm)

/-- Dependence spends a query (contrapositive of
`queries_zero_independent`). -/
theorem dependsOnFlip_imp_pos_queries {code : Nat → Circ → OCode}
    {O : Nat → Bool} {acode : Nat} {c : Circ} {j : Nat}
    (hdep : CodeDependsOnFlip code O acode c j) :
    ∃ (F z q : Nat), OEvalnQ O F (code acode c) 0 = some (z, q)
      ∧ 1 ≤ q := by
  obtain ⟨F, z, q, z', q', h1, h2, hne⟩ := hdep
  refine ⟨F, z, q, h1, ?_⟩
  by_contra hlt
  push_neg at hlt
  have hq0 : q = 0 := by omega
  rw [hq0] at h1
  have hsame := queries_zero_independent F (code acode c) 0 O z h1
    (flipAt O j)
  have heq : (z, q) = (z', q') := by
    rw [hq0]
    exact Option.some.inj (hsame.symm.trans h2)
  exact hne heq

/-- Unchosen-dependence vanishing on the then path: a coding
exact at every oracle never flip-depends on an else-branch
traced index outside the node's lazy trace. -/
theorem exact_imp_unchosen_not_depend {code : Nat → Circ → OCode}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ} {j : Nat}
    (hex : ∀ O' : Nat → Bool,
      ExactAt (code acode (.iteC cond x y)) O' acode (.iteC cond x y))
    (hjx : j ∉ traceC O (assign acode) (.iteC cond x y))
    (hcond : (evalC O (assign acode) cond).1 = true) :
    ¬ CodeDependsOnFlip code O acode (.iteC cond x y) j := by
  have hj : j ∉ traceC O (assign acode) (.iteC cond x y) := hjx
  exact not_dependsOnFlip_of_exact hj (hex O) (hex (flipAt O j))

/-- Unchosen-dependence vanishing on the else path. -/
theorem exact_imp_unchosenElse_not_depend {code : Nat → Circ → OCode}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ} {j : Nat}
    (hex : ∀ O' : Nat → Bool,
      ExactAt (code acode (.iteC cond x y)) O' acode (.iteC cond x y))
    (hjc : j ∉ traceC O (assign acode) (.iteC cond x y))
    (hcond : (evalC O (assign acode) cond).1 = false) :
    ¬ CodeDependsOnFlip code O acode (.iteC cond x y) j := by
  exact not_dependsOnFlip_of_exact hjc (hex O) (hex (flipAt O j))

/-! ## 30. (loop_bridgecoding_12, Task 1b) Construction side: banked selectors satisfy the traced characterization

Corollaries only (cite loop_08–11 theorems, via
`exactAt_iff_codeTrace` / `exactAtInput_iff_codeTrace`):

- `lazySelCode_codeTrace` (loop_09 `lazySelCode_exact`,
  choiceCode inside): the exotic selector's coded traced
  evaluation returns the node bit with trace length the lazy
  count, given exact subcodes.
- `choiceCode_codeTrace_at_stop`: `choiceCode X Y` at stop
  input 1 (resp. 0) satisfies the input characterization for
  `x` (resp. `y`) given subcode exactness (loop_09
  `choiceCode_eval1/0`).
- `rfindSelLeaf_codeTrace` (loop_06 `rfindSelLeaf_exactAt`,
  leaf cond/branches).
- `routedSelCode2_codeTrace` (loop_10
  `routedGen2_exact_iff_at`): under `RoutedArmExactGen2`.
- `twoStageRfSel_choice_codeTrace` (loop_10
  `twoStageRfSel_choice_exact`): rfind-headed general-branch
  selector. -/

theorem lazySelCode_codeTrace {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y) :
    ∃ F z q l, evalT O F (lazySelCode cc X Y) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) (.iteC cond x y)).2.1 :=
  (exactAt_iff_codeTrace (code := fun _ _ => lazySelCode cc X Y)).mp (lazySelCode_exact hc hX hY)

theorem choiceCode_codeTrace_at_stop1 {X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (hX : ExactAt X O acode x) :
    ∃ F z q l, evalT O F (choiceCode X Y) 1 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) x).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) x).2.1 :=
  exactAtInput_iff_codeTrace.mp (choiceCode_eval1 hX)

theorem choiceCode_codeTrace_at_stop0 {X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (hY : ExactAt Y O acode y) :
    ∃ F z q l, evalT O F (choiceCode X Y) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) y).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) y).2.1 :=
  exactAtInput_iff_codeTrace.mp (choiceCode_eval0 hY)

theorem rfindSelLeaf_codeTrace (O : Nat → Bool) (acode c0 c1 c2 : Nat) :
    ∃ F z q l, evalT O F (rfindSelLeaf c0 c1 c2) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode)
          (.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2))).1
          then 1 else 0)
      ∧ l.length = (evalC O (assign acode)
          (.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2))).2.1 :=
  (exactAt_iff_codeTrace (code := fun _ _ => rfindSelLeaf c0 c1 c2)).mp (rfindSelLeaf_exactAt O acode c0 c1 c2)

theorem routedSelCode2_codeTrace {ct route B0 B1 : OCode}
    {A m' : Nat → Nat → Nat} {O : Nat → Bool} {acode : Nat}
    {cond x y : Circ}
    (hct : ∃ F, OEvalnQ O F ct 0
      = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
          (evalC O (assign acode) cond).2.1,
        (evalC O (assign acode) cond).2.1))
    (hroute : ∃ F, OEvalnQ O F route
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
        (evalC O (assign acode) cond).2.1)
      = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1)
          (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
            (evalC O (assign acode) cond).2.1), 0))
    (hArm : RoutedArmExactGen2 A m' B0 B1 O acode cond x y) :
    ∃ F z q l, evalT O F (routedSelCode2 ct route B0 B1) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) (.iteC cond x y)).2.1 :=
  (exactAt_iff_codeTrace (code := fun _ _ => routedSelCode2 ct route B0 B1)).mp ((routedGen2_exact_iff_at hct hroute).mpr hArm)

theorem twoStageRfSel_choice_codeTrace {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y) :
    ∃ F z q l,
      evalT O F (twoStageRfSel cc rfCode (choiceCode X Y)) 0 = some (z, q, l)
      ∧ z = (if (evalC O (assign acode) (.iteC cond x y)).1 then 1 else 0)
      ∧ l.length = (evalC O (assign acode) (.iteC cond x y)).2.1 :=
  (exactAt_iff_codeTrace (code := fun _ _ => twoStageRfSel cc rfCode (choiceCode X Y))).mp (twoStageRfSel_choice_exact hc hX hY)

#print axioms exactAt_iff_codeTrace_circ
#print axioms exactAtInput_iff_codeTrace
#print axioms not_dependsOnFlip_of_exact
#print axioms dependsOnFlip_imp_pos_queries
#print axioms exact_imp_unchosen_not_depend
#print axioms exact_imp_unchosenElse_not_depend
#print axioms lazySelCode_codeTrace
#print axioms choiceCode_codeTrace_at_stop1
#print axioms choiceCode_codeTrace_at_stop0
#print axioms rfindSelLeaf_codeTrace
#print axioms routedSelCode2_codeTrace
#print axioms twoStageRfSel_choice_codeTrace

/-! ## 31. (loop_bridgecoding_13, Task 1) List equality vs count equality: separation

Loop_11/12 characterization is in count form (trace length =
lazy count). List form would say: exactness iff the coded
trace list equals `traceC` exactly. That strengthening is
FALSE in general (separation, this section):

- `evalT_mono_ge`: traced evaluations persist upward in fuel
  with the same trace list (induction on fuel/code).
- `evalT_unique`: trace list is fuel-independent at the same
  result (corollary at `max` fuel).
- `ListExactAt P O acode c`: traced eval returning bit and
  count with trace list exactly `traceC`.
- `listExactAt_imp_exactAt`: list-exact ⇒ exact.
- `exactAt_not_imp_listExactAt` (COUNTEREXAMPLE): the coding
  `.comp .query (.comp .query (constNat 1))` at the all-true
  oracle on `.iteC (.oracleLeaf 0) (.oracleLeaf 1)
  (.oracleLeaf 2))` is exact (value 1, count 2 = lazy count)
  but its trace list is `[1, 1] ≠ [0, 1] = traceC` at every
  fuel: it queries index 1 twice, same count, different
  indices. Count-level exactness is strictly weaker than
  list-level exactness; remaining shape = equal-length traces
  with different index multisets/orderings (per-oracle
  coincidence family). -/

/-- Traced evaluations persist upward in fuel, same list. -/
theorem evalT_mono_ge : ∀ (F : Nat) (O : Nat → Bool) (P : OCode)
    (n z q : Nat) (l : List Nat),
    evalT O F P n = some (z, q, l) →
    ∀ F' : Nat, F ≤ F' → evalT O F' P n = some (z, q, l) := by
  intro F
  induction F with
  | zero => intro O P n z q l h; simp [evalT] at h
  | succ k ihk =>
    intro O P
    induction P with
    | zero =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · simp [evalT, hx] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [evalT, show n ≤ k' by omega]
        · simp [evalT, hx] at h
    | succ =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · simp [evalT, hx] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [evalT, show n ≤ k' by omega]
        · simp [evalT, hx] at h
    | left =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · simp [evalT, hx] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [evalT, show n ≤ k' by omega]
        · simp [evalT, hx] at h
    | right =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · simp [evalT, hx] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [evalT, show n ≤ k' by omega]
        · simp [evalT, hx] at h
    | query =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · simp [evalT, hx] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [evalT, show n ≤ k' by omega]
        · simp [evalT, hx] at h
    | pair cf cg ihf ihg =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · cases hcf : evalT O (k + 1) cf n with
          | none => simp [evalT, hx, hcf] at h
          | some p =>
            obtain ⟨u, qu, lu⟩ := p
            cases hcg : evalT O (k + 1) cg n with
            | none => simp [evalT, hx, hcf, hcg] at h
            | some p2 =>
              obtain ⟨v, qv, lv⟩ := p2
              have hf' := ihf n u qu lu hcf (k' + 1) (by omega)
              have hg' := ihg n v qv lv hcg (k' + 1) (by omega)
              simp [evalT, hx, hcf, hcg] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp [evalT, show n ≤ k' by omega, hf', hg']
        · simp [evalT, hx] at h
    | comp cf cg ihf ihg =>
      intro n z q l h F' hF'
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : n ≤ k
        · cases hcg : evalT O (k + 1) cg n with
          | none => simp [evalT, hx, hcg] at h
          | some p =>
            obtain ⟨u, qu, lu⟩ := p
            cases hcf : evalT O (k + 1) cf u with
            | none => simp [evalT, hx, hcg, hcf] at h
            | some p2 =>
              obtain ⟨v, qv, lv⟩ := p2
              have hg' := ihg n u qu lu hcg (k' + 1) (by omega)
              have hf' := ihf u v qv lv hcf (k' + 1) (by omega)
              simp [evalT, hx, hcg, hcf] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp [evalT, show n ≤ k' by omega, hg', hf']
        · simp [evalT, hx] at h
    | prec cf cg ihf ihg =>
      intro n z q l h F' hF'
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : Nat.pair a m ≤ k
        · simp only [evalT, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          cases m with
          | zero =>
            cases hcf : evalT O (k + 1) cf a with
            | none => simp [hcf] at h
            | some p =>
              obtain ⟨base, qb, lb⟩ := p
              have hf' := ihf a base qb lb hcf (k' + 1) (by omega)
              have hcomp : (base, qb, lb) = (z, q, l) := by
                simpa [hcf] using h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
              simp [evalT, show Nat.pair a 0 ≤ k' by omega, hf']
          | succ m' =>
            cases hcf : evalT O (k + 1) cf a with
            | none => simp [hcf] at h
            | some p =>
              obtain ⟨base, qb, lb⟩ := p
              cases hprec : evalT O k (.prec cf cg) (Nat.pair a m') with
              | none => simp [hcf, hprec] at h
              | some pp =>
                obtain ⟨i, qi, li⟩ := pp
                cases hcg : evalT O (k + 1) cg
                    (Nat.pair a (Nat.pair m' i)) with
                | none => simp [hcf, hprec, hcg] at h
                | some p3 =>
                  obtain ⟨z', qz, lz⟩ := p3
                  have hf' := ihf a base qb lb hcf (k' + 1) (by omega)
                  have hrec' := ihk O (.prec cf cg) (Nat.pair a m') i qi li
                    hprec k' (by omega)
                  have hg' := ihg (Nat.pair a (Nat.pair m' i)) z' qz lz hcg
                    (k' + 1) (by omega)
                  have hcomp : (z', qb + qi + qz, lb ++ li ++ lz) = (z, q, l) := by
                    simpa [hcf, hprec, hcg] using h
                  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
                  simp [evalT, show Nat.pair a (m' + 1) ≤ k' by omega,
                    hf', hrec', hg']
        · simp [evalT, hx] at h
    | rfind' cf ihf =>
      intro n z q l h F' hF'
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
        ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
      cases F' with
      | zero => omega
      | succ k' =>
        have hk' : k ≤ k' := by omega
        by_cases hx : Nat.pair a m ≤ k
        · cases hcf : evalT O (k + 1) cf (Nat.pair a m) with
          | none => simp [evalT, hx, hcf, Nat.unpaired] at h
          | some p =>
            obtain ⟨u, qu, lu⟩ := p
            cases u with
            | zero =>
              have hf' := ihf (Nat.pair a m) 0 qu lu hcf (k' + 1) (by omega)
              have hcomp : (m, qu, lu) = (z, q, l) := by
                simpa [evalT, hx, hcf, Nat.unpaired] using h
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
              simp [evalT, show Nat.pair a m ≤ k' by omega, hf', Nat.unpaired]
            | succ u' =>
              cases hrec : evalT O k (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalT, hx, hcf, hrec, Nat.unpaired] at h
              | some p3 =>
                obtain ⟨res, qr, lr⟩ := p3
                have hf' := ihf (Nat.pair a m) (u' + 1) qu lu hcf
                  (k' + 1) (by omega)
                have hrec' := ihk O (.rfind' cf) (Nat.pair a (m + 1))
                  res qr lr hrec k' (by omega)
                have hcomp : (res, qu + qr, lu ++ lr) = (z, q, l) := by
                  simpa [evalT, hx, hcf, hrec, Nat.unpaired] using h
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hcomp
                simp [evalT, show Nat.pair a m ≤ k' by omega, hf', hrec',
                  Nat.unpaired]
        · simp [evalT, hx] at h

/-- Trace lists are fuel-independent at the same result. -/
theorem evalT_unique {F₁ F₂ : Nat} {O : Nat → Bool} {P : OCode}
    {n z q : Nat} {l₁ l₂ : List Nat}
    (h1 : evalT O F₁ P n = some (z, q, l₁))
    (h2 : evalT O F₂ P n = some (z, q, l₂)) : l₁ = l₂ := by
  have g1 := evalT_mono_ge F₁ O P n z q l₁ h1 (max F₁ F₂) (Nat.le_max_left _ _)
  have g2 := evalT_mono_ge F₂ O P n z q l₂ h2 (max F₁ F₂) (Nat.le_max_right _ _)
  have h := Option.some.inj (g1.symm.trans g2)
  exact congrArg Prod.snd (Prod.mk.injEq .. |>.mp h).2

/-- Traced evaluation of constant codes. -/
theorem evalT_constNat : ∀ (k F : Nat) (O : Nat → Bool), k < F →
    evalT O F (constNat k) 0 = some (k, 0, []) := by
  intro k
  induction k with
  | zero =>
    intro F O hF
    cases F with
    | zero => omega
    | succ F' => simp [constNat, evalT]
  | succ k ih =>
    intro F O hF
    cases F with
    | zero => omega
    | succ F' =>
      have hk : k < F' + 1 := by omega
      have hg : k ≤ F' := by omega
      simp [constNat, evalT, ih (F' + 1) O hk, hg]

/-- List-level exactness: traced list equals `traceC` exactly. -/
def ListExactAt (P : OCode) (O : Nat → Bool) (acode : Nat) (c : Circ) :
    Prop :=
  ∃ F z q, evalT O F P 0 = some (z, q, traceC O (assign acode) c)
    ∧ z = (if (evalC O (assign acode) c).1 then 1 else 0)
    ∧ q = (evalC O (assign acode) c).2.1

/-- List-level exactness implies count-level exactness. -/
theorem listExactAt_imp_exactAt {P : OCode} {O : Nat → Bool} {acode : Nat}
    {c : Circ} (h : ListExactAt P O acode c) : ExactAt P O acode c := by
  obtain ⟨F, z, q, hT, hz, hq⟩ := h
  obtain ⟨h1, _⟩ := evalT_spec F O P 0 z q _ hT
  exact ⟨F, by rw [h1, hz, hq]⟩

/-- SEPARATION: count-level exactness does not imply
list-level exactness (kernel counterexample). -/
theorem exactAt_not_imp_listExactAt :
    ∃ (P : OCode) (O : Nat → Bool) (acode : Nat) (c : Circ),
      ExactAt P O acode c ∧ ¬ ListExactAt P O acode c := by
  refine ⟨.comp .query (.comp .query (constNat 1)), fun _ => true, 0,
    .iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2), ?_, ?_⟩
  · have hQ5 : OEvalnQ (fun _ => true) 5
        (.comp .query (.comp .query (constNat 1))) 0 = some (1, 2) := by
      have hinner : OEvalnQ (fun _ => true) 5 (.comp .query (constNat 1)) 0
          = some (1, 1) := by
        have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
          (constNat 1) 0 1 1 0 1 (by omega) (by omega)
          (constNat_eval 1 5 (fun _ => true) (by norm_num))
          (OEvalnQ_query_some (fun _ => true) 5 (by omega) 1 (by omega))
        simpa using h1
      have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
        (.comp .query (constNat 1)) 0 1 1 1 1 (by omega) (by omega) hinner
        (OEvalnQ_query_some (fun _ => true) 5 (by omega) 1 (by omega))
      simpa using h1
    exact ⟨5, by simpa [evalC] using hQ5⟩
  · rintro ⟨F, z, q, hT, hz, hq⟩
    have hT5 : evalT (fun _ => true) 5
        (.comp .query (.comp .query (constNat 1))) 0
        = some (1, 2, [1, 1]) := by
      have hcT : evalT (fun _ => true) 5 (constNat 1) 0 = some (1, 0, []) :=
        evalT_constNat 1 5 (fun _ => true) (by norm_num)
      have hqT1 : evalT (fun _ => true) 5 .query 1 = some (1, 1, [1]) := by
        simp [evalT]
      have hinnerT : evalT (fun _ => true) 5 (.comp .query (constNat 1)) 0
          = some (1, 1, [1]) := by
        simp [evalT, hcT, hqT1]
      simp [evalT, hinnerT, hqT1]
    have huniq : traceC (fun _ => true) (assign 0)
        (.iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2)) = [1, 1] := by
      have hspec := evalT_spec F (fun _ => true) _ 0 z q _ hT
      have hQ5 : OEvalnQ (fun _ => true) 5
          (.comp .query (.comp .query (constNat 1))) 0 = some (1, 2) := by
        have hinner : OEvalnQ (fun _ => true) 5 (.comp .query (constNat 1)) 0
            = some (1, 1) := by
          have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
            (constNat 1) 0 1 1 0 1 (by omega) (by omega)
            (constNat_eval 1 5 (fun _ => true) (by norm_num))
            (OEvalnQ_query_some (fun _ => true) 5 (by omega) 1 (by omega))
          simpa using h1
        have h1 := OEvalnQ_comp_some (fun _ => true) 5 (by omega) .query
          (.comp .query (constNat 1)) 0 1 1 1 1 (by omega) (by omega) hinner
          (OEvalnQ_query_some (fun _ => true) 5 (by omega) 1 (by omega))
        simpa using h1
      have hF1 := OEvalnQ_mono F (max F 5) (Nat.le_max_left _ _) _ 0 _ _
        hspec.1
      have hF2 := OEvalnQ_mono 5 (max F 5) (Nat.le_max_right _ _) _ 0 _ _ hQ5
      obtain ⟨hz1, hq1⟩ := Prod.mk.injEq .. |>.mp
        (Option.some.inj (hF1.symm.trans hF2))
      have hzz : z = 1 := hz1
      have hqq : q = 2 := hq1
      subst hzz
      subst hqq
      exact evalT_unique hT hT5
    have htrace : traceC (fun _ => true) (assign 0)
        (.iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2)) = [0, 1] := by
      simp [traceC, evalC]
    rw [htrace] at huniq
    exact absurd huniq (by decide)

/-! ## 32. (loop_bridgecoding_13, Task 2) Stage2Vanish: sufficient conditions and a precSelGen-class counterexample

Loop_11 showed vanish is not implied by stop-exactness for
arbitrary `S`. Two boundary results:

- SUFFICIENT (zero-query compositional classes):
  `stage2Vanish_of_zero_at_stops` (any `S` spending 0 queries
  at both stop inputs at every oracle/fuel vanishes, by
  `queries_zero_independent`), and
  `choiceCode_vanish_of_zero_subcodes` (`choiceCode X Y` of
  subcodes spending 0 queries at input 0; via factorization
  extractions `choiceCode_at_one_factors` /
  `_at_zero_factors` and `yChoiceCode_at_one_eq`).
- FAILURE in the precSelGen class: `S = .prec byc cg` with
  `byc = .comp .query (constNat 2)` (else-leaf code) and
  `cg = .comp .right .right` (step returns the base result):
  at the all-true oracle `S@1 = (1, 2)`, flipping index 2
  (agreement on `traceC x = [1]`) gives `S@1 = (0, 2)`.
  So vanish fails inside precSelGen (arbitrary step): the
  step's dependence on the base value transmits unchosen
  dependence. (Contrast precSelProgL-shaped steps
  `.comp xc .zero`, which ignore the base value — loop_11
  namespace.) -/

/-- Successful evaluations at fuel `F` have input `≤ F - 1`
(top guard of `OEvalnQ`). -/
theorem OEvalnQ_success_guard : ∀ (F : Nat) (O : Nat → Bool) (P : OCode)
    (n z q : Nat),
    OEvalnQ O F P n = some (z, q) → n ≤ F - 1 := by
  intro F
  cases F with
  | zero => intro O P n z q h; simp [OEvalnQ] at h
  | succ k =>
    intro O P n z q h
    by_cases hx : n ≤ k
    · omega
    · cases P <;> simp [OEvalnQ, hx] at h

/-- SUFFICIENT CONDITION (zero-query stage-2 class): if every
successful evaluation of `S` at both stop inputs spends 0
queries (at every oracle/fuel), then `S` vanishes on the
unchosen branch (`queries_zero_independent`). -/
theorem stage2Vanish_of_zero_at_stops {S : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (h1 : ∀ (O' : Nat → Bool) (F z q : Nat),
      OEvalnQ O' F S 1 = some (z, q) → q = 0)
    (h0 : ∀ (O' : Nat → Bool) (F z q : Nat),
      OEvalnQ O' F S 0 = some (z, q) → q = 0) :
    Stage2Vanish S O acode x y := by
  constructor
  · intro O' F z q _ h
    have hq0 : q = 0 := h1 O F z q h
    rw [hq0] at h ⊢
    exact queries_zero_independent F S 1 O z h O'
  · intro O' F z q _ h
    have hq0 : q = 0 := h0 O F z q h
    rw [hq0] at h ⊢
    exact queries_zero_independent F S 0 O z h O'

/-- The `yChoice` half at input 1 succeeds only at `(0, 0)`
(factorization). -/
theorem yChoiceCode_at_one_eq {Y : OCode} {O : Nat → Bool} {F z q : Nat}
    (h : OEvalnQ O F (yChoiceCode Y) 1 = some (z, q)) : z = 0 ∧ q = 0 := by
  obtain ⟨u, v, qu, qv, hpairF, hprecF, hv, hq⟩ :=
    OEvalnQ_comp_inv O F _ _ 1 _ _ h
  obtain ⟨u0, u1, q0, q1, hzF, hnpF, hu, hqu⟩ :=
    OEvalnQ_pair_inv O F _ _ 1 _ _ hpairF
  obtain ⟨hu0, hq0⟩ := OEvalnQ_zero_inv O F 1 _ _ hzF
  have hnpmax : OEvalnQ O (max F 3) notProg 1 = some (0, 0) :=
    OEvalnQ_mono 3 (max F 3) (by omega) notProg 1 O (1 - 1, 0)
      (notProg_eval O 3 1 (by omega) (by norm_num))
  have hnpF' := OEvalnQ_mono F (max F 3) (by omega) notProg 1 O _ hnpF
  obtain ⟨hu1, hq1⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hnpF'.symm.trans hnpmax))
  rw [hu] at hprecF
  subst hu0
  subst hu1
  have hprecz : OEvalnQ O F (.prec .zero (.comp Y .zero)) (Nat.pair 0 0)
      = some (v, qv) := hprecF
  obtain ⟨w, qw, hzF, hz, hqq⟩ :=
    OEvalnQ_prec_zero_inv O F .zero (.comp Y .zero) 0 v qv hprecz
  obtain ⟨hw, hqw⟩ := OEvalnQ_zero_inv O F 0 _ _ hzF
  omega

/-- Extract the `X@0` evaluation from a successful
`choiceCode` evaluation at input 1 (factorization). -/
theorem choiceCode_at_one_factors {X Y : OCode} {O : Nat → Bool}
    {F z q : Nat}
    (h : OEvalnQ O F (choiceCode X Y) 1 = some (z, q)) :
    OEvalnQ O F X 0 = some (z, q) ∧ 2 ≤ F := by
  obtain ⟨u, v, qu, qv, hpairF, hpickF, hv, hq⟩ :=
    OEvalnQ_comp_inv O F _ _ 1 _ _ h
  obtain ⟨u1, u2, q1, q2, hycF, hidF, hu, hqu⟩ :=
    OEvalnQ_pair_inv O F _ _ 1 _ _ hpairF
  obtain ⟨hyc0, hycq⟩ := yChoiceCode_at_one_eq hycF
  have hF1 : 1 ≤ F := by
    have hg := OEvalnQ_success_guard F O _ 1 _ _ hpairF
    omega
  have hidEq : OEvalnQ O F (.pair .left .right) 1 = some (1, 0) :=
    idCode_eval O F (by
      have hg := OEvalnQ_success_guard F O _ 1 _ _ hpairF; omega) 1 (by
      have hg := OEvalnQ_success_guard F O _ 1 _ _ hpairF; omega)
  obtain ⟨hu2, hq2⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hidF.symm.trans hidEq))
  rw [hu] at hpickF
  have hpick' : OEvalnQ O F (pickCode X) (Nat.pair 0 1) = some (z, q) := by
    rw [hyc0, hu2] at hpickF
    rw [hv, hq]
    have hqu0 : qu = 0 := by omega
    rw [hqu0]
    simpa using hpickF
  obtain ⟨u3, v3, qu3, qv3, harrF, hprecF, hv3, hq3⟩ :=
    OEvalnQ_comp_inv O F _ _ (Nat.pair 0 1) _ _ hpick'
  have harr : OEvalnQ O F (.pair .left .right) (Nat.pair 0 1)
      = some (Nat.pair 0 1, 0) :=
    idCode_eval O F (by omega) _
      (by have hg := OEvalnQ_success_guard F O _ (Nat.pair 0 1) _ _ harrF
          omega)
  obtain ⟨hu3, hq3'⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (harrF.symm.trans harr))
  rw [hu3] at hprecF
  have hF2 : 2 ≤ F := by
    have hg := OEvalnQ_success_guard F O _ (Nat.pair 0 1) _ _ hprecF
    have e : Nat.pair 0 1 = 1 := rfl
    omega
  obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hqprec⟩ :=
    OEvalnQ_prec_one_inv O F (.pair .left .right) (.comp X .zero) 0 _ _ hprecF
  have hqb0 : qb = 0 := by
    have hid0 : OEvalnQ O F (.pair .left .right) 0 = some (0, 0) :=
      idCode_eval O F (by omega) 0 (by omega)
    have h1p : (base, qb) = (0, 0) :=
      Option.some.inj (hcfF.symm.trans hid0)
    exact (Prod.mk.injEq .. |>.mp h1p).2
  have hqi0 : qi = 0 := by
    have hid0 : OEvalnQ O (F - 1) (.pair .left .right) 0 = some (0, 0) :=
      idCode_eval O (F - 1) (by omega) 0 (by omega)
    obtain ⟨v2, qv2, hcf2, _, hqi⟩ :=
      OEvalnQ_prec_zero_inv O (F - 1) (.pair .left .right) (.comp X .zero) 0 _ _
        hrecF
    have h2p : (v2, qv2) = (0, 0) :=
      Option.some.inj (hcf2.symm.trans hid0)
    have hqv2 : qv2 = 0 := (Prod.mk.injEq .. |>.mp h2p).2
    omega
  obtain ⟨u4, v4, qu4, qv4, hzF, hxF, hv4, hqu4⟩ :=
    OEvalnQ_comp_inv O F _ _ (Nat.pair 0 (Nat.pair 0 i)) _ _ hstepF
  obtain ⟨hu4, _⟩ := OEvalnQ_zero_inv O F _ _ _ hzF
  rw [hu4] at hxF
  have hz2 : v4 = z := hv4.symm.trans (hz'.symm.trans hv3.symm)
  have hqv4q : qv4 = q := by omega
  rw [hz2, hqv4q] at hxF
  exact ⟨hxF, hF2⟩

/-- Extract the `Y@0` evaluation from a successful
`choiceCode` evaluation at input 0 (factorization through
the `yChoice` prec-one arm and the `pick` base arm). -/
theorem choiceCode_at_zero_factors {X Y : OCode} {O : Nat → Bool}
    {F z q : Nat}
    (h : OEvalnQ O F (choiceCode X Y) 0 = some (z, q)) :
    OEvalnQ O F Y 0 = some (z, q) := by
  obtain ⟨u, v, qu, qv, hpairF, hpickF, hv, hq⟩ :=
    OEvalnQ_comp_inv O F _ _ 0 _ _ h
  obtain ⟨u1, u2, q1, q2, hycF, hidF, hu, hqu⟩ :=
    OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
  have hF1 : 1 ≤ F := by
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ k' => omega
  have hidEq : OEvalnQ O F (.pair .left .right) 0 = some (0, 0) :=
    idCode_eval O F (by omega) 0 (by omega)
  obtain ⟨hu2, hq2⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hidF.symm.trans hidEq))
  -- pick at pair u1 0 returns u1 with 0 queries (base arm)
  rw [hu] at hpickF
  have hpick' : OEvalnQ O F (pickCode X) (Nat.pair u1 0) = some (z, qv) := by
    rw [hu2] at hpickF
    rw [hv]
    exact hpickF
  obtain ⟨u3, v3, qu3, qv3, harrF, hprecF, hv3, hq3⟩ :=
    OEvalnQ_comp_inv O F _ _ (Nat.pair u1 0) _ _ hpick'
  have harr : OEvalnQ O F (.pair .left .right) (Nat.pair u1 0)
      = some (Nat.pair u1 0, 0) :=
    idCode_eval O F (by omega) _
      (by have hg := OEvalnQ_success_guard F O _ (Nat.pair u1 0) _ _ harrF
          omega)
  obtain ⟨hu3, hq3'⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (harrF.symm.trans harr))
  rw [hu3] at hprecF
  obtain ⟨w, qw, hidrF, hw, hqw⟩ :=
    OEvalnQ_prec_zero_inv O F (.pair .left .right) (.comp X .zero) u1 _ _
      hprecF
  have hidr : OEvalnQ O F (.pair .left .right) u1 = some (u1, 0) :=
    idCode_eval O F (by omega) u1
      (by have hg := OEvalnQ_success_guard F O _ u1 _ _ hidrF; omega)
  obtain ⟨hw2, hqw2⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hidrF.symm.trans hidr))
  have hzr : z = u1 := by rw [hv3, hw, hw2]
  have hqq : qv = 0 := by omega
  -- yChoice at 0: prec-one arm, step runs Y
  obtain ⟨u5, v5, qu5, qv5, hpair5F, hprec5F, hv5, hq5⟩ :=
    OEvalnQ_comp_inv O F _ _ 0 _ _ hycF
  obtain ⟨u50, u51, q50, q51, hz5F, hnp5F, hu5, hqu5⟩ :=
    OEvalnQ_pair_inv O F _ _ 0 _ _ hpair5F
  obtain ⟨hu50, hq50⟩ := OEvalnQ_zero_inv O F 0 _ _ hz5F
  have hnpmax : OEvalnQ O (max F 3) notProg 0 = some (1, 0) :=
    OEvalnQ_mono 3 (max F 3) (by omega) notProg 0 O (1 - 0, 0)
      (notProg_eval O 3 0 (by omega) (by norm_num))
  have hnp5F' := OEvalnQ_mono F (max F 3) (by omega) notProg 0 O _ hnp5F
  obtain ⟨hu51, hq51⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hnp5F'.symm.trans hnpmax))
  rw [hu5, hu50, hu51] at hprec5F
  obtain ⟨base, qb, i, qi, z', qz, hcf5F, hrec5F, hstep5F, hz5', hqprec5⟩ :=
    OEvalnQ_prec_one_inv O F .zero (.comp Y .zero) 0 _ _ hprec5F
  obtain ⟨hb0, hqb0⟩ := OEvalnQ_zero_inv O F 0 _ _ hcf5F
  obtain ⟨w2, qw2, hz2F, _hw2, hqw2'⟩ :=
    OEvalnQ_prec_zero_inv O (F - 1) .zero (.comp Y .zero) 0 _ _ hrec5F
  obtain ⟨_, hqw20⟩ := OEvalnQ_zero_inv O (F - 1) 0 _ _ hz2F
  obtain ⟨u6, v6, qu6, qv6, hz6F, hyF, hv6, hqu6⟩ :=
    OEvalnQ_comp_inv O F _ _ (Nat.pair 0 (Nat.pair 0 i)) _ _ hstep5F
  obtain ⟨hu6, hqu60⟩ := OEvalnQ_zero_inv O F _ _ _ hz6F
  rw [hu6] at hyF
  have hv6z : v6 = z :=
    hv6.symm.trans (hz5'.symm.trans (hv5.symm.trans hzr.symm))
  have hqv6q : qv6 = q := by omega
  rw [hv6z, hqv6q] at hyF
  exact hyF

/-- SUFFICIENT (compositional dispatch class): `choiceCode`
of subcodes that spend 0 queries at input 0 (everywhere)
vanishes on the unchosen branch. -/
theorem choiceCode_vanish_of_zero_subcodes {X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (hX0 : ∀ (O' : Nat → Bool) (F z q : Nat),
      OEvalnQ O' F X 0 = some (z, q) → q = 0)
    (hY0 : ∀ (O' : Nat → Bool) (F z q : Nat),
      OEvalnQ O' F Y 0 = some (z, q) → q = 0) :
    Stage2Vanish (choiceCode X Y) O acode x y := by
  apply stage2Vanish_of_zero_at_stops
  · intro O' F z q h
    exact hX0 O' F z q (choiceCode_at_one_factors h).1
  · intro O' F z q h
    exact hY0 O' F z q (choiceCode_at_zero_factors h)

/-- FAILURE in the precSelGen class: step returning the base
result transmits unchosen dependence, so vanish fails. -/
theorem precSelGenStage2_not_vanish :
    ¬ Stage2Vanish (.prec (.comp .query (constNat 2)) (.comp .right .right))
      (fun _ => true) 0 (.oracleLeaf 1) (.oracleLeaf 2) := by
  intro hvan
  have hagree : ∀ k ∈ traceC (fun _ => true) (assign 0) (.oracleLeaf 1),
      (fun j => if j = 2 then false else true) k = (fun _ => true) k := by
    intro k hk
    simp only [traceC, List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [hk]
    simp
  have hbyc : ∀ (O : Nat → Bool) (F : Nat), 11 ≤ F →
      OEvalnQ O F (.comp .query (constNat 2)) 0
        = some ((if O 2 then 1 else 0), 1) := by
    intro O F hF
    have h1 := OEvalnQ_comp_some O F (by omega) .query (constNat 2) 0 2
      (if O 2 then 1 else 0) 0 1 (by omega) (by omega)
      (constNat_eval_at 2 F 0 O (by omega) (by omega) (by omega))
      (OEvalnQ_query_some O F (by omega) 2 (by omega))
    simpa using h1
  have hstep : ∀ (O : Nat → Bool) (i : Nat), i ≤ 1 →
      OEvalnQ O 12 (.comp .right .right) (Nat.pair 0 (Nat.pair 0 i))
        = some (i, 0) := by
    intro O i hi
    have e1 : Nat.pair 0 (Nat.pair 0 i) ≤ 11 := by
      interval_cases i <;> decide
    have e2 : Nat.pair 0 i ≤ 11 :=
      le_trans (Nat.right_le_pair 0 (Nat.pair 0 i)) e1
    have h1 := OEvalnQ_comp_some O 12 (by omega) .right .right
      (Nat.pair 0 (Nat.pair 0 i)) (Nat.pair 0 i) i 0 0 (by omega) (by omega)
      (by simpa [Nat.unpair_pair] using
        OEvalnQ_right_some O 12 (by omega) (Nat.pair 0 (Nat.pair 0 i)) (by omega))
      (by simpa [Nat.unpair_pair] using
        OEvalnQ_right_some O 12 (by omega) (Nat.pair 0 i) (by omega))
    simpa [Nat.unpair_pair] using h1
  have hS : OEvalnQ (fun _ => true) 12
      (.prec (.comp .query (constNat 2)) (.comp .right .right)) 1
      = some (1, 2) := by
    have hfin := OEvalnQ_prec_one_some (fun _ => true) 10
      (.comp .query (constNat 2)) (.comp .right .right)
      0 1 1 1 1 1 0 (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (by simpa using hbyc (fun _ => true) 12 (by norm_num))
      (OEvalnQ_prec_zero_some (fun _ => true) 10 _ _ 0 1 1
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (by simpa using hbyc (fun _ => true) 11 (by norm_num)))
      (by simpa using hstep (fun _ => true) 1 (by norm_num))
    simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
  have hS' := hvan.1 (fun j => if j = 2 then false else true) 12 1 2 hagree hS
  have hS0 : OEvalnQ (fun j => if j = 2 then false else true) 12
      (.prec (.comp .query (constNat 2)) (.comp .right .right)) 1
      = some (0, 2) := by
    have hfin := OEvalnQ_prec_one_some (fun j => if j = 2 then false else true)
      10 (.comp .query (constNat 2)) (.comp .right .right)
      0 0 1 0 1 0 0 (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (by simpa using hbyc (fun j => if j = 2 then false else true) 12 (by norm_num))
      (OEvalnQ_prec_zero_some (fun j => if j = 2 then false else true) 10 _ _
        0 0 1 (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (by simpa using hbyc (fun j => if j = 2 then false else true) 11 (by norm_num)))
      (by simpa using hstep (fun j => if j = 2 then false else true) 0 (by norm_num))
    simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
  rw [hS0] at hS'
  exact absurd (congrArg Prod.fst (Option.some.inj hS')) (by decide)

#print axioms evalT_mono_ge
#print axioms evalT_unique
#print axioms listExactAt_imp_exactAt
#print axioms exactAt_not_imp_listExactAt
#print axioms OEvalnQ_success_guard
#print axioms stage2Vanish_of_zero_at_stops
#print axioms yChoiceCode_at_one_eq
#print axioms choiceCode_at_one_factors
#print axioms choiceCode_at_zero_factors
#print axioms choiceCode_vanish_of_zero_subcodes
#print axioms precSelGenStage2_not_vanish

/-! ## 33. (loop_bridgecoding_14, Task 1 foundations) Trace lengths and evalT append/assembly lemmas

- `traceC_length`: lazy trace length = lazy evalC count.
- `TraceListEqAt P inp O acode c`: every traced evaluation of
  `P` at input `inp` has list exactly `traceC c` (the
  list-level analogue of subcode exactness at input 0 / stop
  inputs).
- evalT factorization (append) lemmas for comp/pair/prec at
  levels 0/1, and matching assembly lemmas, mirroring
  `OEvalnQ_*_inv` / `*_some` (loop_05) at the trace level.
  Guards in assembly lemmas come from subevaluation successes
  via `evalT_success_guard` (loop_13, OEvalnQ version; here
  its evalT twin). -/

theorem traceC_length : ∀ (c : Circ) (O a : Nat → Bool),
    (traceC O a c).length = (evalC O a c).2.1 := by
  intro c
  induction c with
  | constF => intro O a; rfl
  | constT => intro O a; rfl
  | input i => intro O a; rfl
  | oracleLeaf k => intro O a; rfl
  | notC c ih => intro O a; simp [traceC, evalC_notC, ih]
  | andC x y ihx ihy =>
    intro O a
    simp only [traceC, evalC_andC, List.length_append, ihx, ihy]
  | orC x y ihx ihy =>
    intro O a
    simp only [traceC, evalC_orC, List.length_append, ihx, ihy]
  | oracleOf c ih =>
    intro O a
    simp [traceC, evalC_oracleOf, ih]
  | iteC cond x y ihc ihx ihy =>
    intro O a
    by_cases hc : (evalC O a cond).1 <;>
      simp [traceC, evalC_iteC, hc, ihc, ihx, ihy, List.length_append]

/-- List-level subcode condition at an input. -/
def TraceListEqAt (P : OCode) (inp : Nat) (O : Nat → Bool) (acode : Nat)
    (c : Circ) : Prop :=
  ∀ (F z q : Nat) (l : List Nat),
    evalT O F P inp = some (z, q, l) → l = traceC O (assign acode) c

theorem evalT_success_guard : ∀ (F : Nat) (O : Nat → Bool) (P : OCode)
    (n z q : Nat) (l : List Nat),
    evalT O F P n = some (z, q, l) → n ≤ F - 1 := by
  intro F
  cases F with
  | zero => intro O P n z q l h; simp [evalT] at h
  | succ k =>
    intro O P n z q l h
    by_cases hx : n ≤ k
    · omega
    · cases P <;> simp [evalT, hx] at h

/-- evalT comp factorization (trace append). -/
theorem evalT_comp_append : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (n z q : Nat) (l : List Nat),
    evalT O F (.comp cf cg) n = some (z, q, l) →
    ∃ u qu lu v qv lv, evalT O F cg n = some (u, qu, lu)
      ∧ evalT O F cf u = some (v, qv, lv) ∧ z = v ∧ q = qu + qv
      ∧ l = lu ++ lv := by
  intro O F cf cg n z q l h
  cases F with
  | zero => simp [evalT] at h
  | succ k =>
    by_cases hx : n ≤ k
    · cases hcg : evalT O (k + 1) cg n with
      | none => simp [evalT, hx, hcg] at h
      | some p =>
        obtain ⟨u, qu, lu⟩ := p
        cases hcf : evalT O (k + 1) cf u with
        | none => simp [evalT, hx, hcg, hcf] at h
        | some p2 =>
          obtain ⟨v, qv, lv⟩ := p2
          simp [evalT, hx, hcg, hcf] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨u, qu, lu, v, qv, lv, rfl, hcf, rfl, rfl, rfl⟩
    · simp [evalT, hx] at h

/-- evalT pair factorization (trace append). -/
theorem evalT_pair_append : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (n z q : Nat) (l : List Nat),
    evalT O F (.pair cf cg) n = some (z, q, l) →
    ∃ u v qu qv lu lv, evalT O F cf n = some (u, qu, lu)
      ∧ evalT O F cg n = some (v, qv, lv) ∧ z = Nat.pair u v
      ∧ q = qu + qv ∧ l = lu ++ lv := by
  intro O F cf cg n z q l h
  cases F with
  | zero => simp [evalT] at h
  | succ k =>
    by_cases hx : n ≤ k
    · cases hcf : evalT O (k + 1) cf n with
      | none => simp [evalT, hx, hcf] at h
      | some p =>
        obtain ⟨u, qu, lu⟩ := p
        cases hcg : evalT O (k + 1) cg n with
        | none => simp [evalT, hx, hcf, hcg] at h
        | some p2 =>
          obtain ⟨v, qv, lv⟩ := p2
          simp [evalT, hx, hcf, hcg] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨u, v, qu, qv, lu, lv, rfl, rfl, rfl, rfl, rfl⟩
    · simp [evalT, hx] at h

/-- evalT comp assembly. -/
theorem evalT_comp_of : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (n u v qu qv : Nat) (lu lv : List Nat),
    evalT O F cg n = some (u, qu, lu) →
    evalT O F cf u = some (v, qv, lv) →
    evalT O F (.comp cf cg) n = some (v, qu + qv, lu ++ lv) := by
  intro O F cf cg n u v qu qv lu lv hcg hcf
  cases F with
  | zero => simp [evalT] at hcg
  | succ k =>
    have hx : n ≤ k := by
      have hg := evalT_success_guard (k + 1) O cg n u qu lu hcg
      omega
    have hu : u ≤ k := by
      have hg := evalT_success_guard (k + 1) O cf u v qv lv hcf
      omega
    simp [evalT, hx, hcg, hcf]

/-- evalT pair assembly. -/
theorem evalT_pair_of : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (n u v qu qv : Nat) (lu lv : List Nat),
    evalT O F cf n = some (u, qu, lu) →
    evalT O F cg n = some (v, qv, lv) →
    evalT O F (.pair cf cg) n = some (Nat.pair u v, qu + qv, lu ++ lv) := by
  intro O F cf cg n u v qu qv lu lv hcf hcg
  cases F with
  | zero => simp [evalT] at hcf
  | succ k =>
    have hx : n ≤ k := by
      have hg := evalT_success_guard (k + 1) O cf n u qu lu hcf
      omega
    simp [evalT, hx, hcf, hcg]

/-- evalT prec factorization at level 0. -/
theorem evalT_prec_zero_append : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a z q : Nat) (l : List Nat),
    evalT O F (.prec cf cg) (Nat.pair a 0) = some (z, q, l) →
    ∃ v qv lv, evalT O F cf a = some (v, qv, lv) ∧ z = v ∧ q = qv
      ∧ l = lv := by
  intro O F cf cg a z q l h
  cases F with
  | zero => simp [evalT] at h
  | succ k =>
    by_cases hx : Nat.pair a 0 ≤ k
    · cases hcf : evalT O (k + 1) cf a with
      | none => simp [evalT, hx, hcf] at h
      | some p =>
        obtain ⟨v, qv, lv⟩ := p
        simp [evalT, hx, hcf] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨v, qv, lv, rfl, rfl, rfl, rfl⟩
    · simp [evalT, hx] at h

/-- evalT prec factorization at level 1 (trace append of the
three subevaluations). -/
theorem evalT_prec_one_append : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a z q : Nat) (l : List Nat),
    evalT O F (.prec cf cg) (Nat.pair a 1) = some (z, q, l) →
    ∃ base qb lb i qi li z' qz lz,
      evalT O F cf a = some (base, qb, lb)
      ∧ evalT O (F - 1) (.prec cf cg) (Nat.pair a 0) = some (i, qi, li)
      ∧ evalT O F cg (Nat.pair a (Nat.pair 0 i)) = some (z', qz, lz)
      ∧ z = z' ∧ q = qb + qi + qz ∧ l = lb ++ li ++ lz := by
  intro O F cf cg a z q l h
  obtain ⟨h1O, _⟩ := evalT_spec F O _ _ z q l h
  obtain ⟨base, qb, i, qi, z', qz, hcfO, hrecO, hstepO, hz', hq⟩ :=
    OEvalnQ_prec_one_inv O F cf cg a z q h1O
  obtain ⟨lb, hlb⟩ := evalT_of_some F O cf a base qb hcfO
  obtain ⟨li, hli⟩ := evalT_of_some (F - 1) O (.prec cf cg) (Nat.pair a 0) i qi
    hrecO
  obtain ⟨lz, hlz⟩ := evalT_of_some F O cg _ z' qz hstepO
  have hT : evalT O F (.prec cf cg) (Nat.pair a 1)
      = some (z', qb + qi + qz, lb ++ li ++ lz) := by
    cases F with
    | zero => simp [evalT] at hlb
    | succ k =>
      cases k with
      | zero =>
        have hg : ¬ Nat.pair a 1 ≤ 0 := by
          have h1 : 1 ≤ Nat.pair a 1 := Nat.right_le_pair a 1
          omega
        simp [evalT, hg] at h
      | succ k' =>
        have hx : Nat.pair a 1 ≤ k' + 1 := by
          have hg := evalT_success_guard (k' + 2) O _ (Nat.pair a 1) z q l h
          omega
        have hli' : evalT O (k' + 1) (.prec cf cg) (Nat.pair a 0)
            = some (i, qi, li) := hli
        unfold evalT
        simp [hx, hlb, hli', hlz]
  obtain ⟨_, h2⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hT.symm.trans h))
  have hl : l = lb ++ li ++ lz := (congrArg Prod.snd h2).symm
  exact ⟨base, qb, lb, i, qi, li, z', qz, lz, hlb, hli, hlz, hz', hq, hl⟩

/-- evalT prec assembly at level 0. -/
theorem evalT_prec_zero_of : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a v qv : Nat) (lv : List Nat),
    evalT O F cf a = some (v, qv, lv) →
    Nat.pair a 0 ≤ F - 1 →
    evalT O F (.prec cf cg) (Nat.pair a 0) = some (v, qv, lv) := by
  intro O F cf cg a v qv lv hcf hg
  cases F with
  | zero => simp [evalT] at hcf
  | succ k =>
    have hx : Nat.pair a 0 ≤ k := by omega
    simp [evalT, hx, hcf]

/-- evalT prec assembly at level 1. -/
theorem evalT_prec_one_of : ∀ (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a base qb i qi z qz : Nat) (lb li lz : List Nat),
    evalT O F cf a = some (base, qb, lb) →
    evalT O (F - 1) (.prec cf cg) (Nat.pair a 0) = some (i, qi, li) →
    evalT O F cg (Nat.pair a (Nat.pair 0 i)) = some (z, qz, lz) →
    Nat.pair a 1 ≤ F - 1 →
    evalT O F (.prec cf cg) (Nat.pair a 1)
      = some (z, qb + qi + qz, lb ++ li ++ lz) := by
  intro O F cf cg a base qb i qi z qz lb li lz hcf hprec hcg hg
  cases F with
  | zero => simp [evalT] at hcf
  | succ k =>
    cases k with
    | zero =>
      have h1 : Nat.pair a 1 ≤ 0 := hg
      have h2 : 1 ≤ Nat.pair a 1 := Nat.right_le_pair a 1
      omega
    | succ k' =>
      have hx : Nat.pair a 1 ≤ k' + 1 := by omega
      have hprec' : evalT O (k' + 1) (.prec cf cg) (Nat.pair a 0)
          = some (i, qi, li) := hprec
      unfold evalT
      simp [hx, hcf, hprec', hcg]

/-- evalT of `.zero` at guarded inputs. -/
theorem evalT_zero_at (O : Nat → Bool) (F x : Nat) (hx : x < F) :
    evalT O F .zero x = some (0, 0, []) := by
  cases F with
  | zero => omega
  | succ k => simp [evalT, show x ≤ k by omega]

/-- evalT of the identity pair code. -/
theorem evalT_id_at (O : Nat → Bool) (F x : Nat) (hF : 1 ≤ F)
    (hx : x ≤ F - 1) :
    evalT O F (.pair .left .right) x = some (x, 0, []) := by
  obtain ⟨l, hl⟩ := evalT_of_some F O _ x x 0
    (idCode_eval O F hF x hx)
  obtain ⟨_, hlen⟩ := evalT_spec F O _ x x 0 l hl
  have hl0 : l = [] := List.length_eq_zero_iff.mp hlen
  rw [hl0] at hl
  exact hl

/-- evalT of `notProg` at bit inputs (fuel ≥ 3 form via
mono-uniqueness not needed: direct from spec length). -/
theorem evalT_notProg_at (O : Nat → Bool) (F v : Nat) (hv : v ≤ 1)
    (hF : 3 ≤ F) :
    evalT O F notProg v = some (1 - v, 0, []) := by
  obtain ⟨l, hl⟩ := evalT_of_some F O _ v (1 - v) 0
    (notProg_eval O F v hv hF)
  obtain ⟨_, hlen⟩ := evalT_spec F O _ v (1 - v) 0 l hl
  have hl0 : l = [] := List.length_eq_zero_iff.mp hlen
  rw [hl0] at hl
  exact hl

/-- evalT of constant codes at arbitrary guarded inputs. -/
theorem evalT_constNat_at : ∀ (k F x : Nat) (O : Nat → Bool),
    k < F → x < F → evalT O F (constNat k) x = some (k, 0, []) := by
  intro k
  induction k with
  | zero =>
    intro F x O hF hx
    cases F with
    | zero => omega
    | succ F' => simp [constNat, evalT, show x ≤ F' by omega]
  | succ k ih =>
    intro F x O hF hx
    cases F with
    | zero => omega
    | succ F' =>
      have hk : k < F' + 1 := by omega
      have hg1 : x ≤ F' := by omega
      have hg2 : k ≤ F' := by omega
      simp [constNat, evalT, ih (F' + 1) x O hk (by omega), hg1, hg2]

/-- evalT of query-after-constant at guarded inputs. -/
theorem evalT_query_const_at (O : Nat → Bool) (F k x : Nat)
    (hF : k + 1 < F) (hx : x < F) :
    evalT O F (.comp .query (constNat k)) x
      = some ((if O k then 1 else 0), 1, [k]) := by
  have hc := evalT_constNat_at k F x O (by omega) hx
  have hq : evalT O F .query k = some ((if O k then 1 else 0), 1, [k]) := by
    cases F with
    | zero => omega
    | succ F' => simp [evalT, show k ≤ F' by omega]
  have h := evalT_comp_of O F .query (constNat k) x k
    (if O k then 1 else 0) 0 1 [] [k] hc hq
  simpa using h

/-! ## 34. (loop_bridgecoding_14, Task 1) List-exactness of the banked constructions

- `choiceCode_at_one_traceList` / `_at_zero_traceList`: with
  `TraceListEqAt` subcodes at input 0, `choiceCode` traced
  lists at the stop inputs equal `traceC` of the chosen
  branch (factorization via §33 append lemmas; the unchosen
  half contributes `[]`).
- `lazySelCode_listExactAt`: assembly form — with exact +
  list-faithful subcodes, `ListExactAt (lazySelCode cc X Y)`
  at the node (trace = cond trace ++ chosen trace).
- `precSelCode_listExactAt_iff`: prec selector list-exact
  (given exact + list-faithful subcodes) iff cond is false or
  `traceC y = []` — the duplicated else trace is visible at
  list level exactly when it is nonempty.
- `indexSelCode_listExactAt`: even index inherits lazySel
  list-exactness; odd index inherits the prec characterization.
- `rfindSelLeaf_listExactAt`: leaf branches are list-exact
  (cond query trace + chosen query trace, index stages
  query-free traces `[]`). -/

/-- Traced list of `choiceCode` at stop 1 (factorization). -/
theorem choiceCode_at_one_traceList {X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {x : Circ}
    (hX : ExactAt X O acode x) (hXT : TraceListEqAt X 0 O acode x) :
    ∀ (F z q : Nat) (l : List Nat),
      evalT O F (choiceCode X Y) 1 = some (z, q, l) →
      z = (if (evalC O (assign acode) x).1 then 1 else 0)
      ∧ q = (evalC O (assign acode) x).2.1
      ∧ l = traceC O (assign acode) x := by
  intro F z q l h
  obtain ⟨u, qu, lu, v, qv, lv, hpairF, hpickF, hv, hq, hl⟩ :=
    evalT_comp_append O F _ _ 1 z q l h
  obtain ⟨u1, u2, q1, q2, lu1, lu2, hycF, hidF, hu, hqu, hlpair⟩ :=
    evalT_pair_append O F _ _ 1 u qu _ hpairF
  have hspec1 := evalT_spec F O (yChoiceCode Y) 1 u1 q1 lu1 hycF
  obtain ⟨hyc0, hycq⟩ := yChoiceCode_at_one_eq hspec1.1
  have hlu1 : lu1 = [] := List.length_eq_zero_iff.mp (by omega)
  have hidEq : evalT O F (.pair .left .right) 1 = some (1, 0, []) :=
    evalT_id_at O F 1 (by
      have hg := evalT_success_guard F O _ 1 _ _ _ hidF; omega) (by
      have hg := evalT_success_guard F O _ 1 _ _ _ hidF; omega)
  obtain ⟨hu2, hq2YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hidF.symm.trans hidEq))
  have hq2 := congrArg Prod.fst hq2YZ
  dsimp only at hq2
  have hl2 := congrArg Prod.snd hq2YZ
  dsimp only at hl2
  rw [hu, hyc0, hu2] at hpickF
  obtain ⟨u3, qu3, lu3, v3, qv3, lv3, harrF, hprecF, hv3, hq3, hl3⟩ :=
    evalT_comp_append O F _ _ (Nat.pair 0 1) v qv _ hpickF
  have harr : evalT O F (.pair .left .right) (Nat.pair 0 1)
      = some (Nat.pair 0 1, 0, []) :=
    evalT_id_at O F _ (by
      have hg := evalT_success_guard F O _ (Nat.pair 0 1) _ _ _ harrF
      have e : Nat.pair 0 1 = 1 := rfl
      omega) (by
      have hg := evalT_success_guard F O _ (Nat.pair 0 1) _ _ _ harrF; omega)
  obtain ⟨hu3, hq3'YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (harrF.symm.trans harr))
  have hq3' := congrArg Prod.fst hq3'YZ
  dsimp only at hq3'
  have hl3' := congrArg Prod.snd hq3'YZ
  dsimp only at hl3'
  rw [hu3] at hprecF
  obtain ⟨base, qb, lb, i, qi, li, z', qz, lz, hcfF, hrecF, hstepF, hz', hqprec,
    hlprec⟩ := evalT_prec_one_append O F _ _ 0 v3 qv3 _ hprecF
  have hcf0 : evalT O F (.pair .left .right) 0 = some (0, 0, []) :=
    evalT_id_at O F 0 (by
      have hg := evalT_success_guard F O _ (Nat.pair 0 1) _ _ _ hpickF
      have e : Nat.pair 0 1 = 1 := rfl
      omega) (by omega)
  obtain ⟨hbase, hqbYZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hcfF.symm.trans hcf0))
  have hqb := congrArg Prod.fst hqbYZ
  dsimp only at hqb
  have hlb := congrArg Prod.snd hqbYZ
  dsimp only at hlb
  obtain ⟨w, qw, lw, hwF, hw, hqw, hlw⟩ :=
    evalT_prec_zero_append O (F - 1) _ _ 0 i qi li hrecF
  have hid0 : evalT O (F - 1) (.pair .left .right) 0 = some (0, 0, []) :=
    evalT_id_at O (F - 1) 0 (by
      have hg := evalT_success_guard F O _ (Nat.pair 0 1) _ _ _ hpickF
      have e : Nat.pair 0 1 = 1 := rfl
      omega) (by omega)
  obtain ⟨hw2, hqw2YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hwF.symm.trans hid0))
  have hqw2 := congrArg Prod.fst hqw2YZ
  dsimp only at hqw2
  have hlw2 := congrArg Prod.snd hqw2YZ
  dsimp only at hlw2
  obtain ⟨u4, qu4, lu4, v4, qv4, lv4, hzF, hxF, hv4, hqu4, hl4⟩ :=
    evalT_comp_append O F _ _ (Nat.pair 0 (Nat.pair 0 i)) z' qz lz hstepF
  have hF1 : 1 ≤ F := by
    cases F with
    | zero => simp [evalT] at h
    | succ k' => omega
  have hz0 : evalT O F .zero (Nat.pair 0 (Nat.pair 0 i)) = some (0, 0, []) :=
    evalT_zero_at O F _ (by
      have hg := evalT_success_guard F O _ (Nat.pair 0 (Nat.pair 0 i)) _ _ _ hzF; omega)
  obtain ⟨hu4, hqu4'YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hzF.symm.trans hz0))
  have hqu4' : qu4 = 0 := congrArg Prod.fst hqu4'YZ
  have hl4' : lu4 = [] := congrArg Prod.snd hqu4'YZ
  rw [hu4] at hxF
  obtain ⟨Fx, hFx⟩ := hX
  have hspecX := (evalT_spec F O X 0 v4 qv4 lv4 hxF).1
  have h1X : (v4, qv4) = ((if (evalC O (assign acode) x).1 then 1 else 0),
      (evalC O (assign acode) x).2.1) :=
    Option.some.inj ((OEvalnQ_mono F (max F Fx) (Nat.le_max_left _ _) X 0 O _
      hspecX).symm.trans
      (OEvalnQ_mono Fx (max F Fx) (Nat.le_max_right _ _) X 0 O _ hFx))
  have hv4bit : v4 = (if (evalC O (assign acode) x).1 then 1 else 0) :=
    (Prod.mk.injEq .. |>.mp h1X).1
  have hqv4cnt : qv4 = (evalC O (assign acode) x).2.1 :=
    (Prod.mk.injEq .. |>.mp h1X).2
  have hlx : lv4 = traceC O (assign acode) x := hXT F v4 qv4 lv4 hxF
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hl, hlpair, hl3, hlprec, hl4]
    simp [hlu1, hl2, hl3', hlb, hlw, hlw2, hl4', hlx]

/-- Traced list of `choiceCode` at stop 0 (factorization). -/
theorem choiceCode_at_zero_traceList {X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {y : Circ}
    (hY : ExactAt Y O acode y) (hYT : TraceListEqAt Y 0 O acode y) :
    ∀ (F z q : Nat) (l : List Nat),
      evalT O F (choiceCode X Y) 0 = some (z, q, l) →
      z = (if (evalC O (assign acode) y).1 then 1 else 0)
      ∧ q = (evalC O (assign acode) y).2.1
      ∧ l = traceC O (assign acode) y := by
  intro F z q l h
  have hF1 : 1 ≤ F := by
    cases F with
    | zero => simp [evalT] at h
    | succ k' => omega
  obtain ⟨u, qu, lu, v, qv, lv, hpairF, hpickF, hv, hq, hl⟩ :=
    evalT_comp_append O F _ _ 0 z q l h
  obtain ⟨u1, u2, q1, q2, lu1, lu2, hycF, hidF, hu, hqu, hlpair⟩ :=
    evalT_pair_append O F _ _ 0 u qu _ hpairF
  have hidEq : evalT O F (.pair .left .right) 0 = some (0, 0, []) :=
    evalT_id_at O F 0 (by
      have hg := evalT_success_guard F O _ 0 _ _ _ hidF; omega) (by omega)
  obtain ⟨hu2, hq2YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hidF.symm.trans hidEq))
  have hq2 := congrArg Prod.fst hq2YZ
  dsimp only at hq2
  have hl2 := congrArg Prod.snd hq2YZ
  dsimp only at hl2
  rw [hu, hu2] at hpickF
  obtain ⟨u3, qu3, lu3, v3, qv3, lv3, harrF, hprecF, hv3, hq3, hl3⟩ :=
    evalT_comp_append O F _ _ (Nat.pair u1 0) v qv _ hpickF
  have harr : evalT O F (.pair .left .right) (Nat.pair u1 0)
      = some (Nat.pair u1 0, 0, []) :=
    evalT_id_at O F _ (by
      have hg := evalT_success_guard F O _ (Nat.pair u1 0) _ _ _ harrF; omega) (by
      have hg := evalT_success_guard F O _ (Nat.pair u1 0) _ _ _ harrF; omega)
  obtain ⟨hu3, hq3'YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (harrF.symm.trans harr))
  have hq3' := congrArg Prod.fst hq3'YZ
  have hl3' := congrArg Prod.snd hq3'YZ
  dsimp only at hl3'
  rw [hu3] at hprecF
  obtain ⟨w, qw, lw, hidrF, hw, hqw, hlw⟩ :=
    evalT_prec_zero_append O F _ _ u1 v3 qv3 _ hprecF
  have hidr : evalT O F (.pair .left .right) u1 = some (u1, 0, []) :=
    evalT_id_at O F u1 (by
      have hg := evalT_success_guard F O _ u1 _ _ _ hidrF
      have hle := Nat.left_le_pair u1 0
      omega) (by
      have hg := evalT_success_guard F O _ u1 _ _ _ hidrF; have hle := Nat.left_le_pair u1 0; omega)
  obtain ⟨hw2, hqw2YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hidrF.symm.trans hidr))
  have hqw2 := congrArg Prod.fst hqw2YZ
  dsimp only at hqw2
  have hlw2 := congrArg Prod.snd hqw2YZ
  dsimp only at hlw2
  -- yChoice at 0: prec-one arm runs Y
  obtain ⟨u5, qu5, lu5, v5, qv5, lv5, hpair5F, hprec5F, hv5, hq5, hl5⟩ :=
    evalT_comp_append O F _ _ 0 u1 q1 lu1 hycF
  obtain ⟨u50, u51, q50, q51, lu50, lu51, hz5F, hnp5F, hu5, hqu5, hlpair5⟩ :=
    evalT_pair_append O F _ _ 0 u5 qu5 _ hpair5F
  have hz0 : evalT O F .zero 0 = some (0, 0, []) :=
    evalT_zero_at O F 0 (by omega)
  obtain ⟨hu50, hq50YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hz5F.symm.trans hz0))
  have hq50 := congrArg Prod.fst hq50YZ
  dsimp only at hq50
  have hl50 := congrArg Prod.snd hq50YZ
  dsimp only at hl50
  have hnpmax : evalT O (max F 3) notProg 0 = some (1, 0, []) :=
    evalT_notProg_at O (max F 3) 0 (by omega) (by omega)
  have hnp5F' := evalT_mono_ge F O notProg 0 u51 q51 lu51 hnp5F (max F 3)
    (Nat.le_max_left _ _)
  obtain ⟨hu51, hq51YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hnp5F'.symm.trans hnpmax))
  have hq51 := congrArg Prod.fst hq51YZ
  dsimp only at hq51
  have hl51 := congrArg Prod.snd hq51YZ
  dsimp only at hl51
  rw [hu5, hu50, hu51] at hprec5F
  obtain ⟨base, qb, lb, i, qi, li, z', qz, lz, hcf5F, hrec5F, hstep5F, hz5',
    hqprec5, hlprec5⟩ := evalT_prec_one_append O F _ _ 0 v5 qv5 _ hprec5F
  have hcf0 : evalT O F .zero 0 = some (0, 0, []) :=
    evalT_zero_at O F 0 (by omega)
  obtain ⟨_, hqbYZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hcf5F.symm.trans hcf0))
  have hqb := congrArg Prod.fst hqbYZ
  dsimp only at hqb
  have hlb := congrArg Prod.snd hqbYZ
  dsimp only at hlb
  obtain ⟨w2, qw2, lw2, hz2F, _hw2, hqw2', hlw2rec⟩ :=
    evalT_prec_zero_append O (F - 1) _ _ 0 i qi li hrec5F
  have hz0' : evalT O (F - 1) .zero 0 = some (0, 0, []) :=
    evalT_zero_at O (F - 1) 0 (by
      have hg := evalT_success_guard F O _ (Nat.pair 0 1) _ _ _ hprec5F
      have e : Nat.pair 0 1 = 1 := rfl
      omega)
  obtain ⟨_, hqw20YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hz2F.symm.trans hz0'))
  have hqw20 := congrArg Prod.fst hqw20YZ
  dsimp only at hqw20
  have hlw2rec0 : lw2 = [] := congrArg Prod.snd hqw20YZ
  obtain ⟨u6, qu6, lu6, v6, qv6, lv6, hz6F, hyF, hv6, hqu6, hl6⟩ :=
    evalT_comp_append O F _ _ (Nat.pair 0 (Nat.pair 0 i)) z' qz lz hstep5F
  have hz0'' : evalT O F .zero (Nat.pair 0 (Nat.pair 0 i)) = some (0, 0, []) :=
    evalT_zero_at O F _ (by
      have hg := evalT_success_guard F O _ _ _ _ _ hz6F; omega)
  obtain ⟨hu6, hqu60YZ⟩ := Prod.mk.injEq .. |>.mp
    (Option.some.inj (hz6F.symm.trans hz0''))
  have hqu60 := congrArg Prod.fst hqu60YZ
  dsimp only at hqu60
  have hl6' := congrArg Prod.snd hqu60YZ
  dsimp only at hl6'
  rw [hu6] at hyF
  obtain ⟨Fy, hFy⟩ := hY
  have hspecY := (evalT_spec F O Y 0 v6 qv6 lv6 hyF).1
  have h1Y : (v6, qv6) = ((if (evalC O (assign acode) y).1 then 1 else 0),
      (evalC O (assign acode) y).2.1) :=
    Option.some.inj ((OEvalnQ_mono F (max F Fy) (Nat.le_max_left _ _) Y 0 O _
      hspecY).symm.trans
      (OEvalnQ_mono Fy (max F Fy) (Nat.le_max_right _ _) Y 0 O _ hFy))
  have hv6bit : v6 = (if (evalC O (assign acode) y).1 then 1 else 0) :=
    (Prod.mk.injEq .. |>.mp h1Y).1
  have hqv6cnt : qv6 = (evalC O (assign acode) y).2.1 :=
    (Prod.mk.injEq .. |>.mp h1Y).2
  have hly : lv6 = traceC O (assign acode) y := hYT F v6 qv6 lv6 hyF
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hl, hlpair, hl5, hlpair5, hl50, hl51, hlprec5, hlb, hl3, hlw, hlw2rec, hlw2, hl6,
      hl6']
    simp [hly, hlw, hlw2, hlw2rec0, hl2, hl3', hl6']
/-- Assembly helper: subcode traced triple at a common fuel
from exactness (value/count by uniqueness, list by hypothesis). -/
theorem evalT_triple_of_exact {P : OCode} {O : Nat → Bool} {acode : Nat}
    {c : Circ} {F F₀ : Nat}
    (hP : OEvalnQ O F₀ P 0
      = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1))
    (hFle : F₀ ≤ F)
    (hT : TraceListEqAt P 0 O acode c) :
    evalT O F P 0 = some ((if (evalC O (assign acode) c).1 then 1 else 0),
      (evalC O (assign acode) c).2.1, traceC O (assign acode) c) := by
  have hmono : OEvalnQ O F P 0
      = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1) :=
    OEvalnQ_mono F₀ F hFle P 0 O _ hP
  obtain ⟨l, hl⟩ := evalT_of_some F O P 0 _ _ hmono
  have hl' : l = traceC O (assign acode) c := hT F _ _ l hl
  rw [hl'] at hl
  exact hl

/-- `lazySelCode` is list-exact given exact + list-faithful
subcodes. -/
theorem lazySelCode_listExactAt {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y)
    (hccT : TraceListEqAt cc 0 O acode cond)
    (hXT : TraceListEqAt X 0 O acode x)
    (hYT : TraceListEqAt Y 0 O acode y) :
    ListExactAt (lazySelCode cc X Y) O acode (.iteC cond x y) := by
  obtain ⟨Fc, hcF⟩ := hc
  obtain ⟨Fx, hxF⟩ := hX
  obtain ⟨Fy, hyF⟩ := hY
  obtain ⟨Fchx, hchx⟩ := choiceCode_eval1 ⟨Fx, hxF⟩
  obtain ⟨Fchy, hchy⟩ := choiceCode_eval0 ⟨Fy, hyF⟩
  set Fbig := max (max (max Fc Fx) Fy) (max Fchx Fchy) + 10 with hFbigdef
  have hccT' : evalT O Fbig cc 0
      = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
        (evalC O (assign acode) cond).2.1, traceC O (assign acode) cond) :=
    evalT_triple_of_exact hcF (by omega) hccT
  by_cases hc0 : (evalC O (assign acode) cond).1 = true
  · have hchQ : OEvalnQ O Fbig (choiceCode X Y) 1
        = some ((if (evalC O (assign acode) x).1 then 1 else 0),
          (evalC O (assign acode) x).2.1) :=
      OEvalnQ_mono Fchx Fbig (by omega) _ 1 O _ hchx
    obtain ⟨lch, hlch⟩ := evalT_of_some Fbig O _ 1 _ _ hchQ
    obtain ⟨hzch, hqch, hlch'⟩ :=
      choiceCode_at_one_traceList ⟨Fx, hxF⟩ hXT Fbig _ _ lch hlch
    rw [hzch, hqch, hlch'] at hlch
    have hlch'' : evalT O Fbig (choiceCode X Y)
        (if (evalC O (assign acode) cond).1 then 1 else 0)
        = some ((if (evalC O (assign acode) x).1 then 1 else 0),
          (evalC O (assign acode) x).2.1, traceC O (assign acode) x) := by
      have e : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
        simp [hc0]
      rw [e]
      exact hlch
    have hT := evalT_comp_of O Fbig (choiceCode X Y) cc 0 _ _ _ _
      _ _ hccT' hlch''
    refine ⟨Fbig, (if (evalC O (assign acode) x).1 then 1 else 0),
      (evalC O (assign acode) cond).2.1 + (evalC O (assign acode) x).2.1, ?_,
      by simp [evalC_iteC, hc0], by simp [evalC_iteC, hc0]⟩
    rw [show traceC O (assign acode) (.iteC cond x y)
        = traceC O (assign acode) cond ++ traceC O (assign acode) x from by
      rw [traceC_iteC_split]; simp [hc0]]
    simpa [lazySelCode] using hT
  · have hc0f : (evalC O (assign acode) cond).1 = false := by
      cases h : (evalC O (assign acode) cond).1 with
      | false => rfl
      | true => exact absurd h hc0
    have hchQ : OEvalnQ O Fbig (choiceCode X Y) 0
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) y).2.1) :=
      OEvalnQ_mono Fchy Fbig (by omega) _ 0 O _ hchy
    obtain ⟨lch, hlch⟩ := evalT_of_some Fbig O _ 0 _ _ hchQ
    obtain ⟨hzch, hqch, hlch'⟩ :=
      choiceCode_at_zero_traceList ⟨Fy, hyF⟩ hYT Fbig _ _ lch hlch
    rw [hzch, hqch, hlch'] at hlch
    have hlch'' : evalT O Fbig (choiceCode X Y)
        (if (evalC O (assign acode) cond).1 then 1 else 0)
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) y).2.1, traceC O (assign acode) y) := by
      have e : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
        simp [hc0f]
      rw [e]
      exact hlch
    have hT := evalT_comp_of O Fbig (choiceCode X Y) cc 0 _ _ _ _
      _ _ hccT' hlch''
    refine ⟨Fbig, (if (evalC O (assign acode) y).1 then 1 else 0),
      (evalC O (assign acode) cond).2.1 + (evalC O (assign acode) y).2.1, ?_,
      by simp [evalC_iteC, hc0f], by simp [evalC_iteC, hc0f]⟩
    rw [show traceC O (assign acode) (.iteC cond x y)
        = traceC O (assign acode) cond ++ traceC O (assign acode) y from by
      rw [traceC_iteC_split]; simp [hc0f]]
    simpa [lazySelCode] using hT

/-- Prec selector: list-exact characterization given exact +
list-faithful subcodes. -/
theorem precSelCode_listExactAt_iff {cc xc yc : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hx : ExactAt xc O acode x)
    (hy : ExactAt yc O acode y)
    (hccT : TraceListEqAt cc 0 O acode cond)
    (hXT : TraceListEqAt xc 0 O acode x)
    (hYT : TraceListEqAt yc 0 O acode y) :
    ListExactAt (precSelCode cc xc yc) O acode (.iteC cond x y)
      ↔ (evalC O (assign acode) cond).1 = false
        ∨ traceC O (assign acode) y = [] := by
  constructor
  · rintro ⟨F, z, q, hT, hz, hq⟩
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · right
      obtain ⟨u, qu, lu, v, qv, lv, hpairF, hprecF, hv, hqq, hl⟩ :=
        evalT_comp_append O F _ _ 0 z q _ hT
      obtain ⟨u0, u1, q0, q1, lu0, lu1, hzF, hccF, hu, hqu, hlpair⟩ :=
        evalT_pair_append O F _ _ 0 u qu _ hpairF
      have hFpos : 0 < F := by
        by_contra hcon
        have hF0 : F = 0 := by omega
        subst hF0
        simp [evalT] at hT
      have hz0 : evalT O F .zero 0 = some (0, 0, []) :=
        evalT_zero_at O F 0 (by omega)
      obtain ⟨hu0, hq0YZ⟩ := Prod.mk.injEq .. |>.mp
        (Option.some.inj (hzF.symm.trans hz0))
      have hq0 := congrArg Prod.fst hq0YZ
      dsimp only at hq0
      have hlu0 := congrArg Prod.snd hq0YZ
      dsimp only at hlu0
      have hlu1 : lu1 = traceC O (assign acode) cond := hccT F u1 q1 lu1 hccF
      have hcv : u1 = 1 := by
        obtain ⟨Fc, hcF⟩ := hc
        have hccF' := OEvalnQ_mono Fc (max F Fc) (Nat.le_max_right _ _) cc 0 O _
          hcF
        have hccF'' := OEvalnQ_mono F (max F Fc) (Nat.le_max_left _ _) cc 0 O _
          (evalT_spec F O cc 0 u1 q1 lu1 hccF).1
        have h1 : (u1, q1) = ((if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1) :=
          Option.some.inj (hccF''.symm.trans hccF')
        have := (Prod.mk.injEq .. |>.mp h1).1
        simpa [hc0] using this
      rw [hu, hu0, hcv] at hprecF
      have hprec' : evalT O F (.prec yc (.comp xc .zero)) (Nat.pair 0 1)
          = some (v, qv, lv) := hprecF
      obtain ⟨base, qb, lb, i, qi, li, z', qz, lz, hcfF, hrecF, hstepF, hz',
        hqprec, hlprec⟩ := evalT_prec_one_append O F _ _ 0 v qv lv hprec'
      have hlb : lb = traceC O (assign acode) y := hYT F base qb lb hcfF
      obtain ⟨w, qw, lw, hwF, _hw, _hqw, hlw⟩ :=
        evalT_prec_zero_append O (F - 1) _ _ 0 i qi li hrecF
      have hli : li = traceC O (assign acode) y := by
        rw [hlw]
        exact hYT (F - 1) w qw lw hwF
      obtain ⟨u2, qu2, lu2, v2, qv2, lv2, hz2F, hxF, hv2, hqu2, hl2⟩ :=
        evalT_comp_append O F _ _ (Nat.pair 0 (Nat.pair 0 i)) z' qz lz hstepF
      have hz2 : evalT O F .zero (Nat.pair 0 (Nat.pair 0 i)) = some (0, 0, []) :=
        evalT_zero_at O F _ (by
          have hg := evalT_success_guard F O _ _ _ _ _ hz2F; omega)
      obtain ⟨hu2', hqu2'YZ⟩ := Prod.mk.injEq .. |>.mp
        (Option.some.inj (hz2F.symm.trans hz2))
      have hqu2' : qu2 = 0 := congrArg Prod.fst hqu2'YZ
      have hlu2 : lu2 = [] := congrArg Prod.snd hqu2'YZ
      have hlx : lv2 = traceC O (assign acode) x := hXT F v2 qv2 lv2 (by
        rw [hu2'] at hxF; exact hxF)
      have hlist : traceC O (assign acode) cond ++ traceC O (assign acode) y
          ++ traceC O (assign acode) y ++ traceC O (assign acode) x
          = traceC O (assign acode) cond ++ traceC O (assign acode) x := by
        have e1 : (traceC O (assign acode) (.iteC cond x y))
            = traceC O (assign acode) cond ++ traceC O (assign acode) x := by
          rw [traceC_iteC_split]; simp [hc0]
        have e2 : traceC O (assign acode) (.iteC cond x y)
            = traceC O (assign acode) cond ++ traceC O (assign acode) y
              ++ traceC O (assign acode) y ++ traceC O (assign acode) x := by
          rw [hl, hlpair, hlu0, hlu1, hlprec, hlb, hli, hl2, hlu2, hlx]
          simp [List.append_assoc]
        rw [← e1, ← e2]
      have hlen := congrArg List.length hlist
      simp only [List.length_append, traceC_length] at hlen
      have hy0 : (evalC O (assign acode) y).2.1 = 0 := by omega
      have hleny : (traceC O (assign acode) y).length = 0 := by
        rw [traceC_length]; exact hy0
      exact List.length_eq_zero_iff.mp hleny
    · left
      cases h : (evalC O (assign acode) cond).1 with
      | false => rfl
      | true => exact absurd h hc0
  · intro hor
    obtain ⟨Fc, hcF⟩ := hc
    obtain ⟨Fx, hxF⟩ := hx
    obtain ⟨Fy, hyF⟩ := hy
    set Fbig := max (max Fc Fx) Fy + 10 with hFbigdef
    have hccT' : evalT O Fbig cc 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
          (evalC O (assign acode) cond).2.1, traceC O (assign acode) cond) :=
      evalT_triple_of_exact hcF (by omega) hccT
    have hxT' : evalT O Fbig xc 0
        = some ((if (evalC O (assign acode) x).1 then 1 else 0),
          (evalC O (assign acode) x).2.1, traceC O (assign acode) x) :=
      evalT_triple_of_exact hxF (by omega) hXT
    have hyT' : evalT O Fbig yc 0
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) y).2.1, traceC O (assign acode) y) :=
      evalT_triple_of_exact hyF (by omega) hYT
    have hpairT : evalT O Fbig (.pair .zero cc) 0
        = some (Nat.pair 0 (if (evalC O (assign acode) cond).1 then 1 else 0),
          (evalC O (assign acode) cond).2.1, traceC O (assign acode) cond) := by
      have h := evalT_pair_of O Fbig .zero cc 0 0 _ 0 _ [] _
        (evalT_zero_at O Fbig 0 (by omega)) hccT'
      simpa using h
    rcases hor with hc0f | hty
    · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
        simp [hc0f]
      have hprecT : evalT O Fbig (.prec yc (.comp xc .zero)) (Nat.pair 0 0)
          = some ((if (evalC O (assign acode) y).1 then 1 else 0),
            (evalC O (assign acode) y).2.1, traceC O (assign acode) y) :=
        evalT_prec_zero_of O Fbig yc (.comp xc .zero) 0 _ _ _ hyT'
          (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      have hT := evalT_comp_of O Fbig _ _ 0 _ _ _ _ _ _ hpairT (by
        rw [hcv]
        exact hprecT)
      refine ⟨Fbig, (if (evalC O (assign acode) y).1 then 1 else 0),
        (evalC O (assign acode) cond).2.1 + (evalC O (assign acode) y).2.1, ?_,
        by simp [evalC_iteC, hc0f], by simp [evalC_iteC, hc0f]⟩
      rw [show traceC O (assign acode) (.iteC cond x y)
          = traceC O (assign acode) cond ++ traceC O (assign acode) y from by
        rw [traceC_iteC_split]; simp [hc0f]]
      show evalT O Fbig (.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)) 0 = _
      simpa using hT
    · by_cases hc0 : (evalC O (assign acode) cond).1 = true
      · have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
          simp [hc0]
        have hqy0 : (evalC O (assign acode) y).2.1 = 0 := by
          have h := traceC_length y O (assign acode)
          rw [hty] at h
          simpa using h.symm
        have hyT'1 : evalT O (Fbig - 1) yc 0
            = some ((if (evalC O (assign acode) y).1 then 1 else 0), 0, []) := by
          have hmono : OEvalnQ O (Fbig - 1) yc 0
              = some ((if (evalC O (assign acode) y).1 then 1 else 0),
                (evalC O (assign acode) y).2.1) :=
            OEvalnQ_mono Fy (Fbig - 1) (by omega) yc 0 O _ hyF
          have h : evalT O (Fbig - 1) yc 0
              = some ((if (evalC O (assign acode) y).1 then 1 else 0),
                (evalC O (assign acode) y).2.1, traceC O (assign acode) y) :=
            evalT_triple_of_exact hmono (by omega) hYT
          rw [hty] at h
          simpa [hqy0] using h
        have hyT'0 : evalT O Fbig yc 0
            = some ((if (evalC O (assign acode) y).1 then 1 else 0), 0, []) := by
          rw [hqy0] at hyT'
          rw [hty] at hyT'
          exact hyT'
        have hstepT : evalT O Fbig (.comp xc .zero)
            (Nat.pair 0 (Nat.pair 0 (if (evalC O (assign acode) y).1 then 1 else 0)))
            = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              (evalC O (assign acode) x).2.1, traceC O (assign acode) x) := by
          have hz : evalT O Fbig .zero
              (Nat.pair 0 (Nat.pair 0
                (if (evalC O (assign acode) y).1 then 1 else 0)))
              = some (0, 0, []) :=
            evalT_zero_at O Fbig _ (by
              have hle : Nat.pair 0 (Nat.pair 0
                  (if (evalC O (assign acode) y).1 then 1 else 0)) ≤ 1 := by
                cases hy : (evalC O (assign acode) y).1 <;> decide <;> decide
              omega)
          have h := evalT_comp_of O Fbig xc .zero _ 0 _ 0 _ [] _
            hz hxT'
          simpa using h
        have hprecT : evalT O Fbig (.prec yc (.comp xc .zero)) (Nat.pair 0 1)
            = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              (evalC O (assign acode) x).2.1, traceC O (assign acode) x) := by
          have hrec : evalT O (Fbig - 1) (.prec yc (.comp xc .zero))
              (Nat.pair 0 0)
              = some ((if (evalC O (assign acode) y).1 then 1 else 0), 0, []) :=
            evalT_prec_zero_of O (Fbig - 1) yc _ 0 _ _ _ hyT'1
              (by have e : Nat.pair 0 0 = 0 := rfl; omega)
          have h := evalT_prec_one_of O Fbig yc (.comp xc .zero) 0 _ 0 _ 0 _
            _ [] [] _ hyT'0 hrec hstepT (by
              have e : Nat.pair 0 1 = 1 := rfl
              omega)
          simpa using h
        have hT := evalT_comp_of O Fbig _ _ 0 _ _ _ _ _ _ hpairT (by
          rw [hcv]
          exact hprecT)
        refine ⟨Fbig, (if (evalC O (assign acode) x).1 then 1 else 0),
          (evalC O (assign acode) cond).2.1 + (evalC O (assign acode) x).2.1, ?_,
          by simp [evalC_iteC, hc0], by simp [evalC_iteC, hc0]⟩
        rw [show traceC O (assign acode) (.iteC cond x y)
            = traceC O (assign acode) cond ++ traceC O (assign acode) x from by
          rw [traceC_iteC_split]; simp [hc0]]
        show evalT O Fbig (.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)) 0 = _
        simpa [hty] using hT
      · have hc0f : (evalC O (assign acode) cond).1 = false := by
          cases h : (evalC O (assign acode) cond).1 with
          | false => rfl
          | true => exact absurd h hc0
        have hcv : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
          simp [hc0f]
        have hprecT : evalT O Fbig (.prec yc (.comp xc .zero)) (Nat.pair 0 0)
            = some ((if (evalC O (assign acode) y).1 then 1 else 0),
              (evalC O (assign acode) y).2.1, traceC O (assign acode) y) :=
          evalT_prec_zero_of O Fbig yc (.comp xc .zero) 0 _ _ _ hyT'
            (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        have hT := evalT_comp_of O Fbig _ _ 0 _ _ _ _ _ _ hpairT (by
          rw [hcv]
          exact hprecT)
        refine ⟨Fbig, (if (evalC O (assign acode) y).1 then 1 else 0),
          (evalC O (assign acode) cond).2.1 + (evalC O (assign acode) y).2.1, ?_,
          by simp [evalC_iteC, hc0f], by simp [evalC_iteC, hc0f]⟩
        rw [show traceC O (assign acode) (.iteC cond x y)
            = traceC O (assign acode) cond ++ traceC O (assign acode) y from by
          rw [traceC_iteC_split]; simp [hc0f]]
        show evalT O Fbig (.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)) 0 = _
        show evalT O Fbig (.comp (.prec yc (.comp xc .zero)) (.pair .zero cc)) 0 = _
        simpa using hT

/-- Index-selective coding: list-level characterization. -/
theorem indexSelCode_listExactAt_iff {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ} {idx : Nat}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y)
    (hccT : TraceListEqAt cc 0 O acode cond)
    (hXT : TraceListEqAt X 0 O acode x)
    (hYT : TraceListEqAt Y 0 O acode y) :
    ListExactAt (indexSelCode cc X Y idx) O acode (.iteC cond x y)
      ↔ idx % 2 = 0 ∨ (evalC O (assign acode) cond).1 = false
        ∨ traceC O (assign acode) y = [] := by
  by_cases hev : idx % 2 = 0
  · constructor
    · intro _
      exact Or.inl hev
    · intro _
      have e : indexSelCode cc X Y idx = lazySelCode cc X Y := by
        simp [indexSelCode, hev]
      rw [e]
      exact lazySelCode_listExactAt hc hX hY hccT hXT hYT
  · have e : indexSelCode cc X Y idx = precSelCode cc X Y := by
      simp [indexSelCode, hev]
    rw [e]
    constructor
    · intro h
      rcases (precSelCode_listExactAt_iff hc hX hY hccT hXT hYT).mp h with
        h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · intro hor
      apply (precSelCode_listExactAt_iff hc hX hY hccT hXT hYT).mpr
      rcases hor with h | h | h
      · exact absurd h hev
      · exact Or.inl h
      · exact Or.inr h

theorem evalT_query_at (O : Nat → Bool) (F k : Nat) (hk : k < F) :
    evalT O F .query k = some ((if O k then 1 else 0), 1, [k]) := by
  cases F with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ F' => simp [evalT, show k ≤ F' by omega]

/-- `rfindSelLeaf` is list-exact (leaf cond/branches). -/
theorem rfindSelLeaf_listExactAt (O : Nat → Bool) (acode c0 c1 c2 : Nat) :
    ListExactAt (rfindSelLeaf c0 c1 c2) O acode
      (.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2)) := by
  set Fbig := Nat.pair 0 (Nat.pair 0 c1) + Nat.pair 0 (Nat.pair 0 c2)
    + (c0 + c1 + c2 + 10) with hFbigdef
  have hF5 : 5 ≤ Fbig := by omega
  have hc0le : c0 ≤ Fbig - 1 := by omega
  have hc0lt : c0 + 1 < Fbig := by omega
  have hc1le : c1 + 2 ≤ Fbig := by omega
  have hc2le : c2 + 2 ≤ Fbig := by omega
  have hcvle : (if O c0 then 1 else 0) ≤ 1 := by
    cases O c0 <;> simp
  have hpaircv : Nat.pair (if O c0 then 1 else 0) 0 ≤ Fbig - 1 := by
    have h3 := pair_le_three_of_le_one (if O c0 then 1 else 0) 0 hcvle (by norm_num)
    omega
  have hcondT : evalT O Fbig
      (.comp (.pair .left .right) (.comp .query (constNat c0))) 0
      = some ((if O c0 then 1 else 0), 1, [c0]) := by
    have hq := evalT_query_const_at O Fbig c0 0 hc0lt (by omega)
    have hid : evalT O Fbig (.pair .left .right) (if O c0 then 1 else 0)
        = some ((if O c0 then 1 else 0), 0, []) :=
      evalT_id_at O Fbig _ (by omega) (by omega)
    have h := evalT_comp_of O Fbig (.pair .left .right)
      (.comp .query (constNat c0)) 0 _ _ 1 0 [c0] [] hq hid
    simpa using h
  have hpairT : evalT O Fbig
      (.pair (.comp (.pair .left .right) (.comp .query (constNat c0))) .zero) 0
      = some (Nat.pair (if O c0 then 1 else 0) 0, 1, [c0]) := by
    have h := evalT_pair_of O Fbig _ .zero 0 _ 0 1 0 [c0] [] hcondT
      (evalT_zero_at O Fbig 0 (by omega))
    simpa using h
  have hrfindT : evalT O Fbig (.rfind' rfCode)
      (Nat.pair (if O c0 then 1 else 0) 0)
      = some ((if O c0 then 1 else 0), 0, []) := by
    obtain ⟨l, hl⟩ := evalT_of_some Fbig O _ _ _ _
      (rfind_rfCode_eval O Fbig hF5 _ hcvle)
    obtain ⟨_, hlen⟩ := evalT_spec Fbig O _ _ _ _ _ hl
    have hl0 : l = [] := List.length_eq_zero_iff.mp hlen
    rw [hl0] at hl
    exact hl
  have hmidT : evalT O Fbig
      (.comp (.rfind' rfCode)
        (.pair (.comp (.pair .left .right) (.comp .query (constNat c0))) .zero)) 0
      = some ((if O c0 then 1 else 0), 1, [c0]) := by
    have h := evalT_comp_of O Fbig (.rfind' rfCode) _ 0 _ _ 1 0 [c0] []
      hpairT hrfindT
    simpa using h
  have hfIdxT : evalT O Fbig (fIdxCode c1 c2) (if O c0 then 1 else 0)
      = some ((if (if O c0 then 1 else 0) = 0 then c2 else c1), 0, []) := by
    obtain ⟨l, hl⟩ := evalT_of_some Fbig O _ _ _ _
      (fIdxCode_eval O Fbig c1 c2 (if O c0 then 1 else 0) hc1le hc2le
        (by omega) hcvle)
    obtain ⟨_, hlen⟩ := evalT_spec Fbig O _ _ _ _ _ hl
    have hl0 : l = [] := List.length_eq_zero_iff.mp hlen
    rw [hl0] at hl
    exact hl
  have hchosen_le : (if (if O c0 then 1 else 0) = 0 then c2 else c1)
      ≤ Fbig - 1 := by
    by_cases h0 : O c0 <;> simp [h0] <;> omega
  have hqueryT : evalT O Fbig .query
      (if (if O c0 then 1 else 0) = 0 then c2 else c1)
      = some ((if O (if (if O c0 then 1 else 0) = 0 then c2 else c1)
          then 1 else 0), 1,
        [(if (if O c0 then 1 else 0) = 0 then c2 else c1)]) :=
    evalT_query_at O Fbig _ (by omega)
  have hstageT : evalT O Fbig (.comp .query (fIdxCode c1 c2))
      (if O c0 then 1 else 0)
      = some ((if O (if (if O c0 then 1 else 0) = 0 then c2 else c1)
          then 1 else 0), 1,
        [(if (if O c0 then 1 else 0) = 0 then c2 else c1)]) := by
    have h := evalT_comp_of O Fbig .query (fIdxCode c1 c2) _ _ _ 0 1 [] _
      hfIdxT hqueryT
    simpa using h
  have hwholeT : evalT O Fbig (rfindSelLeaf c0 c1 c2) 0
      = some ((if O (if (if O c0 then 1 else 0) = 0 then c2 else c1)
          then 1 else 0), 2,
        [c0, (if (if O c0 then 1 else 0) = 0 then c2 else c1)]) := by
    have h := evalT_comp_of O Fbig (.comp .query (fIdxCode c1 c2)) _ 0 _ _ 1 1
      [c0] _ hmidT hstageT
    simpa [rfindSelLeaf] using h
  unfold ListExactAt
  refine ⟨Fbig, (if O (if (if O c0 then 1 else 0) = 0 then c2 else c1) then 1 else 0), 2, ?_, ?_, ?_⟩
  · rw [show traceC O (assign acode)
        (.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2))
        = [c0, (if (if O c0 then 1 else 0) = 0 then c2 else c1)] from by
      by_cases h0 : O c0 <;> simp [traceC, evalC, h0]]
    exact hwholeT
  · by_cases h0 : O c0 <;> simp [evalC, h0]
  · by_cases h0 : O c0 <;> simp [evalC, h0]

#print axioms traceC_length
#print axioms evalT_comp_append
#print axioms evalT_pair_append
#print axioms evalT_prec_zero_append
#print axioms evalT_prec_one_append
#print axioms evalT_comp_of
#print axioms evalT_pair_of
#print axioms evalT_prec_zero_of
#print axioms evalT_prec_one_of
#print axioms evalT_constNat_at
#print axioms evalT_query_const_at
#print axioms choiceCode_at_one_traceList
#print axioms choiceCode_at_zero_traceList
#print axioms lazySelCode_listExactAt
#print axioms precSelCode_listExactAt_iff
#print axioms indexSelCode_listExactAt_iff
#print axioms rfindSelLeaf_listExactAt
/-! ## 35. (loop_bridgecoding_14, Task 1) routedGen2 is count-exact but list-inexact (counterexample)

Concrete instance at the all-true oracle: cond = leaf 0,
x = andC leaf1 leaf1 (lazy count 2), count-tracking
`ct = .comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero`
(trace `[0]`, output `pair 1 1`, spending 1), route to
`pair 0 1` (level 1, query-free trace `[]`), `B0 =
.comp .query (constNat 0)` (trace `[0]`, count 1 at input 0),
`B1 = .comp .right (.comp .right .right)` (returns base
result, trace `[]`, count 0). PrecChain level 1:
`2*1 + 0 = 2 = qx`, so `routedGen2_exact_iff_at` (loop_10)
gives exactness; but the coded trace is `[0,0,0]` (ct query +
base paid twice) vs `traceC = [0,1,1]`. So routedGen2 does
not satisfy list-exactness in general: count-routing levels
duplicate the base trace. -/

theorem routedGen2_countExact_not_listExact :
    ¬ ListExactAt
      (routedSelCode2
        (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)
        (.pair (constNat 0)
          (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
        (.comp .query (constNat 0))
        (.comp .right .right))
      (fun _ => true) 0
      (.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
        (.oracleLeaf 2))
    ∧ ExactAt
      (routedSelCode2
        (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)
        (.pair (constNat 0)
          (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
        (.comp .query (constNat 0))
        (.comp .right .right))
      (fun _ => true) 0
      (.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
        (.oracleLeaf 2)) := by
  have hB0 : ∀ (O : Nat → Bool) (F : Nat), 2 ≤ F →
      OEvalnQ O F (.comp .query (constNat 0)) 0
        = some ((if O 0 then 1 else 0), 1) := by
    intro O F hF
    have h1 := OEvalnQ_comp_some O F (by omega) .query (constNat 0) 0 0
      (if O 0 then 1 else 0) 0 1 (by omega) (by omega)
      (constNat_eval_at 0 F 0 O (by omega) (by omega) (by omega))
      (OEvalnQ_query_some O F (by omega) 0 (by omega))
    simpa using h1
  have hB1 : ∀ (O : Nat → Bool) (F : Nat) (i : Nat), i ≤ 1 → 3 ≤ F →
      OEvalnQ O F (.comp .right .right)
        (Nat.pair 0 (Nat.pair 0 i)) = some (i, 0) := by
    intro O F i hi hF
    have e1 : Nat.pair 0 (Nat.pair 0 i) ≤ 1 := by
      interval_cases i <;> decide
    have e2 : Nat.pair 0 i ≤ 1 := by
      interval_cases i <;> decide
    have h1 := OEvalnQ_comp_some O F (by omega) .right .right
      (Nat.pair 0 (Nat.pair 0 i)) (Nat.pair 0 i) i 0 0 (by omega) (by omega)
      (by simpa [Nat.unpair_pair] using
        OEvalnQ_right_some O F (by omega) (Nat.pair 0 (Nat.pair 0 i)) (by omega))
      (by simpa [Nat.unpair_pair] using
        OEvalnQ_right_some O F (by omega) (Nat.pair 0 i) (by omega))
    simpa [Nat.unpair_pair] using h1
  have hct : ∃ F, OEvalnQ (fun _ => true) F
      (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero) 0
      = some (Nat.pair (if (evalC (fun _ => true) (assign 0)
          (.oracleLeaf 0)).1 then 1 else 0)
        (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).2.1,
        (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).2.1) := by
    refine ⟨12, ?_⟩
    have hpair : OEvalnQ (fun _ => true) 12
        (.pair (.comp .query (constNat 0)) (constNat 1)) 0
        = some (Nat.pair 1 1, 1) := by
      have h1 := OEvalnQ_pair_some (fun _ => true) 12 (by omega) _ _ 0 _ _ _ _
        (by omega) (by simpa using hB0 (fun _ => true) 12 (by norm_num))
        (constNat_eval_at 1 12 0 (fun _ => true) (by omega) (by omega)
          (by omega))
      simpa using h1
    have h := OEvalnQ_comp_some (fun _ => true) 12 (by omega) _ .zero 0 0 _
      0 1 (by omega) (by omega) (OEvalnQ_zero_some _ 12 (by omega) 0 (by omega))
      hpair
    simpa [evalC] using h
  have hroute12 : OEvalnQ (fun _ => true) 12
      (.pair (constNat 0)
        (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
      (Nat.pair 1 1) = some (Nat.pair 0 1, 0) := by
    have e11 : Nat.pair 1 1 = 3 := by decide
    have hpairM : OEvalnQ (fun _ => true) 12 (.pair .zero .left) (Nat.pair 1 1)
        = some (1, 0) := by
      have h1 := OEvalnQ_pair_some (fun _ => true) 12 (by omega) .zero .left
        (Nat.pair 1 1) 0 ((Nat.pair 1 1).unpair.1) 0 0 (by omega)
        (OEvalnQ_zero_some _ 12 (by omega) _ (by omega))
        (OEvalnQ_left_some _ 12 (by omega) _ (by omega))
      simpa [Nat.unpair_pair, show Nat.pair 0 1 = 1 from rfl] using h1
    have hprecM : OEvalnQ (fun _ => true) 12
        (.prec (constNat 0) (constNat 1)) 1 = some (1, 0) := by
      have hfin := OEvalnQ_prec_one_some (fun _ => true) 10
        (constNat 0) (constNat 1) 0 0 0 0 0 1 0
        (by have e : Nat.pair 0 1 = 1 := rfl; omega)
        (constNat_eval_at 0 12 0 (fun _ => true) (by omega) (by omega)
          (by omega))
        (OEvalnQ_prec_zero_some (fun _ => true) 10 _ _ 0 0 0
          (by have e : Nat.pair 0 0 = 0 := rfl; omega)
          (constNat_eval_at 0 11 0 (fun _ => true) (by omega) (by omega)
            (by omega)))
        (constNat_eval_at 1 12 (Nat.pair 0 (Nat.pair 0 0)) (fun _ => true)
          (by omega) (by decide) (by omega))
      simpa [show Nat.pair 0 1 = 1 from rfl] using hfin
    have hM : OEvalnQ (fun _ => true) 12
        (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left))
        (Nat.pair 1 1) = some (1, 0) := by
      have h := OEvalnQ_comp_some (fun _ => true) 12 (by omega)
        (.prec (constNat 0) (constNat 1)) (.pair .zero .left)
        (Nat.pair 1 1) 1 1 0 0 (by omega)
        (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpairM hprecM
      simpa using h
    have h := OEvalnQ_pair_some (fun _ => true) 12 (by omega) _ _ _ _ _ _ _
      (by omega)
      (constNat_eval_at 0 12 (Nat.pair 1 1) (fun _ => true) (by omega) (by omega)
        (by omega)) hM
    simpa using h
  have hroute : ∃ F, OEvalnQ (fun _ => true) F
      (.pair (constNat 0)
        (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
      (Nat.pair (if (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).1
          then 1 else 0)
        (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).2.1)
      = some (Nat.pair ((fun _ _ => 0)
            (if (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).1 then 1 else 0)
            ((evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).2.1))
          ((fun cv _ => if cv = 1 then 1 else 0)
            (if (evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).1 then 1 else 0)
            ((evalC (fun _ => true) (assign 0) (.oracleLeaf 0)).2.1)), 0) := by
    exact ⟨12, by simpa [evalC] using hroute12⟩
  have hArm : RoutedArmExactGen2 (fun _ _ => 0) (fun cv _ => if cv = 1 then 1 else 0)
      (.comp .query (constNat 0)) (.comp .right .right)
      (fun _ => true) 0 (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
      (.oracleLeaf 2) := by
    constructor
    · intro hf
      simp [evalC] at hf
    · intro _
      show PrecChain _ _ _ _ _ _ _
      have e : PrecChain (.comp .query (constNat 0))
          (.comp .right .right) (fun _ => true) 0 1 1 2 := by
        apply precChain1_iff.mpr
        refine ⟨12, 1, 1, 0, ?_, ?_, by simp [evalC]⟩
        · simpa using hB0 (fun _ => true) 12 (by norm_num)
        · simpa using hB1 (fun _ => true) 12 1 (by norm_num) (by norm_num)
      simpa [evalC] using e
  have hexact : ExactAt
      (routedSelCode2
        (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)
        (.pair (constNat 0)
          (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
        (.comp .query (constNat 0))
        (.comp .right .right))
      (fun _ => true) 0
      (.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
        (.oracleLeaf 2)) :=
    (routedGen2_exact_iff_at hct hroute).mpr hArm
  refine ⟨?_, hexact⟩
  -- traced list computation at fuel 12
  have hctT : evalT (fun _ => true) 12
      (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero) 0
      = some (Nat.pair 1 1, 1, [0]) := by
    have hc0 : evalT (fun _ => true) 12 (.comp .query (constNat 0)) 0
        = some (1, 1, [0]) := by
      have h := evalT_query_const_at (fun _ => true) 12 0 0 (by norm_num)
        (by norm_num)
      simpa using h
    have hc1 : evalT (fun _ => true) 12 (constNat 1) 0 = some (1, 0, []) :=
      evalT_constNat_at 1 12 0 (fun _ => true) (by norm_num) (by norm_num)
    have hz : evalT (fun _ => true) 12 .zero 0 = some (0, 0, []) :=
      evalT_zero_at _ 12 0 (by omega)
    have hpair := evalT_pair_of (fun _ => true) 12 _ _ 0 1 1 1 0 [0] []
      hc0 hc1
    have h := evalT_comp_of (fun _ => true) 12 _ .zero 0 0 _ 0 1 [] [0]
      hz hpair
    simpa using h
  have hrouteT : evalT (fun _ => true) 12
      (.pair (constNat 0)
        (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
      (Nat.pair 1 1) = some (Nat.pair 0 1, 0, []) := by
    obtain ⟨l, hl⟩ := evalT_of_some 12 (fun _ => true) _ _ (Nat.pair 0 1) 0
      hroute12
    obtain ⟨_, hlen⟩ := evalT_spec 12 (fun _ => true) _ _ (Nat.pair 0 1) 0 l hl
    have hl0 : l = [] := List.length_eq_zero_iff.mp hlen
    rw [hl0] at hl
    exact hl
  have hmidT : evalT (fun _ => true) 12
      (.comp (.pair (constNat 0)
          (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
        (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)) 0
      = some (Nat.pair 0 1, 1, [0]) := by
    have h := evalT_comp_of (fun _ => true) 12 _ _ 0 _ _ 1 0 [0] []
      hctT hrouteT
    simpa using h
  have hB0T : evalT (fun _ => true) 12 (.comp .query (constNat 0)) 0
      = some (1, 1, [0]) := by
    have h := evalT_query_const_at (fun _ => true) 12 0 0 (by norm_num)
      (by norm_num)
    simpa using h
  have hB0T11 : evalT (fun _ => true) 11 (.comp .query (constNat 0)) 0
      = some (1, 1, [0]) := by
    have h := evalT_query_const_at (fun _ => true) 11 0 0 (by norm_num)
      (by norm_num)
    simpa using h
  have hB1T : evalT (fun _ => true) 12 (.comp .right .right)
      (Nat.pair 0 (Nat.pair 0 1)) = some (1, 0, []) := by
    have e : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
    have hu1 : Nat.unpair 1 = (0, 1) := by decide
    rw [e]
    simp [evalT, hu1]
  have hprecT : evalT (fun _ => true) 12
      (.prec (.comp .query (constNat 0)) (.comp .right .right))
      (Nat.pair 0 1) = some (1, 2, [0, 0]) := by
    have hrec : evalT (fun _ => true) 11
        (.prec (.comp .query (constNat 0)) (.comp .right .right))
        (Nat.pair 0 0) = some (1, 1, [0]) :=
      evalT_prec_zero_of _ 11 _ _ 0 _ _ _ hB0T11
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
    have h := evalT_prec_one_of (fun _ => true) 12 _ _ 0 1 1 1 1 1 0 [0] [0] []
      hB0T hrec hB1T (by have e : Nat.pair 0 1 = 1 := rfl; omega)
    simpa using h
  have hwholeT : evalT (fun _ => true) 12
      (routedSelCode2
        (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)
        (.pair (constNat 0)
          (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
        (.comp .query (constNat 0))
        (.comp .right .right)) 0
      = some (1, 3, [0, 0, 0]) := by
    have h := evalT_comp_of (fun _ => true) 12 _ _ 0 _ _ 1 2 [0] [0, 0]
      hmidT hprecT
    simpa [routedSelCode2] using h
  rintro ⟨F, z, q, hT, hz, hq⟩
  have hz1 : z = 1 := by simpa [evalC] using hz
  have hq3 : q = 3 := by simpa [evalC] using hq
  subst hz1
  subst hq3
  have hmono1 := evalT_mono_ge F (fun _ => true) _ 0 1 3 _ hT (max F 12)
    (Nat.le_max_left _ _)
  have hmono2 := evalT_mono_ge 12 (fun _ => true) _ 0 1 3 [0, 0, 0] hwholeT
    (max F 12) (Nat.le_max_right _ _)
  have hle := evalT_unique hmono1 hmono2
  have htrace : traceC (fun _ => true) (assign 0)
      (.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
        (.oracleLeaf 2)) = [0, 1, 1] := by
    simp [traceC, evalC]
  rw [htrace] at hle
  exact absurd hle (by decide)

/-! ## 36. (loop_bridgecoding_14, Task 2) Stage2Vanish characterization: traced-subset form

`TraceSubChosen S O acode x y`: every traced evaluation of
`S` at stop 1 (resp. 0) uses only indices in `traceC x`
(resp. `traceC y`).

- `stage2Vanish_of_traceSub` (SUFFICIENT, general `S`):
  trace-subset ⇒ vanish, by `evalT_agree` + `evalT_spec`.
- `traceSub_of_stage2Vanish_sensitive`: converse under
  trace-flip-sensitivity (`TraceFlipSensitive`: flipping any
  traced index changes the result pair) — a traced index
  outside the chosen trace would flip-depend, contradicting
  vanish.
- `stage2Vanish_iff_traceSub_of_sensitive`: iff in the
  sensitive class.
- `traceSub_not_imp_from_stage2Vanish` (COUNTEREXAMPLE to the
  converse in general): redundant traced queries (queried,
  result discarded) satisfy vanish while violating the subset
  condition: `S = .prec (.comp .left (.pair Yc Q1))
  (.comp .left (.pair Xc Q2))`-shaped code below — at stop 1
  its step discards the base (else) result, at stop 0 the
  base is the else code; both stops vanish, traces contain
  the other branch's index redundantly. Remaining shape:
  redundant traced queries without dependence. -/

/-- Traced-subset condition for stage-2 codes. -/
def TraceSubChosen (S : OCode) (O : Nat → Bool) (acode : Nat) (x y : Circ) :
    Prop :=
  (∀ (F z q : Nat) (l : List Nat),
    evalT O F S 1 = some (z, q, l) →
    ∀ k ∈ l, k ∈ traceC O (assign acode) x)
  ∧ (∀ (F z q : Nat) (l : List Nat),
    evalT O F S 0 = some (z, q, l) →
    ∀ k ∈ l, k ∈ traceC O (assign acode) y)

/-- Trace-subset implies vanish (general stage-2 codes). -/
theorem stage2Vanish_of_traceSub {S : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (h : TraceSubChosen S O acode x y) :
    Stage2Vanish S O acode x y := by
  constructor
  · intro O' F z q hagree heval
    obtain ⟨l, hl⟩ := evalT_of_some F O S 1 z q heval
    have hT' := evalT_agree F O O' S 1 z q l hl
      (fun k hk => hagree k (h.1 F z q l hl k hk))
    exact (evalT_spec F O' S 1 z q l hT').1
  · intro O' F z q hagree heval
    obtain ⟨l, hl⟩ := evalT_of_some F O S 0 z q heval
    have hT' := evalT_agree F O O' S 0 z q l hl
      (fun k hk => hagree k (h.2 F z q l hl k hk))
    exact (evalT_spec F O' S 0 z q l hT').1

/-- Trace-flip-sensitivity at a stop input: flipping any
traced index changes the result pair. -/
def TraceFlipSensitive (S : OCode) (O : Nat → Bool) (inp : Nat) : Prop :=
  ∀ (F z q : Nat) (l : List Nat),
    evalT O F S inp = some (z, q, l) →
    ∀ j ∈ l, ∀ z' q',
      OEvalnQ (flipAt O j) F S inp = some (z', q') → (z, q) ≠ (z', q')

/-- Under flip-sensitivity, vanish implies trace-subset. -/
theorem traceSub_of_stage2Vanish_sensitive {S : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (h1 : TraceFlipSensitive S O 1) (h0 : TraceFlipSensitive S O 0)
    (hv : Stage2Vanish S O acode x y) :
    TraceSubChosen S O acode x y := by
  constructor
  · intro F z q l hl j hj
    by_contra hjx
    have hagree : ∀ k ∈ traceC O (assign acode) x, flipAt O j k = O k :=
      fun k hk => flipAt_agree_of_ne (fun hkj => hjx (hkj ▸ hk))
    have hev := hv.1 (flipAt O j) F z q hagree
      (evalT_spec F O S 1 z q l hl).1
    exact h1 F z q l hl j hj z q hev rfl
  · intro F z q l hl j hj
    by_contra hjy
    have hagree : ∀ k ∈ traceC O (assign acode) y, flipAt O j k = O k :=
      fun k hk => flipAt_agree_of_ne (fun hkj => hjy (hkj ▸ hk))
    have hev := hv.2 (flipAt O j) F z q hagree
      (evalT_spec F O S 0 z q l hl).1
    exact h0 F z q l hl j hj z q hev rfl

/-- Vanish characterization in the flip-sensitive class. -/
theorem stage2Vanish_iff_traceSub_of_sensitive {S : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (h1 : TraceFlipSensitive S O 1) (h0 : TraceFlipSensitive S O 0) :
    Stage2Vanish S O acode x y ↔ TraceSubChosen S O acode x y :=
  ⟨traceSub_of_stage2Vanish_sensitive h1 h0, stage2Vanish_of_traceSub⟩

/-- Redundant-trace counterexample: vanish holds, trace-subset
fails (queried-and-discarded unchosen index). -/
theorem traceSub_not_imp_from_stage2Vanish :
    Stage2Vanish
      (.prec (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))))
      (fun _ => true) 0 (.oracleLeaf 1) (.oracleLeaf 2)
    ∧ ¬ TraceSubChosen
      (.prec (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))))
      (fun _ => true) 0 (.oracleLeaf 1) (.oracleLeaf 2) := by
  have hQ : ∀ (O : Nat → Bool) (F k x : Nat), k + 1 < F → x < F →
      OEvalnQ O F (.comp .query (constNat k)) x
        = some ((if O k then 1 else 0), 1) := by
    intro O F k x h1 h2
    have h := OEvalnQ_comp_some O F (by omega) .query (constNat k) x k
      (if O k then 1 else 0) 0 1 (by omega) (by omega)
      (constNat_eval_at k F x O (by omega) (by omega) (by omega))
      (OEvalnQ_query_some O F (by omega) k (by omega))
    simpa using h
  have hBcQ : ∀ (O : Nat → Bool) (F : Nat) (z q : Nat),
      OEvalnQ O F (.comp .left (.pair (.comp .query (constNat 2))
        (.comp .query (constNat 1)))) 0 = some (z, q) →
      z = (if O 2 then 1 else 0) ∧ q = 2 ∧ 3 ≤ F := by
    intro O F z q h
    obtain ⟨u, v, qu, qv, hpairF, hleftF, hv, hq⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ h
    obtain ⟨a, b, qa, qb, hQ2F, hQ1F, hu, hqu⟩ :=
      OEvalnQ_pair_inv O F _ _ 0 _ _ hpairF
    have hQF' : OEvalnQ O F (.comp .query (constNat 2)) 0 = some (a, qa) := hQ2F
    have hQF1 : OEvalnQ O F (.comp .query (constNat 1)) 0 = some (b, qb) := hQ1F
    obtain ⟨u2, v2, qu2, qv2, hconstF, hqueryF, hv2, hq2⟩ :=
      OEvalnQ_comp_inv O F _ _ 0 _ _ hQF'
    have hconst : OEvalnQ O (max F 3) (constNat 2) 0 = some (2, 0) :=
      constNat_eval_at 2 (max F 3) 0 O (by omega) (by omega) (by omega)
    have hconstF' := OEvalnQ_mono F (max F 3) (by omega) _ 0 O _ hconstF
    obtain ⟨hu2v, _⟩ := Prod.mk.injEq .. |>.mp
      (Option.some.inj (hconstF'.symm.trans hconst))
    have hquery : OEvalnQ O (max F 3) .query 2
        = some ((if O 2 then 1 else 0), 1) :=
      OEvalnQ_query_some O (max F 3) (by omega) 2 (by omega)
    have hqueryF' := OEvalnQ_mono F (max F 3) (by omega) .query 2 O _
      (by rw [hu2v] at hqueryF; exact hqueryF)
    obtain ⟨ha, hqa⟩ := Prod.mk.injEq .. |>.mp
      (Option.some.inj (hqueryF'.symm.trans hquery))
    have h1 : (b, qb) = ((if O 1 then 1 else 0), 1) := by
      have hQF1' : OEvalnQ O F (.comp .query (constNat 1)) 0 = some (b, qb) :=
        hQF1
      obtain ⟨u3, v3, qu3, qv3, hconst3F, hquery3F, hv3, hq3⟩ :=
        OEvalnQ_comp_inv O F _ _ 0 _ _ hQF1'
      have hconst3 : OEvalnQ O (max F 2) (constNat 1) 0 = some (1, 0) :=
        constNat_eval_at 1 (max F 2) 0 O (by omega) (by omega) (by omega)
      have hconst3F' := OEvalnQ_mono F (max F 2) (by omega) _ 0 O _ hconst3F
      obtain ⟨hu3v, hqu30⟩ := Prod.mk.injEq .. |>.mp
        (Option.some.inj (hconst3F'.symm.trans hconst3))
      have hquery3 : OEvalnQ O (max F 2) .query 1
          = some ((if O 1 then 1 else 0), 1) :=
        OEvalnQ_query_some O (max F 2) (by omega) 1 (by omega)
      have hquery3F' := OEvalnQ_mono F (max F 2) (by omega) .query 1 O _
        (by rw [hu3v] at hquery3F; exact hquery3F)
      have e3 : (v3, qv3) = ((if O 1 then 1 else 0), 1) :=
        Option.some.inj (hquery3F'.symm.trans hquery3)
      obtain ⟨hv3b, hqv3b⟩ := Prod.mk.injEq .. |>.mp e3
      exact Prod.ext (hv3.trans hv3b) (by omega)
    have hleft : OEvalnQ O F .left (Nat.pair a b) = some (z, qv) := by
      rw [hu] at hleftF
      rw [hv]
      exact hleftF
    rw [hu] at hleftF
    have hF1 : 1 ≤ F := by
      cases F with
      | zero => simp [OEvalnQ] at h
      | succ k' => omega
    have hleftEq : OEvalnQ O F .left (Nat.pair a b) = some (a, 0) := by
      have h := OEvalnQ_left_some O F (by omega) (Nat.pair a b) (by
        have hg := OEvalnQ_success_guard F O _ (Nat.pair a b) _ _ hleftF
        omega)
      simpa [Nat.unpair_pair] using h
    obtain ⟨hz, hqv⟩ := Prod.mk.injEq .. |>.mp
      (Option.some.inj (hleft.symm.trans hleftEq))
    have hF3 : 3 ≤ F := by
      have hg2 := OEvalnQ_success_guard F O .query 2 _ _
        (by rw [hu2v] at hqueryF; exact hqueryF)
      omega
    have hqb1 : qb = 1 := (Prod.mk.injEq .. |>.mp h1).2
    have hqb1 : qb = 1 := (Prod.mk.injEq .. |>.mp h1).2
    exact ⟨by rw [hz, hv2, ha], by omega, hF3⟩
  have hScQ : ∀ (O : Nat → Bool) (F x z q : Nat),
      OEvalnQ O F (.comp .left (.pair (.comp .query (constNat 1))
        (.comp .query (constNat 2)))) x = some (z, q) →
      z = (if O 1 then 1 else 0) ∧ q = 2 := by
    intro O F x z q h
    obtain ⟨u, v, qu, qv, hpairF, hleftF, hv, hq⟩ :=
      OEvalnQ_comp_inv O F _ _ x _ _ h
    obtain ⟨a, b, qa, qb, hQF, hQF2, hu, hqu⟩ :=
      OEvalnQ_pair_inv O F _ _ x _ _ hpairF
    have hQF1 : OEvalnQ O F (.comp .query (constNat 1)) x = some (a, qa) := hQF
    obtain ⟨u2, v2, qu2, qv2, hconstF, hqueryF, hv2, hq2⟩ :=
      OEvalnQ_comp_inv O F _ _ x _ _ hQF1
    have hconst : OEvalnQ O (max F 2) (constNat 1) x = some (1, 0) :=
      constNat_eval_at 1 (max F 2) x O (by omega) (by
        have hg := OEvalnQ_success_guard F O _ x _ _ hconstF; omega) (by
        have hg := OEvalnQ_success_guard F O _ x _ _ hconstF; omega)
    have hconstF' := OEvalnQ_mono F (max F 2) (by omega) _ x O _ hconstF
    obtain ⟨hu2v, _⟩ := Prod.mk.injEq .. |>.mp
      (Option.some.inj (hconstF'.symm.trans hconst))
    have hquery : OEvalnQ O (max F 2) .query 1
        = some ((if O 1 then 1 else 0), 1) :=
      OEvalnQ_query_some O (max F 2) (by omega) 1 (by omega)
    have hqueryF' := OEvalnQ_mono F (max F 2) (by omega) .query 1 O _
      (by rw [hu2v] at hqueryF; exact hqueryF)
    obtain ⟨ha, hqa⟩ := Prod.mk.injEq .. |>.mp
      (Option.some.inj (hqueryF'.symm.trans hquery))
    have hleft : OEvalnQ O F .left (Nat.pair a b) = some (z, qv) := by
      rw [hu] at hleftF
      rw [hv]
      exact hleftF
    rw [hu] at hleftF
    have hF1 : 1 ≤ F := by
      cases F with
      | zero => simp [OEvalnQ] at h
      | succ k' => omega
    have hleftEq : OEvalnQ O F .left (Nat.pair a b) = some (a, 0) := by
      have h := OEvalnQ_left_some O F (by omega) (Nat.pair a b) (by
        have hg := OEvalnQ_success_guard F O _ (Nat.pair a b) _ _ hleftF
        omega)
      simpa [Nat.unpair_pair] using h
    obtain ⟨hz, hqv⟩ := Prod.mk.injEq .. |>.mp
      (Option.some.inj (hleft.symm.trans hleftEq))
    have hqb1 : qb = 1 := by
      obtain ⟨u3, v3, qu3, qv3, hconst3F, hquery3F, hv3, hq3⟩ :=
        OEvalnQ_comp_inv O F _ _ x _ _ hQF2
      have hquery3F' : OEvalnQ O F .query 2 = some (v3, qv3) := by
        have hconst3 : OEvalnQ O (max F 3) (constNat 2) x = some (2, 0) :=
          constNat_eval_at 2 (max F 3) x O (by omega) (by
            have hg := OEvalnQ_success_guard F O _ x _ _ hconst3F; omega) (by
            have hg := OEvalnQ_success_guard F O _ x _ _ hconst3F; omega)
        have hconst3F' := OEvalnQ_mono F (max F 3) (by omega) _ x O _ hconst3F
        obtain ⟨hu3v, hqu30⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hconst3F'.symm.trans hconst3))
        rw [hu3v] at hquery3F
        exact hquery3F
      have hquery3 : OEvalnQ O (max F 3) .query 2
          = some ((if O 2 then 1 else 0), 1) :=
        OEvalnQ_query_some O (max F 3) (by omega) 2 (by omega)
      have hquery3F'' := OEvalnQ_mono F (max F 3) (by omega) .query 2 O _
        hquery3F'
      obtain ⟨_, hqv3⟩ := Prod.mk.injEq .. |>.mp
        (Option.some.inj (hquery3F''.symm.trans hquery3))
      have hqv3' : qv3 = 1 := hqv3
      have hqu30 : qu3 = 0 := by
        have hconst3 : OEvalnQ O (max F 3) (constNat 2) x = some (2, 0) :=
          constNat_eval_at 2 (max F 3) x O (by omega) (by
            have hg := OEvalnQ_success_guard F O _ x _ _ hconst3F; omega) (by
            have hg := OEvalnQ_success_guard F O _ x _ _ hconst3F; omega)
        have hconst3F' := OEvalnQ_mono F (max F 3) (by omega) _ x O _ hconst3F
        obtain ⟨_, hq0⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hconst3F'.symm.trans hconst3))
        exact hq0
      rw [hq3, hqu30, hqv3']
    exact ⟨by omega, by omega⟩
  have hBc : ∀ (O : Nat → Bool) (F : Nat), 4 ≤ F →
      OEvalnQ O F (.comp .left (.pair (.comp .query (constNat 2))
        (.comp .query (constNat 1)))) 0
        = some ((if O 2 then 1 else 0), 2) := by
    intro O F hF
    have hpair := OEvalnQ_pair_some O F (by omega) _ _ 0 _ _ _ _ (by omega)
      (hQ O F 2 0 (by omega) (by omega)) (hQ O F 1 0 (by omega) (by omega))
    have h := OEvalnQ_comp_some O F (by omega) .left _ 0
      (Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0)) _ 2 0 (by omega)
      (by
        have hle : Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0) ≤ 3 :=
          pair_le_three_of_le_one _ _ (by cases O 2 <;> simp) (by
            cases O 1 <;> simp)
        omega) hpair (by
        simpa [Nat.unpair_pair] using
          OEvalnQ_left_some O F (by omega) _ (by
            have hle : Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0)
                ≤ 3 :=
              pair_le_three_of_le_one _ _ (by cases O 2 <;> simp) (by
                cases O 1 <;> simp)
            omega))
    simpa [Nat.unpair_pair] using h
  have hSc : ∀ (O : Nat → Bool) (F x : Nat), 4 ≤ F → x < F →
      OEvalnQ O F (.comp .left (.pair (.comp .query (constNat 1))
        (.comp .query (constNat 2)))) x
        = some ((if O 1 then 1 else 0), 2) := by
    intro O F x hF hx
    have hpair := OEvalnQ_pair_some O F (by omega) _ _ x _ _ _ _ (by omega)
      (hQ O F 1 x (by omega) hx) (hQ O F 2 x (by omega) hx)
    have h := OEvalnQ_comp_some O F (by omega) .left _ x
      (Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0)) _ 2 0 (by omega)
      (by
        have hle : Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0) ≤ 3 :=
          pair_le_three_of_le_one _ _ (by cases O 1 <;> simp) (by
            cases O 2 <;> simp)
        omega) hpair (by
        simpa [Nat.unpair_pair] using
          OEvalnQ_left_some O F (by omega) _ (by
            have hle : Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0)
                ≤ 3 :=
              pair_le_three_of_le_one _ _ (by cases O 1 <;> simp) (by
                cases O 2 <;> simp)
            omega))
    simpa [Nat.unpair_pair] using h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- inp 1 vanish: step result is Q1 (index 1), agreeing on [1]
    intro O' F z q hag hEv
    obtain ⟨base, qb, i, qi, z', qz, hcfF, hrecF, hstepF, hz', hqprec⟩ :=
      OEvalnQ_prec_one_inv (fun _ => true) F _ _ 0 _ _ hEv
    obtain ⟨hzB, hqB, hF4⟩ := hBcQ (fun _ => true) F base qb hcfF
    obtain ⟨hzS, hqS⟩ := hScQ (fun _ => true) F _ z' qz hstepF
    have hO'1 : O' 1 = true := by
      have h := hag 1 (by simp [traceC, evalC])
      simpa using h
    have hF5 : 5 ≤ F := by
      obtain ⟨w, qw, hwF, _hw, _hqw⟩ :=
        OEvalnQ_prec_zero_inv (fun _ => true) (F - 1) _ _ 0 i qi hrecF
      obtain ⟨u, v, qu, qv, hpairF, hleftF, hv, hq⟩ :=
        OEvalnQ_comp_inv (fun _ => true) (F - 1) _ _ 0 _ _ hwF
      obtain ⟨a, b, qa, qb, hQ2F, hQ1F, hu, hqu⟩ :=
        OEvalnQ_pair_inv (fun _ => true) (F - 1) _ _ 0 _ _ hpairF
      have hg2 := OEvalnQ_success_guard (F - 1) (fun _ => true) .left
        (Nat.pair a b) _ _ (by rw [hu] at hleftF; exact hleftF)
      have ha1 : a = 1 := by
        have h1 := (hBcQ (fun _ => true) (F - 1) w qw hwF).1
        simp at h1
        have hleft : OEvalnQ (fun _ => true) (F - 1) .left (Nat.pair a b)
            = some (w, qv) := by
          rw [hu] at hleftF
          rw [hv]
          exact hleftF
        have hleftEq : OEvalnQ (fun _ => true) (F - 1) .left (Nat.pair a b)
            = some (a, 0) := by
          have h := OEvalnQ_left_some (fun _ => true) (F - 1) (by omega)
            (Nat.pair a b) (by omega)
          simpa [Nat.unpair_pair] using h
        obtain ⟨h1w, _⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hleft.symm.trans hleftEq))
        omega
      have hb1 : b = 1 := by
        have h1 := (hBcQ (fun _ => true) (F - 1) w qw hwF).1
        simp at h1
        have hQ1 : OEvalnQ (fun _ => true) (F - 1)
            (.comp .query (constNat 1)) 0 = some (b, qb) := hQ1F
        obtain ⟨u3, v3, qu3, qv3, hconst3F, hquery3F, hv3, hq3⟩ :=
          OEvalnQ_comp_inv (fun _ => true) (F - 1) _ _ 0 _ _ hQ1
        have hconst3 : OEvalnQ (fun _ => true) (max (F - 1) 2) (constNat 1) 0
            = some (1, 0) :=
          constNat_eval_at 1 (max (F - 1) 2) 0 _ (by omega) (by omega) (by omega)
        have hconst3F' := OEvalnQ_mono (F - 1) (max (F - 1) 2) (by omega) _ 0 _
          _ hconst3F
        obtain ⟨hu3v, hqu30⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hconst3F'.symm.trans hconst3))
        have hquery3 : OEvalnQ (fun _ => true) (max (F - 1) 2) .query 1
            = some (1, 1) :=
          OEvalnQ_query_some _ (max (F - 1) 2) (by omega) 1 (by omega)
        have hquery3F' := OEvalnQ_mono (F - 1) (max (F - 1) 2) (by omega)
          .query 1 _ _ (by rw [hu3v] at hquery3F; exact hquery3F)
        obtain ⟨hv3b, _⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hquery3F'.symm.trans hquery3))
        omega
      have hpair3 : Nat.pair a b = 3 := by rw [ha1, hb1]; decide
      omega
    have hBcF : OEvalnQ O' F
        (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1)))) 0
        = some ((if O' 2 then 1 else 0), 2) := hBc O' F (by omega)
    have hBcFm1 : OEvalnQ O' (F - 1)
        (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1)))) 0
        = some ((if O' 2 then 1 else 0), 2) := hBc O' (F - 1) (by omega)
    have hScF : OEvalnQ O' F
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2))))
        (Nat.pair 0 (Nat.pair 0 (if O' 2 then 1 else 0)))
        = some ((if O' 1 then 1 else 0), 2) :=
      hSc O' F _ (by omega) (by
        have hle : Nat.pair 0 (Nat.pair 0 (if O' 2 then 1 else 0)) ≤ 3 :=
          pair_le_three_of_le_one _ _ (by norm_num) (by
            cases h : O' 2 <;> decide)
        omega)
    have hfin := OEvalnQ_prec_one_some O' (F - 2) _ _ 0
      (if O' 2 then 1 else 0) 2 (if O' 2 then 1 else 0) 2
      (if O' 1 then 1 else 0) 2
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (by rw [show F - 2 + 2 = F from by omega]; exact hBcF)
      (OEvalnQ_prec_zero_some O' (F - 2) _ _ 0 _ _
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (by rw [show F - 2 + 1 = F - 1 from by omega]; exact hBcFm1))
      (by rw [show F - 2 + 2 = F from by omega]; exact hScF)
    have hF'eq : F - 2 + 2 = F := by omega
    rw [hF'eq] at hfin
    have hz1 : z = 1 := by
      rw [hz', hzS]
      simp
    have hqi2 : qi = 2 := by
      obtain ⟨w, qw, hwF, _hw, hqw⟩ :=
        OEvalnQ_prec_zero_inv (fun _ => true) (F - 1) _ _ 0 i qi hrecF
      have h1 := (hBcQ (fun _ => true) (F - 1) w qw hwF).2.1
      omega
    have hq6 : q = 6 := by omega
    rw [hz1, hq6]
    rw [show Nat.pair 0 1 = 1 from rfl] at hfin
    simpa [hO'1] using hfin
  · -- inp 0 vanish: base result is Q2 (index 2), agreeing on [2]
    intro O' F z q hag hEv
    obtain ⟨base, qb, hcfF, hzB, hqB⟩ :=
      OEvalnQ_prec_zero_inv (fun _ => true) F _ _ 0 _ _ hEv
    obtain ⟨hz1, hq1, hF3⟩ := hBcQ (fun _ => true) F base qb hcfF
    have hF4 : 4 ≤ F := by
      obtain ⟨u, v, qu, qv, hpairF, hleftF, hv, hq⟩ :=
        OEvalnQ_comp_inv (fun _ => true) F _ _ 0 _ _ hcfF
      obtain ⟨a, b, qa, qb, hQ2F, hQ1F, hu, hqu⟩ :=
        OEvalnQ_pair_inv (fun _ => true) F _ _ 0 _ _ hpairF
      rw [hu] at hleftF
      have hg := OEvalnQ_success_guard F (fun _ => true) .left
        (Nat.pair a b) _ _ hleftF
      have ha1 : a = 1 := by
        have hleft : OEvalnQ (fun _ => true) F .left (Nat.pair a b)
            = some (base, qv) := by
          rw [hv]
          exact hleftF
        have hleftEq : OEvalnQ (fun _ => true) F .left (Nat.pair a b)
            = some (a, 0) := by
          have h := OEvalnQ_left_some (fun _ => true) F (by omega)
            (Nat.pair a b) (by omega)
          simpa [Nat.unpair_pair] using h
        obtain ⟨h1w, _⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hleft.symm.trans hleftEq))
        rw [← h1w]
        simpa using hz1
      have hb1 : b = 1 := by
        have hQ1 : OEvalnQ (fun _ => true) F
            (.comp .query (constNat 1)) 0 = some (b, qb) := hQ1F
        obtain ⟨u3, v3, qu3, qv3, hconst3F, hquery3F, hv3, hq3⟩ :=
          OEvalnQ_comp_inv (fun _ => true) F _ _ 0 _ _ hQ1
        have hconst3 : OEvalnQ (fun _ => true) (max F 2) (constNat 1) 0
            = some (1, 0) :=
          constNat_eval_at 1 (max F 2) 0 _ (by omega) (by omega) (by omega)
        have hconst3F' := OEvalnQ_mono F (max F 2) (by omega) _ 0 _ _ hconst3F
        obtain ⟨hu3v, _⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hconst3F'.symm.trans hconst3))
        have hquery3 : OEvalnQ (fun _ => true) (max F 2) .query 1
            = some (1, 1) :=
          OEvalnQ_query_some _ (max F 2) (by omega) 1 (by omega)
        have hquery3F' := OEvalnQ_mono F (max F 2) (by omega) .query 1 _ _
          (by rw [hu3v] at hquery3F; exact hquery3F)
        obtain ⟨hv3b, _⟩ := Prod.mk.injEq .. |>.mp
          (Option.some.inj (hquery3F'.symm.trans hquery3))
        omega
      have hpair3 : Nat.pair a b = 3 := by rw [ha1, hb1]; decide
      omega
    have hO'2 : O' 2 = true := by
      have h := hag 2 (by simp [traceC, evalC])
      simpa using h
    have hfin : OEvalnQ O' F
        (.prec (.comp .left (.pair (.comp .query (constNat 2))
            (.comp .query (constNat 1))))
          (.comp .left (.pair (.comp .query (constNat 1))
            (.comp .query (constNat 2))))) (Nat.pair 0 0)
        = some ((if O' 2 then 1 else 0), 2) :=
      (by
        have h := OEvalnQ_prec_zero_some O' (F - 1)
          (.comp .left (.pair (.comp .query (constNat 2))
            (.comp .query (constNat 1))))
          (.comp .left (.pair (.comp .query (constNat 1))
            (.comp .query (constNat 2)))) 0 (if O' 2 then 1 else 0) 2
          (by have e : Nat.pair 0 0 = 0 := rfl; omega)
          (by rw [show F - 1 + 1 = F from by omega]; exact hBc O' F (by omega))
        rwa [show F - 1 + 1 = F from by omega] at h)
    have hzq : ((if O' 2 then 1 else 0), 2) = (z, q) := by
      have e1 : (if O' 2 then 1 else 0) = 1 := by simp [hO'2]
      have e2 : z = 1 := by rw [hzB, hz1]; decide
      have e3 : q = 2 := by omega
      rw [e1, e2, e3]
    rw [hzq] at hfin
    exact hfin
  · -- not trace-subset: trace at 1 contains 2
    intro hsub
    have hBcT : ∀ (F : Nat) (O : Nat → Bool), 4 ≤ F →
        evalT O F (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1)))) 0
          = some ((if O 2 then 1 else 0), 2, [2, 1]) := by
      intro F O hF
      have hq2 : evalT O F (.comp .query (constNat 2)) 0
          = some ((if O 2 then 1 else 0), 1, [2]) := by
        have h := evalT_query_const_at O F 2 0 (by omega) (by omega)
        simpa using h
      have hq1 : evalT O F (.comp .query (constNat 1)) 0
          = some ((if O 1 then 1 else 0), 1, [1]) := by
        have h := evalT_query_const_at O F 1 0 (by omega) (by omega)
        simpa using h
      have hpair := evalT_pair_of O F _ _ 0 _ _ 1 1 [2] [1] hq2 hq1
      have hleft : evalT O F .left
          (Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0))
          = some ((if O 2 then 1 else 0), 0, []) := by
        cases F with
        | zero => omega
        | succ F' => simp [evalT, Nat.unpair_pair, show
            Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0) ≤ F' by
            have hle : Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0)
                ≤ 3 :=
              pair_le_three_of_le_one _ _ (by cases O 2 <;> simp) (by
                cases O 1 <;> simp)
            omega]
      have h := evalT_comp_of O F .left _ 0 _ _ 2 0 [2, 1] [] hpair hleft
      simpa using h
    have hScT : ∀ (F : Nat) (O : Nat → Bool), 4 ≤ F →
        evalT O F (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))) (Nat.pair 0 (Nat.pair 0 1))
          = some ((if O 1 then 1 else 0), 2, [1, 2]) := by
      intro F O hF
      have hq1 : evalT O F (.comp .query (constNat 1)) (Nat.pair 0 (Nat.pair 0 1))
          = some ((if O 1 then 1 else 0), 1, [1]) := by
        have h := evalT_query_const_at O F 1 (Nat.pair 0 (Nat.pair 0 1))
          (by omega) (by
            have e : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
            omega)
        simpa using h
      have hq2 : evalT O F (.comp .query (constNat 2)) (Nat.pair 0 (Nat.pair 0 1))
          = some ((if O 2 then 1 else 0), 1, [2]) := by
        have h := evalT_query_const_at O F 2 (Nat.pair 0 (Nat.pair 0 1))
          (by omega) (by
            have e : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
            omega)
        simpa using h
      have hpair := evalT_pair_of O F _ _ _ _ _ 1 1 [1] [2] hq1 hq2
      have hleft : evalT O F .left
          (Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0))
          = some ((if O 1 then 1 else 0), 0, []) := by
        cases F with
        | zero => omega
        | succ F' => simp [evalT, Nat.unpair_pair, show
            Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0) ≤ F' by
            have hle : Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0)
                ≤ 3 :=
              pair_le_three_of_le_one _ _ (by cases O 1 <;> simp) (by
                cases O 2 <;> simp)
            omega]
      have h := evalT_comp_of O F .left _ _ _ _ 2 0 [1, 2] [] hpair hleft
      simpa using h
    have hT : evalT (fun _ => true) 12
        (.prec (.comp .left (.pair (.comp .query (constNat 2))
            (.comp .query (constNat 1))))
          (.comp .left (.pair (.comp .query (constNat 1))
            (.comp .query (constNat 2))))) 1
        = some (1, 6, [2, 1, 2, 1, 1, 2]) := by
      have hrec : evalT (fun _ => true) 11
          (.prec (.comp .left (.pair (.comp .query (constNat 2))
              (.comp .query (constNat 1))))
            (.comp .left (.pair (.comp .query (constNat 1))
              (.comp .query (constNat 2))))) (Nat.pair 0 0)
          = some (1, 2, [2, 1]) :=
        evalT_prec_zero_of _ 11 _ _ 0 _ _ _
          (by simpa using hBcT 11 (fun _ => true) (by norm_num))
          (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      have h := evalT_prec_one_of (fun _ => true) 12
        (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))) 0 1 2 1 2 1 2
        [2, 1] [2, 1] [1, 2]
        (by simpa using hBcT 12 (fun _ => true) (by norm_num)) hrec
        (by simpa using hScT 12 (fun _ => true) (by norm_num))
        (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      rw [show Nat.pair 0 1 = 1 from rfl] at h
      simpa using h
    have hmem := hsub.1 12 1 6 _ hT 2 (by simp)
    simp [traceC, evalC] at hmem


/-! ## 37. (loop_bridgecoding_15, Task 1) Stage2Vanish general
characterization: the naive unions fail, joint redundancy is
the exact traced form

- `CircuitRedundantIdx`: index whose flip leaves `evalC` of the
  whole `iteC` unchanged.
- `TraceIdxFlipInvariant`: per-index flip invariance at a stop
  (single flips preserve the result pair).
- `ListJointRedundant` / `TraceUnionJointVanish`: every traced
  list at a stop is either inside the chosen trace or jointly
  redundant (all chosen-agreeing oracle changes preserve the
  triple's result at the same fuel).
- `stage2Vanish_iff_traceUnionJoint`: vanish iff the traced
  list-joint form (no sensitivity hypothesis).
- `orStage2_naiveUnion_not_vanish` (COUNTEREXAMPLE): the OR of
  queries 0,1 satisfies both naive unions (per-index flip form
  and circuit-redundant form) at stop 1 with chosen trace `[]`,
  yet vanish fails (flip both indices at once). Per-index and
  circuit redundancy are therefore not sufficient.
- `redundantStage2_not_circuitUnion` (COUNTEREXAMPLE): the
  loop_14 redundant stage-2 code vanishes, but its stop-1 trace
  contains index 2, outside the chosen trace and not
  circuit-redundant (flip 2 changes the whole circuit when
  cond is leaf 2). Circuit redundancy is therefore not
  necessary either.
- `traceSub_of_traceUnionJoint_sensitive`: under
  flip-sensitivity at both stops the joint form collapses to
  `TraceSubChosen` (loop_14); joint redundancy is the minimal
  extra notion, sensitivity a sufficient way to kill it. -/

/-- Circuit redundancy: flipping `j` alone leaves the lazy
evaluation of the whole `iteC` unchanged. -/
def CircuitRedundantIdx (O : Nat → Bool) (acode : Nat) (cond x y : Circ)
    (j : Nat) : Prop :=
  evalC (flipAt O j) (assign acode) (.iteC cond x y)
    = evalC O (assign acode) (.iteC cond x y)

/-- Per-index flip invariance: flipping `j` alone preserves the
result pair of every traced evaluation containing `j`. -/
def TraceIdxFlipInvariant (S : OCode) (O : Nat → Bool) (inp j : Nat) :
    Prop :=
  ∀ (F z q : Nat) (l : List Nat),
    evalT O F S inp = some (z, q, l) → j ∈ l →
    ∀ z' q', OEvalnQ (flipAt O j) F S inp = some (z', q') →
    (z, q) = (z', q')

/-- Joint redundancy of a traced list beyond the chosen trace:
every oracle agreeing on the chosen trace preserves the result
pair at the same fuel. -/
def ListJointRedundant (S : OCode) (O : Nat → Bool) (inp : Nat)
    (chosen l : List Nat) : Prop :=
  ∀ (O' : Nat → Bool) (F z q : Nat),
    evalT O F S inp = some (z, q, l) →
    (∀ k ∈ chosen, O' k = O k) → OEvalnQ O' F S inp = some (z, q)

/-- Traced list form of vanish: at each stop, every traced list
lies in the chosen trace or is jointly redundant beyond it. -/
def TraceUnionJointVanish (S : OCode) (O : Nat → Bool) (acode : Nat)
    (x y : Circ) : Prop :=
  (∀ (F z q : Nat) (l : List Nat),
    evalT O F S 1 = some (z, q, l) →
    (∀ k ∈ l, k ∈ traceC O (assign acode) x)
      ∨ ListJointRedundant S O 1 (traceC O (assign acode) x) l)
  ∧ (∀ (F z q : Nat) (l : List Nat),
    evalT O F S 0 = some (z, q, l) →
    (∀ k ∈ l, k ∈ traceC O (assign acode) y)
      ∨ ListJointRedundant S O 0 (traceC O (assign acode) y) l)

/-- Vanish iff the traced joint form (general, no sensitivity). -/
theorem stage2Vanish_iff_traceUnionJoint {S : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ} :
    Stage2Vanish S O acode x y ↔ TraceUnionJointVanish S O acode x y := by
  constructor
  · intro hv
    constructor
    · intro F z q l hl
      right
      intro O' F' z' q' hl' hag
      have hmax1 := evalT_mono_ge F' O S 1 z' q' l hl' (max F' F)
        (Nat.le_max_left _ _)
      have hmax2 := evalT_mono_ge F O S 1 z q l hl (max F' F)
        (Nat.le_max_right _ _)
      have heq := Option.some.inj (hmax2.symm.trans hmax1)
      obtain ⟨hz, hrest⟩ := Prod.mk.injEq .. |>.mp heq
      obtain ⟨hq, _⟩ := Prod.mk.injEq .. |>.mp hrest
      subst hz; subst hq
      exact hv.1 O' F' z q hag (evalT_spec F' O S 1 z q l hl').1
    · intro F z q l hl
      right
      intro O' F' z' q' hl' hag
      have hmax1 := evalT_mono_ge F' O S 0 z' q' l hl' (max F' F)
        (Nat.le_max_left _ _)
      have hmax2 := evalT_mono_ge F O S 0 z q l hl (max F' F)
        (Nat.le_max_right _ _)
      have heq := Option.some.inj (hmax2.symm.trans hmax1)
      obtain ⟨hz, hrest⟩ := Prod.mk.injEq .. |>.mp heq
      obtain ⟨hq, _⟩ := Prod.mk.injEq .. |>.mp hrest
      subst hz; subst hq
      exact hv.2 O' F' z q hag (evalT_spec F' O S 0 z q l hl').1
  · intro h
    constructor
    · intro O' F z q hagree heval
      obtain ⟨l, hl⟩ := evalT_of_some F O S 1 z q heval
      rcases h.1 F z q l hl with hsub | hjoint
      · have hT' := evalT_agree F O O' S 1 z q l hl
          (fun k hk => hagree k (hsub k hk))
        exact (evalT_spec F O' S 1 z q l hT').1
      · exact hjoint O' F z q hl hagree
    · intro O' F z q hagree heval
      obtain ⟨l, hl⟩ := evalT_of_some F O S 0 z q heval
      rcases h.2 F z q l hl with hsub | hjoint
      · have hT' := evalT_agree F O O' S 0 z q l hl
          (fun k hk => hagree k (hsub k hk))
        exact (evalT_spec F O' S 0 z q l hT').1
      · exact hjoint O' F z q hl hagree

/-- Under flip-sensitivity, the joint form collapses to the
traced-subset form (sensitivity kills joint redundancy). -/
theorem traceSub_of_traceUnionJoint_sensitive {S : OCode} {O : Nat → Bool}
    {acode : Nat} {x y : Circ}
    (h1 : TraceFlipSensitive S O 1) (h0 : TraceFlipSensitive S O 0)
    (h : TraceUnionJointVanish S O acode x y) :
    TraceSubChosen S O acode x y := by
  constructor
  · intro F z q l hl j hj
    by_contra hjx
    rcases h.1 F z q l hl with hsub | hjoint
    · exact hjx (hsub j hj)
    · have hagree : ∀ k ∈ traceC O (assign acode) x, flipAt O j k = O k :=
        fun k hk => flipAt_agree_of_ne (fun hkj => hjx (hkj ▸ hk))
      have hev := hjoint (flipAt O j) F z q hl hagree
      exact h1 F z q l hl j hj z q hev rfl
  · intro F z q l hl j hj
    by_contra hjy
    rcases h.2 F z q l hl with hsub | hjoint
    · exact hjy (hsub j hj)
    · have hagree : ∀ k ∈ traceC O (assign acode) y, flipAt O j k = O k :=
        fun k hk => flipAt_agree_of_ne (fun hkj => hjy (hkj ▸ hk))
      have hev := hjoint (flipAt O j) F z q hl hagree
      exact h0 F z q l hl j hj z q hev rfl

/-- COUNTEREXAMPLE: naive per-index-flip and circuit-redundant
unions hold for the OR stage-2 code at stop 1, yet vanish fails
(the two indices flipped simultaneously change the result). -/
theorem orStage2_naiveUnion_not_vanish :
    (∀ (F z q : Nat) (l : List Nat),
      evalT (fun _ => true) F
          (.comp orProg (.pair (.comp .query (constNat 0))
            (.comp .query (constNat 1)))) 1 = some (z, q, l) →
      ∀ k ∈ l, k ∈ traceC (fun _ => true) (assign 0) .constT
        ∨ TraceIdxFlipInvariant
            (.comp orProg (.pair (.comp .query (constNat 0))
              (.comp .query (constNat 1)))) (fun _ => true) 1 k)
    ∧ (∀ (F z q : Nat) (l : List Nat),
      evalT (fun _ => true) F
          (.comp orProg (.pair (.comp .query (constNat 0))
            (.comp .query (constNat 1)))) 1 = some (z, q, l) →
      ∀ k ∈ l, k ∈ traceC (fun _ => true) (assign 0) .constT
        ∨ CircuitRedundantIdx (fun _ => true) 0 (.oracleLeaf 2)
            .constT .constF k)
    ∧ ¬ Stage2Vanish
        (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) (fun _ => true) 0 .constT .constF := by
  have hOrT : ∀ (O : Nat → Bool),
      evalT O 30 (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) 1
        = some ((if O 0 then 1 else 0) + (if O 1 then 1 else 0)
            - (if O 0 then 1 else 0) * (if O 1 then 1 else 0), 2, [0, 1]) := by
    intro O
    have hpair := evalT_pair_of O 30 _ _ 1 _ _ 1 1 [0] [1]
      (evalT_query_const_at O 30 0 1 (by norm_num) (by norm_num))
      (evalT_query_const_at O 30 1 1 (by norm_num) (by norm_num))
    obtain ⟨lv, hlv⟩ := evalT_of_some 30 O orProg
      (Nat.pair (if O 0 then 1 else 0) (if O 1 then 1 else 0))
      ((if O 0 then 1 else 0) + (if O 1 then 1 else 0)
        - (if O 0 then 1 else 0) * (if O 1 then 1 else 0)) 0
      (orProg_eval O 30 _ _ (by cases O 0 <;> simp) (by cases O 1 <;> simp)
        (by norm_num))
    obtain ⟨_, hlen⟩ := evalT_spec 30 O orProg _ _ 0 lv hlv
    have hlv0 : lv = [] := List.length_eq_zero_iff.mp hlen
    rw [hlv0] at hlv
    have h := evalT_comp_of O 30 orProg _ 1 _ _ 2 0 [0, 1] [] hpair hlv
    simpa using h
  have hOrTrace : ∀ (F z q : Nat) (l : List Nat),
      evalT (fun _ => true) F
          (.comp orProg (.pair (.comp .query (constNat 0))
            (.comp .query (constNat 1)))) 1 = some (z, q, l) →
      z = 1 ∧ q = 2 ∧ l = [0, 1] := by
    intro F z q l hl
    have h1 := evalT_mono_ge F (fun _ => true) _ 1 z q l hl (max F 30)
      (Nat.le_max_left _ _)
    have h2 := evalT_mono_ge 30 (fun _ => true) _ 1 _ _ _
      (hOrT (fun _ => true)) (max F 30) (Nat.le_max_right _ _)
    have h2' : evalT (fun _ => true) (max F 30)
        (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) 1 = some (1, 2, [0, 1]) := by
      simpa using h2
    have heq := Option.some.inj (h1.symm.trans h2')
    obtain ⟨hz1, hrest⟩ := Prod.mk.injEq .. |>.mp heq
    obtain ⟨hq2, hl01⟩ := Prod.mk.injEq .. |>.mp hrest
    exact ⟨hz1, hq2, hl01⟩
  have hOrFlip : ∀ j ∈ ([0, 1] : List Nat),
      TraceIdxFlipInvariant
        (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) (fun _ => true) 1 j := by
    intro j hj
    intro F z q l hl _hk z' q' hev
    obtain ⟨hz1, hq2, _⟩ := hOrTrace F z q l hl
    obtain ⟨l', hl'⟩ := evalT_of_some F (flipAt (fun _ => true) j) _ 1 z' q' hev
    have h1 := evalT_mono_ge F (flipAt (fun _ => true) j) _ 1 z' q' l' hl'
      (max F 30) (Nat.le_max_left _ _)
    have h2 := evalT_mono_ge 30 (flipAt (fun _ => true) j) _ 1 _ _ _
      (hOrT (flipAt (fun _ => true) j)) (max F 30) (Nat.le_max_right _ _)
    have h2' : evalT (flipAt (fun _ => true) j) (max F 30)
        (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) 1
        = some (1, 2, [0, 1]) := by
      rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl
      · simpa [flipAt] using h2
      · simpa [flipAt] using h2
    have heq := Option.some.inj (h1.symm.trans h2')
    obtain ⟨hz'1, hrest⟩ := Prod.mk.injEq .. |>.mp heq
    obtain ⟨hq'2, _⟩ := Prod.mk.injEq .. |>.mp hrest
    rw [hz1, hq2, hz'1, hq'2]
  have hOrCirc : ∀ k ∈ ([0, 1] : List Nat),
      CircuitRedundantIdx (fun _ => true) 0 (.oracleLeaf 2) .constT .constF k := by
    intro k hk
    rcases (by simpa using hk : k = 0 ∨ k = 1) with rfl | rfl
    · simp [CircuitRedundantIdx, evalC, flipAt]
    · simp [CircuitRedundantIdx, evalC, flipAt]
  have hOrNotVanish : ¬ Stage2Vanish
      (.comp orProg (.pair (.comp .query (constNat 0))
        (.comp .query (constNat 1)))) (fun _ => true) 0 .constT .constF := by
    intro hv
    have ht1 : evalT (fun _ => true) 30
        (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) 1 = some (1, 2, [0, 1]) := by
      simpa using hOrT (fun _ => true)
    have ht0 : evalT (fun _ => false) 30
        (.comp orProg (.pair (.comp .query (constNat 0))
          (.comp .query (constNat 1)))) 1 = some (0, 2, [0, 1]) := by
      simpa using hOrT (fun _ => false)
    have hev := hv.1 (fun _ => false) 30 1 2 (by simp [traceC])
      (evalT_spec 30 _ _ 1 1 2 [0, 1] ht1).1
    have hev2 := (evalT_spec 30 (fun _ => false) _ 1 0 2 [0, 1] ht0).1
    rw [hev2] at hev
    have hcontra := Option.some.inj hev
    simp at hcontra
  refine ⟨?_, ?_, hOrNotVanish⟩
  · intro F z q l hl k hk
    obtain ⟨_, _, hl01⟩ := hOrTrace F z q l hl
    rw [hl01] at hk
    exact Or.inr (hOrFlip k hk)
  · intro F z q l hl k hk
    obtain ⟨_, _, hl01⟩ := hOrTrace F z q l hl
    rw [hl01] at hk
    exact Or.inr (hOrCirc k hk)

/-- COUNTEREXAMPLE (circuit redundancy not necessary): the
loop_14 redundant stage-2 code vanishes, yet at stop 1 its
trace contains index 2, which is outside the chosen trace
`[1]` and not circuit-redundant for cond `leaf 2` (flipping 2
changes the whole circuit evaluation). -/
theorem redundantStage2_not_circuitUnion :
    Stage2Vanish
      (.prec (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))))
      (fun _ => true) 0 (.oracleLeaf 1) (.oracleLeaf 2)
    ∧ ∃ (F z q : Nat) (l : List Nat),
      evalT (fun _ => true) F
          (.prec (.comp .left (.pair (.comp .query (constNat 2))
              (.comp .query (constNat 1))))
            (.comp .left (.pair (.comp .query (constNat 1))
              (.comp .query (constNat 2))))) 1 = some (z, q, l)
      ∧ 2 ∈ l
      ∧ 2 ∉ traceC (fun _ => true) (assign 0) (.oracleLeaf 1)
      ∧ ¬ CircuitRedundantIdx (fun _ => true) 0 (.oracleLeaf 2)
          (.oracleLeaf 1) (.oracleLeaf 2) 2 := by
  have hBcT : ∀ (O : Nat → Bool) (F : Nat), 4 ≤ F →
      evalT O F (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1)))) 0
        = some ((if O 2 then 1 else 0), 2, [2, 1]) := by
    intro O F hF
    have hpair := evalT_pair_of O F _ _ 0 _ _ 1 1 [2] [1]
      (evalT_query_const_at O F 2 0 (by omega) (by omega))
      (evalT_query_const_at O F 1 0 (by omega) (by omega))
    have hple : Nat.pair (if O 2 then 1 else 0) (if O 1 then 1 else 0)
        ≤ F - 1 := by
      have h3 := pair_le_three_of_le_one (if O 2 then 1 else 0)
        (if O 1 then 1 else 0) (by cases O 2 <;> simp)
        (by cases O 1 <;> simp)
      omega
    obtain ⟨ll, hll⟩ := evalT_of_some F O .left _ _ 0
      (by simpa [Nat.unpair_pair] using
        OEvalnQ_left_some O F (by omega) _ hple)
    obtain ⟨_, hlen⟩ := evalT_spec F O .left _ _ 0 ll hll
    have hll0 : ll = [] := List.length_eq_zero_iff.mp hlen
    rw [hll0] at hll
    have h := evalT_comp_of O F .left _ 0 _ _ 2 0 [2, 1] [] hpair hll
    simpa using h
  have hScT : ∀ (O : Nat → Bool) (F : Nat), 4 ≤ F →
      evalT O F (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))) 1
        = some ((if O 1 then 1 else 0), 2, [1, 2]) := by
    intro O F hF
    have hpair := evalT_pair_of O F _ _ 1 _ _ 1 1 [1] [2]
      (evalT_query_const_at O F 1 1 (by omega) (by omega))
      (evalT_query_const_at O F 2 1 (by omega) (by omega))
    have hple : Nat.pair (if O 1 then 1 else 0) (if O 2 then 1 else 0)
        ≤ F - 1 := by
      have h3 := pair_le_three_of_le_one (if O 1 then 1 else 0)
        (if O 2 then 1 else 0) (by cases O 1 <;> simp)
        (by cases O 2 <;> simp)
      omega
    obtain ⟨ll, hll⟩ := evalT_of_some F O .left _ _ 0
      (by simpa [Nat.unpair_pair] using
        OEvalnQ_left_some O F (by omega) _ hple)
    obtain ⟨_, hlen⟩ := evalT_spec F O .left _ _ 0 ll hll
    have hll0 : ll = [] := List.length_eq_zero_iff.mp hlen
    rw [hll0] at hll
    have h := evalT_comp_of O F .left _ 1 _ _ 2 0 [1, 2] [] hpair hll
    simpa using h
  have hrec : evalT (fun _ => true) 11
      (.prec (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2))))) (Nat.pair 0 0)
      = some (1, 2, [2, 1]) := by
    have h := evalT_prec_zero_of (fun _ => true) 11
      (.comp .left (.pair (.comp .query (constNat 2)) (.comp .query (constNat 1)))) (.comp .left (.pair (.comp .query (constNat 1)) (.comp .query (constNat 2)))) 0 _ _ _
      (by simpa using hBcT (fun _ => true) 11 (by norm_num))
      (by have e : Nat.pair 0 0 = 0 := rfl; omega)
    simpa using h
  have hwhole : evalT (fun _ => true) 12
      (.prec (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2))))) 1
      = some (1, 6, [2, 1, 2, 1, 1, 2]) := by
    have h := evalT_prec_one_of (fun _ => true) 12 _ _ 0 1 2 1 2 1 2
      [2, 1] [2, 1] [1, 2]
      (by simpa using hBcT (fun _ => true) 12 (by norm_num))
      (by simpa using hrec)
      (by rw [show Nat.pair 0 (Nat.pair 0 1) = 1 from rfl]
          simpa using hScT (fun _ => true) 12 (by norm_num))
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
    simpa [show Nat.pair 0 1 = 1 from rfl] using h
  have hnc : ¬ CircuitRedundantIdx (fun _ => true) 0 (.oracleLeaf 2)
      (.oracleLeaf 1) (.oracleLeaf 2) 2 := by
    intro h
    simp [CircuitRedundantIdx, evalC, flipAt] at h
  exact ⟨traceSub_not_imp_from_stage2Vanish.1, 12, 1, 6, [2, 1, 2, 1, 1, 2],
    hwhole, by simp, by simp [traceC, evalC], hnc⟩

/-- The loop_14 redundant-trace code satisfies the joint form
(via the general iff and its loop_14 vanish proof). -/
theorem redundantStage2_traceUnionJoint :
    TraceUnionJointVanish
      (.prec (.comp .left (.pair (.comp .query (constNat 2))
          (.comp .query (constNat 1))))
        (.comp .left (.pair (.comp .query (constNat 1))
          (.comp .query (constNat 2)))))
      (fun _ => true) 0 (.oracleLeaf 1) (.oracleLeaf 2) :=
  stage2Vanish_iff_traceUnionJoint.mp traceSub_not_imp_from_stage2Vanish.1


/-! ## 38. (loop_bridgecoding_15, Task 2) List-exactness
classification completion

- `ListExactInput`: list-level exactness of a code at a stop
  input (the stage-2 analogue of `ListExactAt` at input 0).
- `twoStageRfSel_listExactAt_iff`: for the concrete rfCode
  stage, list-exactness of the whole two-stage selector iff
  the cond code is list-faithful at 0 and stage 2 is
  list-exact at the stop input for the chosen branch
  (forward by §33 append factorization + count/length
  splitting; backward by §33 assembly at a common fuel).
- `listExact_classification`: the per-class table as one
  conjunction of corollaries citing the banked theorems
  (lazySelCode loop_14; choiceCode loop_14 trace lists;
  rfindSelLeaf loop_14; precSelCode loop_14 iff;
  eagerSelCode necessary conditions via loop_13 list⇒count
  and loop_05 eagerSel obstruction; routedGen2 count iff
  loop_10 plus the loop_14 concrete list counterexample;
  indexSelCode loop_14 iff; twoStageRfSel the iff above).
  Rows without a banked list theorem are stated as the
  proved necessary conditions only; no sufficiency is
  claimed for eagerSelCode. -/

/-- List-level exactness at a stop input. -/
def ListExactInput (P : OCode) (O : Nat → Bool) (acode inp : Nat)
    (c : Circ) : Prop :=
  ∃ (F z q : Nat) (l : List Nat),
    evalT O F P inp = some (z, q, l)
    ∧ z = (if (evalC O (assign acode) c).1 then 1 else 0)
    ∧ q = (evalC O (assign acode) c).2.1
    ∧ l = traceC O (assign acode) c

/-- List-exactness of the two-stage rfCode selector iff cond
list-faithfulness and stage-2 list-exactness at the stop. -/
theorem twoStageRfSel_listExactAt_iff {cc S : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) :
    ListExactAt (twoStageRfSel cc rfCode S) O acode (.iteC cond x y)
      ↔ TraceListEqAt cc 0 O acode cond
        ∧ ListExactInput S O acode
            (if (evalC O (assign acode) cond).1 then 1 else 0)
            (if (evalC O (assign acode) cond).1 then x else y) := by
  have htrace : traceC O (assign acode) (.iteC cond x y)
      = traceC O (assign acode) cond
        ++ traceC O (assign acode)
            (if (evalC O (assign acode) cond).1 then x else y) := by
    by_cases hb : (evalC O (assign acode) cond).1 = true <;>
      simp [traceC, evalC, hb]
  have hbitcnt : (evalC O (assign acode) (.iteC cond x y)).1
        = (evalC O (assign acode)
            (if (evalC O (assign acode) cond).1 then x else y)).1
      ∧ (evalC O (assign acode) (.iteC cond x y)).2.1
        = (evalC O (assign acode) cond).2.1
          + (evalC O (assign acode)
              (if (evalC O (assign acode) cond).1 then x else y)).2.1 := by
    by_cases hb : (evalC O (assign acode) cond).1 = true <;>
      simp [evalC, hb]
  constructor
  · intro hlist
    obtain ⟨F, z, q, hT, hz, hq⟩ := hlist
    have hT' : evalT O F
        (.comp S (.comp (.rfind' rfCode)
          (.pair (.comp (.pair .left .right) cc) .zero))) 0
        = some (z, q, traceC O (assign acode) (.iteC cond x y)) := hT
    obtain ⟨uS, qS, lS, vS, qvS, lvS, hInner, hS, hvSeq, hqWhole, hlWhole⟩ :=
      evalT_comp_append O F S _ 0 z q _ hT'
    obtain ⟨uP, qP, lP, vR, qR, lR, hPack, hR, hvR, hqInner, hlInner⟩ :=
      evalT_comp_append O F (.rfind' rfCode) _ 0 uS qS lS hInner
    obtain ⟨u1, u2, qu1, qu2, lu1, lu2, hsub, hzero, hpackval, hqP, hlP⟩ :=
      evalT_pair_append O F _ _ 0 uP qP lP hPack
    obtain ⟨ucc, qcc, lcc, vid, qvid, lvid, hccF, hidF, hvid, hqu1, hlu1⟩ :=
      evalT_comp_append O F (.pair .left .right) cc 0 u1 qu1 lu1 hsub
    -- cond code values by ExactAt uniqueness at a common fuel
    obtain ⟨Fc, hcF0⟩ := hc
    have hccSpec := (evalT_spec F O cc 0 ucc qcc lcc hccF).1
    have hccMax1 := OEvalnQ_mono F (max F Fc) (Nat.le_max_left _ _) cc 0 O _
      hccSpec
    have hccMax2 := OEvalnQ_mono Fc (max F Fc) (Nat.le_max_right _ _) cc 0 O _
      hcF0
    have hccEq := Option.some.inj (hccMax1.symm.trans hccMax2)
    obtain ⟨hucc, hqcc⟩ := Prod.mk.injEq .. |>.mp hccEq
    have hccLen : lcc.length = qcc :=
      (evalT_spec F O cc 0 ucc qcc lcc hccF).2
    have hbit1 : ucc ≤ 1 := by
      rw [hucc]; cases (evalC O (assign acode) cond).1 <;> simp
    -- identity half: trace [], count 0, value ucc
    have hidMax := evalT_mono_ge F O (.pair .left .right) ucc vid qvid lvid
      hidF (max F 1) (Nat.le_max_left _ _)
    have hidAt : evalT O (max F 1) (.pair .left .right) ucc
        = some (ucc, 0, []) :=
      evalT_id_at O (max F 1) ucc (by omega) (by
        have hg := evalT_success_guard F O (.pair .left .right) ucc vid qvid
          lvid hidF
        have hle := Nat.left_le_pair ucc ucc
        omega)
    have hidEq := Option.some.inj (hidMax.symm.trans hidAt)
    obtain ⟨hvidEq, hrestId⟩ := Prod.mk.injEq .. |>.mp hidEq
    obtain ⟨hqvid0, hlvid0⟩ := Prod.mk.injEq .. |>.mp hrestId
    -- zero half: trace [], count 0, value 0
    have hzMax := evalT_mono_ge F O .zero 0 u2 qu2 lu2 hzero (max F 1)
      (Nat.le_max_left _ _)
    have hzAt : evalT O (max F 1) .zero 0 = some (0, 0, []) :=
      evalT_zero_at O (max F 1) 0 (by omega)
    have hzEq := Option.some.inj (hzMax.symm.trans hzAt)
    obtain ⟨hu2Eq, hrestZ⟩ := Prod.mk.injEq .. |>.mp hzEq
    obtain ⟨hqu20, hlu20⟩ := Prod.mk.injEq .. |>.mp hrestZ
    -- rfind half: trace [], count 0, value ucc
    have hpackEq : uP = Nat.pair ucc 0 := by
      rw [hpackval, hvid, hvidEq, hu2Eq]
    obtain ⟨lR5, hlR5⟩ := evalT_of_some (max F 5) O (.rfind' rfCode)
      (Nat.pair ucc 0) ucc 0
      (rfind_rfCode_eval O (max F 5) (by omega) ucc hbit1)
    obtain ⟨_, hlenR5⟩ := evalT_spec (max F 5) O (.rfind' rfCode)
      (Nat.pair ucc 0) ucc 0 lR5 hlR5
    have hlR50 : lR5 = [] := List.length_eq_zero_iff.mp hlenR5
    rw [hlR50] at hlR5
    have hRmax := evalT_mono_ge F O (.rfind' rfCode) uP vR qR lR hR
      (max F 5) (Nat.le_max_left _ _)
    rw [hpackEq] at hRmax
    have hREq := Option.some.inj (hRmax.symm.trans hlR5)
    obtain ⟨hvREq, hrestR⟩ := Prod.mk.injEq .. |>.mp hREq
    obtain ⟨hqR0, hlR0⟩ := Prod.mk.injEq .. |>.mp hrestR
    -- list splitting by lengths
    have hEq : traceC O (assign acode) cond
          ++ traceC O (assign acode)
              (if (evalC O (assign acode) cond).1 then x else y)
        = lcc ++ lvS := by
      have h1 := hlWhole
      rw [htrace, hlInner, hlP, hlu1, hlR0, hlvid0, hlu20] at h1
      simpa using h1
    have hlenEq : lcc.length
        = (traceC O (assign acode) cond).length := by
      rw [hccLen, hqcc, traceC_length]
    have key : ∀ (a b c d : List Nat), a ++ b = c ++ d →
        a.length = c.length → a = c ∧ b = d := by
      intro a
      induction a with
      | nil =>
        intro b c d h hlen
        have hc0 : c = [] := List.length_eq_zero_iff.mp hlen.symm
        subst hc0
        exact ⟨rfl, by simpa using h⟩
      | cons a as ih =>
        intro b c d h hlen
        cases c with
        | nil => simp at hlen
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨hab, hrest⟩ := ih b cs d h.2 (by simpa using hlen)
          exact ⟨by rw [h.1, hab], hrest⟩
    obtain ⟨hccList', hSList'⟩ := key _ _ _ _ hEq hlenEq.symm
    have hccList : lcc = traceC O (assign acode) cond := hccList'.symm
    have hSList : lvS = traceC O (assign acode)
        (if (evalC O (assign acode) cond).1 then x else y) := hSList'.symm
    constructor
    · intro G z' q' l' hl'
      have h1 := evalT_mono_ge G O cc 0 z' q' l' hl' (max G F)
        (Nat.le_max_left _ _)
      have h2 := evalT_mono_ge F O cc 0 ucc qcc lcc hccF (max G F)
        (Nat.le_max_right _ _)
      have heq := Option.some.inj (h1.symm.trans h2)
      obtain ⟨_, hrest⟩ := Prod.mk.injEq .. |>.mp heq
      obtain ⟨_, hl'eq⟩ := Prod.mk.injEq .. |>.mp hrest
      rw [hl'eq, hccList]
    · have huS : uS = (if (evalC O (assign acode) cond).1 then 1 else 0) := by
        rw [hvR, hvREq, hucc]
      rw [huS] at hS
      refine ⟨F, vS, qvS, lvS, hS, ?_, ?_, hSList⟩
      · rw [← hvSeq, hz, hbitcnt.1]
      · have hqAll : q = (evalC O (assign acode) cond).2.1
            + (evalC O (assign acode)
                (if (evalC O (assign acode) cond).1 then x else y)).2.1 := by
          rw [hq, hbitcnt.2]
        omega
  · rintro ⟨hccT, hS⟩
    obtain ⟨Fc, hcF0⟩ := hc
    obtain ⟨Fs, zs, qs, ls, hsF, hzs, hqs, hls⟩ := hS
    set Fbig := max (max Fc Fs) 5 + 10 with hFdef
    have hFbig5 : 5 ≤ Fbig := by omega
    have hbit1 : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) cond).1 <;> simp
    have hcc3 : evalT O Fbig cc 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1,
            traceC O (assign acode) cond) :=
      evalT_triple_of_exact hcF0 (by omega) hccT
    have hid3 : evalT O Fbig (.pair .left .right)
          (if (evalC O (assign acode) cond).1 then 1 else 0)
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0), 0, []) :=
      evalT_id_at O Fbig _ (by omega) (by omega)
    have hIdCc : evalT O Fbig (.comp (.pair .left .right) cc) 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1,
            traceC O (assign acode) cond) := by
      have h := evalT_comp_of O Fbig (.pair .left .right) cc 0 _ _ _ 0
        (traceC O (assign acode) cond) [] hcc3 hid3
      simpa using h
    have hz3 : evalT O Fbig .zero 0 = some (0, 0, []) :=
      evalT_zero_at O Fbig 0 (by omega)
    have hPack3 : evalT O Fbig
          (.pair (.comp (.pair .left .right) cc) .zero) 0
        = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0,
            (evalC O (assign acode) cond).2.1,
            traceC O (assign acode) cond) := by
      have h := evalT_pair_of O Fbig _ _ 0 _ _ _ 0
        (traceC O (assign acode) cond) [] hIdCc hz3
      simpa using h
    obtain ⟨lr, hlr⟩ := evalT_of_some Fbig O (.rfind' rfCode)
      (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0) 0)
      (if (evalC O (assign acode) cond).1 then 1 else 0) 0
      (rfind_rfCode_eval O Fbig hFbig5 _ hbit1)
    obtain ⟨_, hlenr⟩ := evalT_spec Fbig O (.rfind' rfCode) _ _ 0 lr hlr
    have hlr0 : lr = [] := List.length_eq_zero_iff.mp hlenr
    rw [hlr0] at hlr
    have hInner3 : evalT O Fbig
          (.comp (.rfind' rfCode)
            (.pair (.comp (.pair .left .right) cc) .zero)) 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1,
            traceC O (assign acode) cond) := by
      have h := evalT_comp_of O Fbig (.rfind' rfCode) _ 0 _ _ _ 0
        (traceC O (assign acode) cond) [] hPack3 hlr
      simpa using h
    have hsF2 := evalT_mono_ge Fs O S _ zs qs ls hsF Fbig (by omega)
    have hwhole : evalT O Fbig
          (.comp S (.comp (.rfind' rfCode)
            (.pair (.comp (.pair .left .right) cc) .zero))) 0
        = some (zs, (evalC O (assign acode) cond).2.1 + qs,
            traceC O (assign acode) cond ++ ls) := by
      have h := evalT_comp_of O Fbig S _ 0 _ _ _ qs
        (traceC O (assign acode) cond) ls hInner3 hsF2
      simpa using h
    refine ⟨Fbig, zs, (evalC O (assign acode) cond).2.1 + qs, ?_, ?_, ?_⟩
    · have hT' : evalT O Fbig (twoStageRfSel cc rfCode S) 0
          = some (zs, (evalC O (assign acode) cond).2.1 + qs,
              traceC O (assign acode) (.iteC cond x y)) := by
        rw [hls, ← htrace] at hwhole
        exact hwhole
      exact hT'
    · rw [hbitcnt.1]; exact hzs
    · rw [hbitcnt.2, hqs]

/-- LIST-EXACT CLASSIFICATION TABLE (corollaries; rows cite the
banked theorems named in section 38 header). -/
theorem listExact_classification :
    (∀ {cc X Y : OCode} {O : Nat → Bool} {acode : Nat} {cond x y : Circ},
      ExactAt cc O acode cond → ExactAt X O acode x → ExactAt Y O acode y →
      TraceListEqAt cc 0 O acode cond → TraceListEqAt X 0 O acode x →
      TraceListEqAt Y 0 O acode y →
      ListExactAt (lazySelCode cc X Y) O acode (.iteC cond x y))
    ∧ (∀ {X Y : OCode} {O : Nat → Bool} {acode : Nat} {x : Circ},
        ExactAt X O acode x → TraceListEqAt X 0 O acode x →
        ∀ (F z q : Nat) (l : List Nat),
          evalT O F (choiceCode X Y) 1 = some (z, q, l) →
          z = (if (evalC O (assign acode) x).1 then 1 else 0)
          ∧ q = (evalC O (assign acode) x).2.1
          ∧ l = traceC O (assign acode) x)
    ∧ (∀ {X Y : OCode} {O : Nat → Bool} {acode : Nat} {y : Circ},
        ExactAt Y O acode y → TraceListEqAt Y 0 O acode y →
        ∀ (F z q : Nat) (l : List Nat),
          evalT O F (choiceCode X Y) 0 = some (z, q, l) →
          z = (if (evalC O (assign acode) y).1 then 1 else 0)
          ∧ q = (evalC O (assign acode) y).2.1
          ∧ l = traceC O (assign acode) y)
    ∧ (∀ (O : Nat → Bool) (acode c0 c1 c2 : Nat),
        ListExactAt (rfindSelLeaf c0 c1 c2) O acode
          (.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2)))
    ∧ (∀ {cc xc yc : OCode} {O : Nat → Bool} {acode : Nat} {cond x y : Circ},
        ExactAt cc O acode cond → ExactAt xc O acode x →
        ExactAt yc O acode y → TraceListEqAt cc 0 O acode cond →
        TraceListEqAt xc 0 O acode x → TraceListEqAt yc 0 O acode y →
        (ListExactAt (precSelCode cc xc yc) O acode (.iteC cond x y)
          ↔ (evalC O (assign acode) cond).1 = false
            ∨ traceC O (assign acode) y = []))
    ∧ ((∀ {F cc xc yc : OCode} {O : Nat → Bool} {acode : Nat}
          {cond x y : Circ},
        ExactAt cc O acode cond → ExactAt xc O acode x →
        ExactAt yc O acode y →
        ListExactAt (eagerSelCode F cc xc yc) O acode (.iteC cond x y) →
        (((evalC O (assign acode) cond).1 = true
            → (evalC O (assign acode) y).2.1 = 0)
          ∧ ((evalC O (assign acode) cond).1 = false
            → (evalC O (assign acode) x).2.1 = 0)))
      ∧ (∀ {F cc xc yc : OCode} {O : Nat → Bool} {acode : Nat}
          {cond x y : Circ},
        ExactAt cc O acode cond → ExactAt xc O acode x →
        ExactAt yc O acode y →
        (evalC O (assign acode) cond).1 = true →
        (evalC O (assign acode) y).2.1 ≠ 0 →
        ¬ ListExactAt (eagerSelCode F cc xc yc) O acode (.iteC cond x y)))
    ∧ ((∀ {ct route B0 B1 : OCode} {A m' : Nat → Nat → Nat}
          {O : Nat → Bool} {acode : Nat} {cond x y : Circ},
        (∃ F, OEvalnQ O F ct 0
          = some (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
              (evalC O (assign acode) cond).2.1,
            (evalC O (assign acode) cond).2.1)) →
        (∃ F, OEvalnQ O F route
          (Nat.pair (if (evalC O (assign acode) cond).1 then 1 else 0)
              (evalC O (assign acode) cond).2.1)
          = some (Nat.pair (A (if (evalC O (assign acode) cond).1 then 1 else 0)
                (evalC O (assign acode) cond).2.1)
              (m' (if (evalC O (assign acode) cond).1 then 1 else 0)
                (evalC O (assign acode) cond).2.1), 0)) →
        (ExactAt (routedSelCode2 ct route B0 B1) O acode (.iteC cond x y)
          ↔ RoutedArmExactGen2 A m' B0 B1 O acode cond x y))
      ∧ (¬ ListExactAt
          (routedSelCode2
            (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)
            (.pair (constNat 0)
              (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
            (.comp .query (constNat 0))
            (.comp .right .right))
          (fun _ => true) 0
          (.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
            (.oracleLeaf 2))
        ∧ ExactAt
          (routedSelCode2
            (.comp (.pair (.comp .query (constNat 0)) (constNat 1)) .zero)
            (.pair (constNat 0)
              (.comp (.prec (constNat 0) (constNat 1)) (.pair .zero .left)))
            (.comp .query (constNat 0))
            (.comp .right .right))
          (fun _ => true) 0
          (.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
            (.oracleLeaf 2))))
    ∧ (∀ {cc X Y : OCode} {O : Nat → Bool} {acode : Nat} {cond x y : Circ}
        {idx : Nat},
        ExactAt cc O acode cond → ExactAt X O acode x → ExactAt Y O acode y →
        TraceListEqAt cc 0 O acode cond → TraceListEqAt X 0 O acode x →
        TraceListEqAt Y 0 O acode y →
        (ListExactAt (indexSelCode cc X Y idx) O acode (.iteC cond x y)
          ↔ idx % 2 = 0 ∨ (evalC O (assign acode) cond).1 = false
            ∨ traceC O (assign acode) y = []))
    ∧ (∀ {cc S : OCode} {O : Nat → Bool} {acode : Nat} {cond x y : Circ},
        ExactAt cc O acode cond →
        (ListExactAt (twoStageRfSel cc rfCode S) O acode (.iteC cond x y)
          ↔ TraceListEqAt cc 0 O acode cond
            ∧ ListExactInput S O acode
                (if (evalC O (assign acode) cond).1 then 1 else 0)
                (if (evalC O (assign acode) cond).1 then x else y))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro cc X Y O acode cond x y hc hX hY hccT hXT hYT
    exact lazySelCode_listExactAt hc hX hY hccT hXT hYT
  · intro X Y O acode x hX hXT
    exact choiceCode_at_one_traceList hX hXT
  · intro X Y O acode y hY hYT
    exact choiceCode_at_zero_traceList hY hYT
  · intro O acode c0 c1 c2
    exact rfindSelLeaf_listExactAt O acode c0 c1 c2
  · intro cc xc yc O acode cond x y hc hx hy hccT hXT hYT
    exact precSelCode_listExactAt_iff hc hx hy hccT hXT hYT
  · intro F cc xc yc O acode cond x y hc hx hy hlist
    exact eagerSel_exact_imp hc hx hy (listExactAt_imp_exactAt hlist)
  · intro F cc xc yc O acode cond x y hc hx hy hcond hne hlist
    exact hne ((eagerSel_exact_imp hc hx hy
      (listExactAt_imp_exactAt hlist)).1 hcond)
  · intro ct route B0 B1 A m' O acode cond x y hct hroute
    exact routedGen2_exact_iff_at hct hroute
  · exact routedGen2_countExact_not_listExact
  · intro cc X Y O acode cond x y idx hc hX hY hccT hXT hYT
    exact indexSelCode_listExactAt_iff hc hX hY hccT hXT hYT
  · intro cc S O acode cond x y hc
    exact twoStageRfSel_listExactAt_iff hc


/-! ## 39. (loop_bridgecoding_16, Task 1) Redundant-index
characterization: decidable circuit redundancy, and joint
flip invariance strict beyond per-index redundancy

- `circuitRedundantIdx_decidable`: circuit redundancy
  (loop_15 definition) is decidable: it is equality of two
  concrete `evalC` triples.
- `not_mem_oracleIdx_imp_circuitRedundant`: indices outside
  `oracleIdx` are redundant (loop_12 agreement machinery).
- `circuitRedundantIdx_dead_mem`: the converse fails: a dead
  index (in `oracleIdx`, in the unchosen branch) is still
  circuit-redundant. oracleIdx membership is sufficient,
  not necessary; the evalC equality is the exact test.
- `flipList` / `SetFlipInvariant`: simultaneous flip of a
  whole index set.
- `xorPairCode i j`: XOR of the two queried bits assembled
  from andProg/notProg/orProg.
- `xorPairCode_joint_not_individual`: for distinct `i,j<50`,
  at the all-true oracle neither index is individually
  flip-invariant for the XOR code (single flip changes the
  value), the set {i,j} is jointly flip-invariant (double
  flip preserves value and count), and vanish fails.
  Generalizes loop_15's OR separation to the dual pattern:
  joint invariance without any individual invariance. -/

/-- Circuit redundancy is decidable (equality of triples). -/
def circuitRedundantIdx_decidable (O : Nat → Bool) (acode : Nat)
    (cond x y : Circ) (j : Nat) :
    Decidable (CircuitRedundantIdx O acode cond x y j) :=
  inferInstanceAs (Decidable
    (evalC (flipAt O j) (assign acode) (.iteC cond x y)
      = evalC O (assign acode) (.iteC cond x y)))

/-- Indices outside `oracleIdx` are circuit-redundant. -/
theorem not_mem_oracleIdx_imp_circuitRedundant {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ} {j : Nat}
    (h : j ∉ oracleIdx (.iteC cond x y)) :
    CircuitRedundantIdx O acode cond x y j :=
  evalC_eq_of_agreeIdx (.iteC cond x y) O (assign acode) (flipAt O j)
    (assign acode)
    (fun k hk => flipAt_agree_of_ne (fun hkj => h (hkj ▸ hk)))
    (fun k _ => rfl)

/-- Dead indices are circuit-redundant despite membership. -/
theorem circuitRedundantIdx_dead_mem :
    CircuitRedundantIdx (fun _ => true) 0 (.oracleLeaf 0)
        (.oracleLeaf 1) (.oracleLeaf 2) 2
    ∧ 2 ∈ oracleIdx (.iteC (.oracleLeaf 0) (.oracleLeaf 1)
        (.oracleLeaf 2)) := by
  constructor
  · simp [CircuitRedundantIdx, evalC, flipAt]
  · simp [oracleIdx]

/-- Flip a whole list of oracle indices simultaneously. -/
def flipList (O : Nat → Bool) (js : List Nat) : Nat → Bool :=
  fun k => if k ∈ js then !(O k) else O k

/-- Set flip invariance: flipping exactly the set `js`
preserves the result pair of every traced evaluation whose
list contains `js`. -/
def SetFlipInvariant (S : OCode) (O : Nat → Bool) (inp : Nat)
    (js : List Nat) : Prop :=
  ∀ (F z q : Nat) (l : List Nat),
    evalT O F S inp = some (z, q, l) → js ⊆ l →
    ∀ z' q', OEvalnQ (flipList O js) F S inp = some (z', q') →
    (z, q) = (z', q')

/-- XOR of two queried bits, via the one-bit program kit. -/
def xorPairCode (i j : Nat) : OCode :=
  .comp orProg (.pair
    (.comp andProg (.pair (.comp .query (constNat i))
      (.comp notProg (.comp .query (constNat j)))))
    (.comp andProg (.pair (.comp notProg (.comp .query (constNat i)))
      (.comp .query (constNat j)))))

/-- Traced evaluation of the XOR-pair code at fuel 100. -/
theorem xorPairCode_evalT (O : Nat → Bool) (i j : Nat)
    (hi : i < 50) (hj : j < 50) :
    evalT O 100 (xorPairCode i j) 1
      = some ((if O i then 1 else 0) * (1 - (if O j then 1 else 0))
          + (1 - (if O i then 1 else 0)) * (if O j then 1 else 0)
          - ((if O i then 1 else 0) * (1 - (if O j then 1 else 0)))
            * ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0)),
          4, [i, j, i, j]) := by
  have hQi : evalT O 100 (.comp .query (constNat i)) 1
      = some ((if O i then 1 else 0), 1, [i]) :=
    evalT_query_const_at O 100 i 1 (by omega) (by norm_num)
  have hQj : evalT O 100 (.comp .query (constNat j)) 1
      = some ((if O j then 1 else 0), 1, [j]) :=
    evalT_query_const_at O 100 j 1 (by omega) (by norm_num)
  have hNotJ : evalT O 100 (.comp notProg (.comp .query (constNat j))) 1
      = some (1 - (if O j then 1 else 0), 1, [j]) := by
    obtain ⟨ln, hln⟩ := evalT_of_some 100 O notProg (if O j then 1 else 0) (1 - (if O j then 1 else 0)) 0
      (notProg_eval O 100 _ (by cases O j <;> simp) (by norm_num))
    obtain ⟨_, hlen⟩ := evalT_spec 100 O notProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have h := evalT_comp_of O 100 notProg _ 1 _ _ 1 0 [j] [] hQj hln
    simpa using h
  have hNotI : evalT O 100 (.comp notProg (.comp .query (constNat i))) 1
      = some (1 - (if O i then 1 else 0), 1, [i]) := by
    obtain ⟨ln, hln⟩ := evalT_of_some 100 O notProg (if O i then 1 else 0) (1 - (if O i then 1 else 0)) 0
      (notProg_eval O 100 _ (by cases O i <;> simp) (by norm_num))
    obtain ⟨_, hlen⟩ := evalT_spec 100 O notProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have h := evalT_comp_of O 100 notProg _ 1 _ _ 1 0 [i] [] hQi hln
    simpa using h
  have hAnd1 : evalT O 100
      (.comp andProg (.pair (.comp .query (constNat i))
        (.comp notProg (.comp .query (constNat j))))) 1
      = some ((if O i then 1 else 0) * (1 - (if O j then 1 else 0)),
          2, [i, j]) := by
    have hpair := evalT_pair_of O 100 _ _ 1 _ _ 1 1 [i] [j] hQi hNotJ
    obtain ⟨ln, hln⟩ := evalT_of_some 100 O andProg
      (Nat.pair (if O i then 1 else 0) (1 - (if O j then 1 else 0))) ((if O i then 1 else 0) * (1 - (if O j then 1 else 0))) 0
      (andProg_eval O 100 _ _ (by cases O i <;> simp)
        (by cases O j <;> simp) (by norm_num))
    obtain ⟨_, hlen⟩ := evalT_spec 100 O andProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have h := evalT_comp_of O 100 andProg _ 1 _ _ 2 0 [i, j] [] hpair hln
    simpa using h
  have hAnd2 : evalT O 100
      (.comp andProg (.pair (.comp notProg (.comp .query (constNat i)))
        (.comp .query (constNat j)))) 1
      = some ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0),
          2, [i, j]) := by
    have hpair := evalT_pair_of O 100 _ _ 1 _ _ 1 1 [i] [j] hNotI hQj
    obtain ⟨ln, hln⟩ := evalT_of_some 100 O andProg
      (Nat.pair (1 - (if O i then 1 else 0)) (if O j then 1 else 0)) ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0)) 0
      (andProg_eval O 100 _ _ (by cases O i <;> simp)
        (by cases O j <;> simp) (by norm_num))
    obtain ⟨_, hlen⟩ := evalT_spec 100 O andProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have h := evalT_comp_of O 100 andProg _ 1 _ _ 2 0 [i, j] [] hpair hln
    simpa using h
  have hOuter : evalT O 100 (.pair
      (.comp andProg (.pair (.comp .query (constNat i))
        (.comp notProg (.comp .query (constNat j)))))
      (.comp andProg (.pair (.comp notProg (.comp .query (constNat i)))
        (.comp .query (constNat j))))) 1
      = some (Nat.pair ((if O i then 1 else 0) * (1 - (if O j then 1 else 0)))
          ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0)),
          4, [i, j, i, j]) := by
    have h := evalT_pair_of O 100 _ _ 1 _ _ 2 2 [i, j] [i, j] hAnd1 hAnd2
    simpa using h
  obtain ⟨ln, hln⟩ := evalT_of_some 100 O orProg
    (Nat.pair ((if O i then 1 else 0) * (1 - (if O j then 1 else 0))) ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0))) (((if O i then 1 else 0) * (1 - (if O j then 1 else 0))) + ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0)) - ((if O i then 1 else 0) * (1 - (if O j then 1 else 0))) * ((1 - (if O i then 1 else 0)) * (if O j then 1 else 0))) 0
    (orProg_eval O 100 _ _ (by cases O i <;> cases O j <;> simp)
      (by cases O i <;> cases O j <;> simp) (by norm_num))
  obtain ⟨_, hlen⟩ := evalT_spec 100 O orProg _ _ 0 ln hln
  have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
  rw [hln0] at hln
  have h := evalT_comp_of O 100 orProg _ 1 _ _ 4 0 [i, j, i, j] []
    hOuter hln
  simpa [xorPairCode] using h

/-- XOR pair: jointly flip-invariant as a set, neither index
individually flip-invariant, and vanish fails. -/
theorem xorPairCode_joint_not_individual {i j : Nat} (hij : i ≠ j)
    (hi : i < 50) (hj : j < 50) :
    ¬ TraceIdxFlipInvariant (xorPairCode i j) (fun _ => true) 1 i
    ∧ ¬ TraceIdxFlipInvariant (xorPairCode i j) (fun _ => true) 1 j
    ∧ SetFlipInvariant (xorPairCode i j) (fun _ => true) 1 [i, j]
    ∧ ¬ Stage2Vanish (xorPairCode i j) (fun _ => true) 0
        .constT .constF := by
  have hji : j ≠ i := Ne.symm hij
  have hT0 : evalT (fun _ => true) 100 (xorPairCode i j) 1
      = some (0, 4, [i, j, i, j]) := by
    simpa using xorPairCode_evalT (fun _ => true) i j hi hj
  have hFlipI : OEvalnQ (flipAt (fun _ => true) i) 100 (xorPairCode i j) 1
      = some (1, 4) := by
    have h : evalT (flipAt (fun _ => true) i) 100 (xorPairCode i j) 1
        = some (1, 4, [i, j, i, j]) := by
      simpa [flipAt, hji] using xorPairCode_evalT
        (flipAt (fun _ => true) i) i j hi hj
    exact (evalT_spec 100 _ _ 1 1 4 _ h).1
  have hFlipJ : OEvalnQ (flipAt (fun _ => true) j) 100 (xorPairCode i j) 1
      = some (1, 4) := by
    have h : evalT (flipAt (fun _ => true) j) 100 (xorPairCode i j) 1
        = some (1, 4, [i, j, i, j]) := by
      simpa [flipAt, hij] using xorPairCode_evalT
        (flipAt (fun _ => true) j) i j hi hj
    exact (evalT_spec 100 _ _ 1 1 4 _ h).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hInv
    have h := hInv 100 0 4 [i, j, i, j] hT0 (by simp) 1 4 hFlipI
    simp at h
  · intro hInv
    have h := hInv 100 0 4 [i, j, i, j] hT0 (by simp) 1 4 hFlipJ
    simp at h
  · intro F z q l hl _hsub z' q' hev
    have h1 := evalT_mono_ge F (fun _ => true) _ 1 z q l hl (max F 100)
      (Nat.le_max_left _ _)
    have h2 := evalT_mono_ge 100 (fun _ => true) _ 1 _ _ _ hT0 (max F 100)
      (Nat.le_max_right _ _)
    have heq := Option.some.inj (h1.symm.trans h2)
    obtain ⟨hz0, hrest⟩ := Prod.mk.injEq .. |>.mp heq
    obtain ⟨hq4, _⟩ := Prod.mk.injEq .. |>.mp hrest
    obtain ⟨l'', hl''⟩ := evalT_of_some F (flipList (fun _ => true) [i, j])
      _ 1 z' q' hev
    have h3 := evalT_mono_ge F (flipList (fun _ => true) [i, j]) _ 1 z' q' l''
      hl'' (max F 100) (Nat.le_max_left _ _)
    have hC : evalT (flipList (fun _ => true) [i, j]) (max F 100)
        (xorPairCode i j) 1 = some (0, 4, [i, j, i, j]) := by
      have h := evalT_mono_ge 100 (flipList (fun _ => true) [i, j]) _ 1 _ _ _
        (xorPairCode_evalT (flipList (fun _ => true) [i, j]) i j hi hj)
        (max F 100) (Nat.le_max_right _ _)
      simpa [flipList] using h
    have heq2 := Option.some.inj (h3.symm.trans hC)
    obtain ⟨hz'0, hrest2⟩ := Prod.mk.injEq .. |>.mp heq2
    obtain ⟨hq'4, _⟩ := Prod.mk.injEq .. |>.mp hrest2
    rw [hz0, hq4, hz'0, hq'4]
  · intro hv
    have hev := hv.1 (flipAt (fun _ => true) i) 100 0 4 (by simp [traceC])
      (evalT_spec 100 _ _ 1 0 4 _ hT0).1
    rw [hFlipI] at hev
    have hcontra := Option.some.inj hev
    simp at hcontra

/-! ## 40. (loop_bridgecoding_16, Task 2) Arbitrary codings:
list-exactness normalization and a k-way exotic coding

- `listExactAt_iff_evalT`: for arbitrary codes (hence any
  `coding : Circ → OCode` at a point), list-exactness is
  exactly the existence of a traced triple with the
  canonical (bit, lazy count, `traceC`) payload.
- `indexSelKCode cc X Y idx`: 3-way whole-index selection
  (`idx % 3`): lazySel / precSel / twoStageRfSel-with-choice.
  This is outside the parity `indexSelCode` class: the
  selection function is not determined by parity.
- `indexSelKCode_listExactAt_iff`: under exact +
  list-faithful subcodes, list-exact iff `idx % 3 = 0`, or
  (`idx % 3 = 1` and cond false or `traceC y = []`), or
  `idx % 3 = 2` (the twoStage branch is unconditional,
  by `twoStageRfSel_listExactAt_iff` and the loop_14
  choiceCode trace lists).
- `kWayCoding acode idx : Circ → OCode`: the k-way coding
  on all circuits (leaf/oracleOf/not/and/or/ite shapes;
  only the iteC node is exotic).
- `kWayCoding_listExactAt_iteC`: its node characterization,
  inherited from `indexSelKCode_listExactAt_iff`.
- `indexSelKCode_four_ne_parity`: at `idx = 4` the k-way
  code is prec-conditional while the parity code is the
  unconditional lazy selector: the two index-selection
  classes are separated. No finite index-modulus table
  exhausts index-dependent selection (the construction is
  uniform in the modulus); compositional-selector classes
  with internal selection (lazy/choice/prec) are therefore
  not exhaustive for arbitrary codings. -/

/-- List-exactness normalized to a canonical traced triple. -/
theorem listExactAt_iff_evalT {P : OCode} {O : Nat → Bool}
    {acode : Nat} {c : Circ} :
    ListExactAt P O acode c
      ↔ ∃ F, evalT O F P 0
          = some ((if (evalC O (assign acode) c).1 then 1 else 0),
              (evalC O (assign acode) c).2.1,
              traceC O (assign acode) c) := by
  constructor
  · rintro ⟨F, z, q, hT, hz, hq⟩
    rw [hz, hq] at hT
    exact ⟨F, hT⟩
  · rintro ⟨F, hT⟩
    exact ⟨F, _, _, hT, rfl, rfl⟩

/-- 3-way whole-index selector over the banked selector
shapes: lazy (mod 0), prec (mod 1), twoStage-choice (mod 2). -/
def indexSelKCode (cc X Y : OCode) (idx : Nat) : OCode :=
  if idx % 3 = 0 then lazySelCode cc X Y
  else if idx % 3 = 1 then precSelCode cc X Y
  else twoStageRfSel cc rfCode (choiceCode X Y)

/-- List-exactness characterization of the 3-way selector. -/
theorem indexSelKCode_listExactAt_iff {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ} {idx : Nat}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y)
    (hccT : TraceListEqAt cc 0 O acode cond)
    (hXT : TraceListEqAt X 0 O acode x)
    (hYT : TraceListEqAt Y 0 O acode y) :
    ListExactAt (indexSelKCode cc X Y idx) O acode (.iteC cond x y)
      ↔ idx % 3 = 0
        ∨ (idx % 3 = 1
          ∧ ((evalC O (assign acode) cond).1 = false
            ∨ traceC O (assign acode) y = []))
        ∨ idx % 3 = 2 := by
  have hchoiceInput : ListExactInput (choiceCode X Y) O acode
      (if (evalC O (assign acode) cond).1 then 1 else 0)
      (if (evalC O (assign acode) cond).1 then x else y) := by
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have e1 : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
        simp [hc0]
      have e2 : (if (evalC O (assign acode) cond).1 then x else y) = x := by
        simp [hc0]
      rw [e1, e2]
      obtain ⟨F, hF⟩ := choiceCode_eval1 hX
      obtain ⟨l, hl⟩ := evalT_of_some F O _ 1 _ _ hF
      obtain ⟨hz, hq, hl'⟩ := choiceCode_at_one_traceList hX hXT F _ _ l hl
      exact ⟨F, _, _, l, hl, hz, hq, hl'⟩
    · have hc0' : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have e1 : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
        simp [hc0']
      have e2 : (if (evalC O (assign acode) cond).1 then x else y) = y := by
        simp [hc0']
      rw [e1, e2]
      obtain ⟨F, hF⟩ := choiceCode_eval0 hY
      obtain ⟨l, hl⟩ := evalT_of_some F O _ 0 _ _ hF
      obtain ⟨hz, hq, hl'⟩ := choiceCode_at_zero_traceList hY hYT F _ _ l hl
      exact ⟨F, _, _, l, hl, hz, hq, hl'⟩
  by_cases h0 : idx % 3 = 0
  · have e : indexSelKCode cc X Y idx = lazySelCode cc X Y := by
      simp [indexSelKCode, h0]
    constructor
    · intro _
      exact Or.inl h0
    · intro _
      rw [e]
      exact lazySelCode_listExactAt hc hX hY hccT hXT hYT
  · by_cases h1 : idx % 3 = 1
    · have e : indexSelKCode cc X Y idx = precSelCode cc X Y := by
        simp [indexSelKCode, h0, h1]
      rw [e, precSelCode_listExactAt_iff hc hX hY hccT hXT hYT]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨h1, h⟩)
      · intro h
        rcases h with h | ⟨_, h⟩ | h
        · exact absurd h h0
        · exact h
        · exact absurd h (by omega)
    · have h2 : idx % 3 = 2 := by omega
      have e : indexSelKCode cc X Y idx
          = twoStageRfSel cc rfCode (choiceCode X Y) := by
        simp [indexSelKCode, h0, h1]
      constructor
      · intro _
        exact Or.inr (Or.inr h2)
      · intro _
        rw [e]
        exact (twoStageRfSel_listExactAt_iff hc).mpr ⟨hccT, hchoiceInput⟩

/-- The 3-way coding on all circuits (only iteC is exotic). -/
def kWayCoding (acode idx : Nat) : Circ → OCode
  | .constF => constNat 0
  | .constT => constNat 1
  | .input i => constNat (if assign acode i then 1 else 0)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (kWayCoding acode idx c)
  | .andC a b => .comp andProg
      (.pair (kWayCoding acode idx a) (kWayCoding acode idx b))
  | .orC a b => .comp orProg
      (.pair (kWayCoding acode idx a) (kWayCoding acode idx b))
  | .oracleOf c => .comp .query (kWayCoding acode idx c)
  | .iteC cond x y => indexSelKCode (kWayCoding acode idx cond)
      (kWayCoding acode idx x) (kWayCoding acode idx y) idx

/-- Node characterization of the k-way coding. -/
theorem kWayCoding_listExactAt_iteC {acode idx : Nat} {O : Nat → Bool}
    {cond x y : Circ}
    (hc : ExactAt (kWayCoding acode idx cond) O acode cond)
    (hX : ExactAt (kWayCoding acode idx x) O acode x)
    (hY : ExactAt (kWayCoding acode idx y) O acode y)
    (hccT : TraceListEqAt (kWayCoding acode idx cond) 0 O acode cond)
    (hXT : TraceListEqAt (kWayCoding acode idx x) 0 O acode x)
    (hYT : TraceListEqAt (kWayCoding acode idx y) 0 O acode y) :
    ListExactAt (kWayCoding acode idx (.iteC cond x y)) O acode
        (.iteC cond x y)
      ↔ idx % 3 = 0
        ∨ (idx % 3 = 1
          ∧ ((evalC O (assign acode) cond).1 = false
            ∨ traceC O (assign acode) y = []))
        ∨ idx % 3 = 2 := by
  have e : kWayCoding acode idx (.iteC cond x y)
      = indexSelKCode (kWayCoding acode idx cond)
          (kWayCoding acode idx x) (kWayCoding acode idx y) idx := rfl
  rw [e]
  exact indexSelKCode_listExactAt_iff hc hX hY hccT hXT hYT

/-- Separation: at idx 4 the k-way code is prec-conditional
while the parity code is the unconditional lazy selector. -/
theorem indexSelKCode_four_ne_parity {cc X Y : OCode} {O : Nat → Bool}
    {acode : Nat} {cond x y : Circ}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y)
    (hccT : TraceListEqAt cc 0 O acode cond)
    (hXT : TraceListEqAt X 0 O acode x)
    (hYT : TraceListEqAt Y 0 O acode y) :
    (ListExactAt (indexSelKCode cc X Y 4) O acode (.iteC cond x y)
      ↔ (evalC O (assign acode) cond).1 = false
        ∨ traceC O (assign acode) y = [])
    ∧ ListExactAt (indexSelCode cc X Y 4) O acode (.iteC cond x y) := by
  constructor
  · have h := indexSelKCode_listExactAt_iff (idx := 4) hc hX hY hccT hXT hYT
    exact h.trans (by simp)
  · exact (indexSelCode_listExactAt_iff hc hX hY hccT hXT hYT).mpr
      (Or.inl (by norm_num))


/-! ## 41. (loop_bridgecoding_17, B1 universal coding) progAll:
structural-recursion lazy coding of all circuits

- `progAll acode : Circ -> OCode`: const/input by constant
  codes, oracleLeaf by query-after-constant, not/and/or by
  the prog kit over recursive subcodings, oracleOf by
  query-after-subcoding, iteC by `lazySelCode` over the
  three recursive subcodings (loop_11 exotic lazy dispatch:
  condition evaluated once, chosen branch only).
- `traceListEqAt_of_listExactAt`: list-exactness at one
  fuel gives `TraceListEqAt` at all fuels (mono+unique).
- `progAll_listExactAt`: for every circuit, oracle and
  acode, `progAll` is list-exact (exists-F form: leaf F=2,
  oracleLeaf F=k+2, composite F = max of subcode fuels
  and the prog-kit guard 3/20/25). Induction on Circ;
  iteC case is loop_14 `lazySelCode_listExactAt`.
- `progAll_exactAt`: count-level lazy exactness for all
  Circ (B1-lazy via construction, at this model level). -/

/-- Universal structural coding of circuits. -/
def progAll (acode : Nat) : Circ → OCode
  | .constF => constNat 0
  | .constT => constNat 1
  | .input i => constNat (if assign acode i then 1 else 0)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (progAll acode c)
  | .andC a b => .comp andProg
      (.pair (progAll acode a) (progAll acode b))
  | .orC a b => .comp orProg
      (.pair (progAll acode a) (progAll acode b))
  | .oracleOf c => .comp .query (progAll acode c)
  | .iteC cond x y => lazySelCode (progAll acode cond)
      (progAll acode x) (progAll acode y)

/-- List-exactness at one fuel implies TraceListEqAt. -/
theorem traceListEqAt_of_listExactAt {P : OCode} {O : Nat → Bool}
    {acode : Nat} {c : Circ} (h : ListExactAt P O acode c) :
    TraceListEqAt P 0 O acode c := by
  obtain ⟨F, z, q, hT, -, -⟩ := h
  intro G z' q' l' hl'
  have h1 := evalT_mono_ge G O P 0 z' q' l' hl' (max G F)
    (Nat.le_max_left _ _)
  have h2 := evalT_mono_ge F O P 0 z q _ hT (max G F)
    (Nat.le_max_right _ _)
  have heq := Option.some.inj (h1.symm.trans h2)
  obtain ⟨_, hrest⟩ := Prod.mk.injEq .. |>.mp heq
  obtain ⟨_, hl⟩ := Prod.mk.injEq .. |>.mp hrest
  exact hl

/-- progAll is list-exact on every circuit. -/
theorem progAll_listExactAt (acode : Nat) (O : Nat → Bool) :
    ∀ c : Circ, ListExactAt (progAll acode c) O acode c := by
  intro c
  induction c with
  | constF =>
    refine ⟨2, 0, 0, ?_, rfl, rfl⟩
    exact evalT_constNat_at 0 2 0 O (by norm_num) (by norm_num)
  | constT =>
    refine ⟨2, 1, 0, ?_, rfl, rfl⟩
    exact evalT_constNat_at 1 2 0 O (by norm_num) (by norm_num)
  | input i =>
    refine ⟨2, (if assign acode i then 1 else 0), 0, ?_, ?_, rfl⟩
    · exact evalT_constNat_at _ 2 0 O
        (by cases assign acode i <;> simp) (by norm_num)
    · cases h : assign acode i <;> simp [evalC, h]
  | oracleLeaf k =>
    refine ⟨k + 2, (if O k then 1 else 0), 1, ?_, ?_, rfl⟩
    · exact evalT_query_const_at O (k + 2) k 0 (by omega) (by omega)
    · rfl
  | notC c ih =>
    obtain ⟨F0, z0, q0, hT0, hz0, hq0⟩ := ih
    set Fbig := max F0 3 with hFdef
    have hz01 : z0 ≤ 1 := by
      rw [hz0]; cases (evalC O (assign acode) c).1 <;> simp
    have hsub : evalT O Fbig (progAll acode c) 0
        = some (z0, q0, traceC O (assign acode) c) :=
      evalT_mono_ge F0 O _ 0 z0 q0 _ hT0 Fbig (by omega)
    obtain ⟨ln, hln⟩ := evalT_of_some Fbig O notProg z0 (1 - z0) 0
      (notProg_eval O Fbig z0 hz01 (by omega))
    obtain ⟨_, hlen⟩ := evalT_spec Fbig O notProg z0 (1 - z0) 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have hwhole := evalT_comp_of O Fbig notProg (progAll acode c) 0 z0
      (1 - z0) q0 0 (traceC O (assign acode) c) [] hsub hln
    refine ⟨Fbig, 1 - z0, q0, ?_, ?_, ?_⟩
    · simpa [progAll, traceC] using hwhole
    · cases hb : (evalC O (assign acode) c).1 <;>
        simp [evalC, hb, hz0]
    · rw [hq0]; simp [evalC]
  | andC a b iha ihb =>
    obtain ⟨Fa, za, qa, hTa, hza, hqa⟩ := iha
    obtain ⟨Fb, zb, qb, hTb, hzb, hqb⟩ := ihb
    set Fbig := max (max Fa Fb) 25 with hFdef
    have hza1 : za ≤ 1 := by
      rw [hza]; cases (evalC O (assign acode) a).1 <;> simp
    have hzb1 : zb ≤ 1 := by
      rw [hzb]; cases (evalC O (assign acode) b).1 <;> simp
    have hsuba : evalT O Fbig (progAll acode a) 0
        = some (za, qa, traceC O (assign acode) a) :=
      evalT_mono_ge Fa O _ 0 za qa _ hTa Fbig (by omega)
    have hsubb : evalT O Fbig (progAll acode b) 0
        = some (zb, qb, traceC O (assign acode) b) :=
      evalT_mono_ge Fb O _ 0 zb qb _ hTb Fbig (by omega)
    have hpair := evalT_pair_of O Fbig _ _ 0 za zb qa qb _ _ hsuba hsubb
    obtain ⟨ln, hln⟩ := evalT_of_some Fbig O andProg
      (Nat.pair za zb) (za * zb) 0
      (andProg_eval O Fbig za zb hza1 hzb1 (by omega))
    obtain ⟨_, hlen⟩ := evalT_spec Fbig O andProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have hwhole := evalT_comp_of O Fbig andProg _ 0 _ _ _ 0 _ [] hpair hln
    refine ⟨Fbig, za * zb, qa + qb, ?_, ?_, ?_⟩
    · simpa [progAll, traceC] using hwhole
    · cases ha : (evalC O (assign acode) a).1 <;>
        cases hb : (evalC O (assign acode) b).1 <;>
        simp [evalC, ha, hb, hza, hzb]
    · rw [hqa, hqb]; simp [evalC]
  | orC a b iha ihb =>
    obtain ⟨Fa, za, qa, hTa, hza, hqa⟩ := iha
    obtain ⟨Fb, zb, qb, hTb, hzb, hqb⟩ := ihb
    set Fbig := max (max Fa Fb) 25 with hFdef
    have hza1 : za ≤ 1 := by
      rw [hza]; cases (evalC O (assign acode) a).1 <;> simp
    have hzb1 : zb ≤ 1 := by
      rw [hzb]; cases (evalC O (assign acode) b).1 <;> simp
    have hsuba : evalT O Fbig (progAll acode a) 0
        = some (za, qa, traceC O (assign acode) a) :=
      evalT_mono_ge Fa O _ 0 za qa _ hTa Fbig (by omega)
    have hsubb : evalT O Fbig (progAll acode b) 0
        = some (zb, qb, traceC O (assign acode) b) :=
      evalT_mono_ge Fb O _ 0 zb qb _ hTb Fbig (by omega)
    have hpair := evalT_pair_of O Fbig _ _ 0 za zb qa qb _ _ hsuba hsubb
    obtain ⟨ln, hln⟩ := evalT_of_some Fbig O orProg
      (Nat.pair za zb) (za + zb - za * zb) 0
      (orProg_eval O Fbig za zb hza1 hzb1 (by omega))
    obtain ⟨_, hlen⟩ := evalT_spec Fbig O orProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have hwhole := evalT_comp_of O Fbig orProg _ 0 _ _ _ 0 _ [] hpair hln
    refine ⟨Fbig, za + zb - za * zb, qa + qb, ?_, ?_, ?_⟩
    · simpa [progAll, traceC] using hwhole
    · cases ha : (evalC O (assign acode) a).1 <;>
        cases hb : (evalC O (assign acode) b).1 <;>
        simp [evalC, ha, hb, hza, hzb]
    · rw [hqa, hqb]; simp [evalC]
  | oracleOf c ih =>
    obtain ⟨F0, z0, q0, hT0, hz0, hq0⟩ := ih
    set Fbig := max F0 3 with hFdef
    have hz01 : z0 ≤ 1 := by
      rw [hz0]; cases (evalC O (assign acode) c).1 <;> simp
    have hsub : evalT O Fbig (progAll acode c) 0
        = some (z0, q0, traceC O (assign acode) c) :=
      evalT_mono_ge F0 O _ 0 z0 q0 _ hT0 Fbig (by omega)
    have hquery : evalT O Fbig .query z0
        = some ((if O z0 then 1 else 0), 1, [z0]) :=
      evalT_query_at O Fbig z0 (by omega)
    have hwhole := evalT_comp_of O Fbig .query (progAll acode c) 0 z0
      (if O z0 then 1 else 0) q0 1 (traceC O (assign acode) c) [z0]
      hsub hquery
    refine ⟨Fbig, (if O z0 then 1 else 0), q0 + 1, ?_, ?_, ?_⟩
    · simpa [progAll, traceC, hz0] using hwhole
    · rw [hz0]; rfl
    · rw [hq0]; simp [evalC]
  | iteC cond x y ihc ihx ihy =>
    show ListExactAt (lazySelCode (progAll acode cond)
      (progAll acode x) (progAll acode y)) O acode (.iteC cond x y)
    exact lazySelCode_listExactAt (listExactAt_imp_exactAt ihc)
      (listExactAt_imp_exactAt ihx) (listExactAt_imp_exactAt ihy)
      (traceListEqAt_of_listExactAt ihc)
      (traceListEqAt_of_listExactAt ihx)
      (traceListEqAt_of_listExactAt ihy)

/-- progAll is lazy-exact (count level) on every circuit:
B1-lazy by construction at this model level. -/
theorem progAll_exactAt (acode : Nat) (O : Nat → Bool) (c : Circ) :
    ExactAt (progAll acode c) O acode c :=
  listExactAt_imp_exactAt (progAll_listExactAt acode O c)


/-! ## 42. (loop_bridgecoding_18, Task 1) fuelOf packaging:
progAll traced evaluation at the explicit recursive fuel

- `fuelOf : Circ -> Nat`: leaves 2 (oracleLeaf k+2),
  notC/oracleOf max(sub,3), andC/orC max(max a b,25),
  iteC max(max cond x y)+50 (dominates loop_14 lazySel
  assembly: choiceCode internal fuels are subcode fuel
  +20, assembly padding +10; 50 is a safe explicit guard).
- `yChoiceCode_eval1_at`, `choiceCode_eval1_at`,
  `choiceCode_eval0_at`: choiceCode evaluations at a given
  sufficiently large fuel (explicit-fuel versions of the
  loop_09/11 existential lemmas, for bits).
- `progAll_evalT_at_fuelOf`: evalT of progAll at fuelOf c
  is the canonical triple (bit, lazy count, traceC), for
  all c, by the loop_17 induction with fuelOf in place of
  the existentials.
- `progAll_tmCost_at_fuelOf`: tmCost form:
  `tmCost O (fuelOf c) (progAll acode c) 0
   = (fuelOf c, (evalC O (assign acode) c).2.1)`. -/

/-- Explicit recursive fuel for progAll (dial packaging). -/
def fuelOf : Circ → Nat
  | .constF => 2
  | .constT => 2
  | .input _ => 2
  | .oracleLeaf k => k + 2
  | .notC c => max (fuelOf c) 3
  | .andC a b => max (max (fuelOf a) (fuelOf b)) 25
  | .orC a b => max (max (fuelOf a) (fuelOf b)) 25
  | .oracleOf c => max (fuelOf c) 3
  | .iteC cond x y =>
      max (max (fuelOf cond) (fuelOf x)) (fuelOf y) + 50

/-- Every circuit has fuel at least 2. -/
theorem fuelOf_pos : ∀ c : Circ, 2 ≤ fuelOf c := by
  intro c
  cases c <;> simp only [fuelOf] <;> omega

/-- yChoiceCode at input 1 at explicit fuel >= 10. -/
theorem yChoiceCode_eval1_at {Y : OCode} {O : Nat → Bool} {F : Nat}
    (hF : 10 ≤ F) :
    OEvalnQ O F (yChoiceCode Y) 1 = some (0, 0) := by
  have h10 : OEvalnQ O 10 (yChoiceCode Y) 1 = some (0, 0) := by
    have hpair : OEvalnQ O 10 (.pair .zero notProg) 1
        = some (Nat.pair 0 0, 0) := by
      have h1 := OEvalnQ_pair_some O 10 (by omega) .zero notProg 1 0
        (1 - 1) 0 0 (by omega) (OEvalnQ_zero_some O _ (by omega) 1 (by omega))
        (notProg_eval O 10 1 (by omega) (by omega))
      simpa using h1
    have hprec : OEvalnQ O 10 (.prec .zero (.comp Y .zero))
        (Nat.pair 0 0) = some (0, 0) :=
      OEvalnQ_prec_zero_some O 9 .zero (.comp Y .zero) 0 0 0
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
    have hwhole := OEvalnQ_comp_some O 10 (by omega) _ _ 1 _ _ _ _
      (by omega) (by have e : Nat.pair 0 0 = 0 := rfl; omega) hpair hprec
    simpa [yChoiceCode] using hwhole
  exact OEvalnQ_mono 10 F hF _ 1 O _ h10

/-- choiceCode at stop 1 at explicit fuel. -/
theorem choiceCode_eval1_at {X Y : OCode} {O : Nat → Bool} {F vx qx : Nat}
    (hF : 10 ≤ F) (hX : OEvalnQ O F X 0 = some (vx, qx)) :
    OEvalnQ O F (choiceCode X Y) 1 = some (vx, qx) := by
  have hpair : OEvalnQ O F (.pair (yChoiceCode Y) (.pair .left .right)) 1
      = some (Nat.pair 0 1, 0 + 0) := by
    have hid1 : OEvalnQ O F (.pair .left .right) 1 = some (1, 0) :=
      idCode_eval O F (by omega) 1 (by omega)
    have h1 := OEvalnQ_pair_some O F (by omega) (yChoiceCode Y)
      (.pair .left .right) 1 0 1 0 0
      (by omega) (yChoiceCode_eval1_at hF) hid1
    simpa using h1
  have hpick : OEvalnQ O F (pickCode X) (Nat.pair 0 1) = some (vx, qx) :=
    pickCode_eval_pair1 (by omega) (by omega)
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      (by have e : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl; omega) hX
  have hwhole := OEvalnQ_comp_some O F (by omega) _ _ 1 _ _ _ _
    (by omega) (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpair hpick
  simpa [choiceCode] using hwhole

/-- yChoiceCode at input 0 at explicit fuel (bit values). -/
theorem yChoiceCode_eval0_at {Y : OCode} {O : Nat → Bool} {F vy qy : Nat}
    (hF : 10 ≤ F) (hvy : vy ≤ 1)
    (hY : OEvalnQ O F Y 0 = some (vy, qy)) :
    OEvalnQ O F (yChoiceCode Y) 0 = some (vy, qy) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 10 := ⟨F - 10, by omega⟩
  have hpair : OEvalnQ O (F' + 10) (.pair .zero notProg) 0
      = some (Nat.pair 0 1, 0) := by
    have h1 := OEvalnQ_pair_some O (F' + 10) (by omega) .zero notProg 0 0
      (1 - 0) 0 0 (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (notProg_eval O (F' + 10) 0 (by omega) (by omega))
    simpa using h1
  have hprec : OEvalnQ O (F' + 10) (.prec .zero (.comp Y .zero))
      (Nat.pair 0 1) = some (vy, 0 + 0 + qy) := by
    have hstep : OEvalnQ O (F' + 10) (.comp Y .zero)
        (Nat.pair 0 (Nat.pair 0 0)) = some (vy, qy) := by
      have epair : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl
      have h1 := OEvalnQ_comp_some O (F' + 10) (by omega) Y .zero
        (Nat.pair 0 (Nat.pair 0 0)) 0 vy 0 qy
        (by omega)
        (by omega) (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hY
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O (F' + 8) .zero (.comp Y .zero)
      0 0 0 0 0 vy qy
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (OEvalnQ_prec_zero_some O (F' + 8) .zero (.comp Y .zero) 0 0 0
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))) hstep
    exact hfin
  have hwhole := OEvalnQ_comp_some O (F' + 10) (by omega) _ _ 0 _ _ _ _
    (by omega) (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpair hprec
  simpa [yChoiceCode] using hwhole

/-- choiceCode at stop 0 at explicit fuel (bit values). -/
theorem choiceCode_eval0_at {X Y : OCode} {O : Nat → Bool} {F vy qy : Nat}
    (hF : 10 ≤ F) (hvy : vy ≤ 1)
    (hY : OEvalnQ O F Y 0 = some (vy, qy)) :
    OEvalnQ O F (choiceCode X Y) 0 = some (vy, qy) := by
  have hid0 : OEvalnQ O F (.pair .left .right) 0 = some (0, 0) :=
    idCode_eval O F (by omega) 0 (by omega)
  have hpair : OEvalnQ O F (.pair (yChoiceCode Y) (.pair .left .right)) 0
      = some (Nat.pair vy 0, qy + 0) := by
    have h1 := OEvalnQ_pair_some O F (by omega) (yChoiceCode Y)
      (.pair .left .right) 0 vy 0 qy 0
      (by omega) (yChoiceCode_eval0_at hF hvy hY) hid0
    simpa using h1
  have hpick : OEvalnQ O F (pickCode X) (Nat.pair vy 0) = some (vy, 0) := by
    have hple : Nat.pair vy 0 ≤ 3 :=
      pair_le_three_of_le_one vy 0 hvy (by norm_num)
    exact pickCode_eval_pair0 (r := vy) (by omega) (by omega) (by omega)
  have hple2 : Nat.pair vy 0 ≤ F - 1 := by
    have hple : Nat.pair vy 0 ≤ 3 :=
      pair_le_three_of_le_one vy 0 hvy (by norm_num)
    omega
  have hwhole := OEvalnQ_comp_some O F (by omega) _ _ 0 _ _ _ _
    (by omega) (by omega) hpair hpick
  simpa [choiceCode] using hwhole

/-- progAll traced evaluation at the explicit fuelOf fuel:
the canonical triple, for every circuit. -/
theorem progAll_evalT_at_fuelOf (acode : Nat) (O : Nat → Bool) :
    ∀ c : Circ, evalT O (fuelOf c) (progAll acode c) 0
      = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1,
          traceC O (assign acode) c) := by
  intro c
  induction c with
  | constF =>
    exact evalT_constNat_at 0 2 0 O (by norm_num) (by norm_num)
  | constT =>
    exact evalT_constNat_at 1 2 0 O (by norm_num) (by norm_num)
  | input i =>
    exact evalT_constNat_at _ 2 0 O
      (by cases assign acode i <;> simp) (by norm_num)
  | oracleLeaf k =>
    exact evalT_query_const_at O (k + 2) k 0 (by omega) (by omega)
  | notC c ih =>
    have hF3 : 3 ≤ fuelOf (Circ.notC c) := by
      simp only [fuelOf]; omega
    have hsub : evalT O (fuelOf (Circ.notC c)) (progAll acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
            (evalC O (assign acode) c).2.1,
            traceC O (assign acode) c) :=
      evalT_mono_ge _ O _ 0 _ _ _ ih _ (by simp only [fuelOf]; omega)
    obtain ⟨ln, hln⟩ := evalT_of_some (fuelOf (Circ.notC c)) O notProg
      (if (evalC O (assign acode) c).1 then 1 else 0) (1 - (if (evalC O (assign acode) c).1 then 1 else 0)) 0
      (notProg_eval O (fuelOf (Circ.notC c)) _
        (by cases (evalC O (assign acode) c).1 <;> simp) (by omega))
    obtain ⟨_, hlen⟩ := evalT_spec _ O notProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have hwhole := evalT_comp_of O _ notProg (progAll acode c) 0 _ _ _ 0
      (traceC O (assign acode) c) [] hsub hln
    cases hb : (evalC O (assign acode) c).1 <;>
      simpa [progAll, traceC, evalC, hb] using hwhole
  | andC a b iha ihb =>
    have hF25 : 25 ≤ fuelOf (Circ.andC a b) := by
      simp only [fuelOf]; omega
    have hsuba : evalT O (fuelOf (Circ.andC a b)) (progAll acode a) 0
        = some ((if (evalC O (assign acode) a).1 then 1 else 0),
            (evalC O (assign acode) a).2.1,
            traceC O (assign acode) a) :=
      evalT_mono_ge _ O _ 0 _ _ _ iha _ (by simp only [fuelOf]; omega)
    have hsubb : evalT O (fuelOf (Circ.andC a b)) (progAll acode b) 0
        = some ((if (evalC O (assign acode) b).1 then 1 else 0),
            (evalC O (assign acode) b).2.1,
            traceC O (assign acode) b) :=
      evalT_mono_ge _ O _ 0 _ _ _ ihb _ (by simp only [fuelOf]; omega)
    have hpair := evalT_pair_of O _ _ _ 0 _ _ _ _ _ _ hsuba hsubb
    obtain ⟨ln, hln⟩ := evalT_of_some (fuelOf (Circ.andC a b)) O andProg
      (Nat.pair (if (evalC O (assign acode) a).1 then 1 else 0) (if (evalC O (assign acode) b).1 then 1 else 0)) ((if (evalC O (assign acode) a).1 then 1 else 0) * (if (evalC O (assign acode) b).1 then 1 else 0)) 0
      (andProg_eval O (fuelOf (Circ.andC a b)) _ _
        (by cases (evalC O (assign acode) a).1 <;> simp)
        (by cases (evalC O (assign acode) b).1 <;> simp) (by omega))
    obtain ⟨_, hlen⟩ := evalT_spec _ O andProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have hwhole := evalT_comp_of O _ andProg _ 0 _ _ _ 0 _ [] hpair hln
    cases ha : (evalC O (assign acode) a).1 <;>
      cases hb : (evalC O (assign acode) b).1 <;>
      simpa [progAll, traceC, evalC, ha, hb] using hwhole
  | orC a b iha ihb =>
    have hF25 : 25 ≤ fuelOf (Circ.orC a b) := by
      simp only [fuelOf]; omega
    have hsuba : evalT O (fuelOf (Circ.orC a b)) (progAll acode a) 0
        = some ((if (evalC O (assign acode) a).1 then 1 else 0),
            (evalC O (assign acode) a).2.1,
            traceC O (assign acode) a) :=
      evalT_mono_ge _ O _ 0 _ _ _ iha _ (by simp only [fuelOf]; omega)
    have hsubb : evalT O (fuelOf (Circ.orC a b)) (progAll acode b) 0
        = some ((if (evalC O (assign acode) b).1 then 1 else 0),
            (evalC O (assign acode) b).2.1,
            traceC O (assign acode) b) :=
      evalT_mono_ge _ O _ 0 _ _ _ ihb _ (by simp only [fuelOf]; omega)
    have hpair := evalT_pair_of O _ _ _ 0 _ _ _ _ _ _ hsuba hsubb
    obtain ⟨ln, hln⟩ := evalT_of_some (fuelOf (Circ.orC a b)) O orProg
      (Nat.pair (if (evalC O (assign acode) a).1 then 1 else 0) (if (evalC O (assign acode) b).1 then 1 else 0)) ((if (evalC O (assign acode) a).1 then 1 else 0) + (if (evalC O (assign acode) b).1 then 1 else 0) - (if (evalC O (assign acode) a).1 then 1 else 0) * (if (evalC O (assign acode) b).1 then 1 else 0)) 0
      (orProg_eval O (fuelOf (Circ.orC a b)) _ _
        (by cases (evalC O (assign acode) a).1 <;> simp)
        (by cases (evalC O (assign acode) b).1 <;> simp) (by omega))
    obtain ⟨_, hlen⟩ := evalT_spec _ O orProg _ _ 0 ln hln
    have hln0 : ln = [] := List.length_eq_zero_iff.mp hlen
    rw [hln0] at hln
    have hwhole := evalT_comp_of O _ orProg _ 0 _ _ _ 0 _ [] hpair hln
    cases ha : (evalC O (assign acode) a).1 <;>
      cases hb : (evalC O (assign acode) b).1 <;>
      simpa [progAll, traceC, evalC, ha, hb] using hwhole
  | oracleOf c ih =>
    have hF3 : 3 ≤ fuelOf (Circ.oracleOf c) := by
      simp only [fuelOf]; omega
    have hsub : evalT O (fuelOf (Circ.oracleOf c)) (progAll acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
            (evalC O (assign acode) c).2.1,
            traceC O (assign acode) c) :=
      evalT_mono_ge _ O _ 0 _ _ _ ih _ (by simp only [fuelOf]; omega)
    have hz01 : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hquery : evalT O (fuelOf (Circ.oracleOf c)) .query
          (if (evalC O (assign acode) c).1 then 1 else 0)
        = some ((if O (if (evalC O (assign acode) c).1 then 1 else 0)
            then 1 else 0), 1,
            [(if (evalC O (assign acode) c).1 then 1 else 0)]) :=
      evalT_query_at O _ _ (by omega)
    have hwhole := evalT_comp_of O _ .query (progAll acode c) 0 _ _ _ 1
      (traceC O (assign acode) c) _ hsub hquery
    exact hwhole
  | iteC cond x y ihc ihx ihy =>
    have hFge : fuelOf cond ≤ fuelOf (Circ.iteC cond x y)
      ∧ fuelOf x ≤ fuelOf (Circ.iteC cond x y)
      ∧ fuelOf y ≤ fuelOf (Circ.iteC cond x y)
      ∧ 10 ≤ fuelOf (Circ.iteC cond x y) := by
      simp only [fuelOf]; omega
    obtain ⟨hgeC, hgeX, hgeY, hge10⟩ := hFge
    have hsubC : evalT O (fuelOf (Circ.iteC cond x y))
        (progAll acode cond) 0
        = some ((if (evalC O (assign acode) cond).1 then 1 else 0),
            (evalC O (assign acode) cond).2.1,
            traceC O (assign acode) cond) :=
      evalT_mono_ge _ O _ 0 _ _ _ ihc _ hgeC
    have hsubX : evalT O (fuelOf (Circ.iteC cond x y))
        (progAll acode x) 0
        = some ((if (evalC O (assign acode) x).1 then 1 else 0),
            (evalC O (assign acode) x).2.1,
            traceC O (assign acode) x) :=
      evalT_mono_ge _ O _ 0 _ _ _ ihx _ hgeX
    have hsubY : evalT O (fuelOf (Circ.iteC cond x y))
        (progAll acode y) 0
        = some ((if (evalC O (assign acode) y).1 then 1 else 0),
            (evalC O (assign acode) y).2.1,
            traceC O (assign acode) y) :=
      evalT_mono_ge _ O _ 0 _ _ _ ihy _ hgeY
    have hTLc : TraceListEqAt (progAll acode cond) 0 O acode cond :=
      traceListEqAt_of_listExactAt ⟨fuelOf cond, _, _, ihc, rfl, rfl⟩
    have hTLx : TraceListEqAt (progAll acode x) 0 O acode x :=
      traceListEqAt_of_listExactAt ⟨fuelOf x, _, _, ihx, rfl, rfl⟩
    have hTLy : TraceListEqAt (progAll acode y) 0 O acode y :=
      traceListEqAt_of_listExactAt ⟨fuelOf y, _, _, ihy, rfl, rfl⟩
    have hEx : ExactAt (progAll acode x) O acode x :=
      listExactAt_imp_exactAt ⟨fuelOf x, _, _, ihx, rfl, rfl⟩
    have hEy : ExactAt (progAll acode y) O acode y :=
      listExactAt_imp_exactAt ⟨fuelOf y, _, _, ihy, rfl, rfl⟩
    by_cases hb : (evalC O (assign acode) cond).1 = true
    · have hchO : OEvalnQ O (fuelOf (Circ.iteC cond x y))
          (choiceCode (progAll acode x) (progAll acode y)) 1
          = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              (evalC O (assign acode) x).2.1) :=
        choiceCode_eval1_at hge10 (evalT_spec _ O _ 0 _ _ _ hsubX).1
      obtain ⟨lch, hlch⟩ := evalT_of_some _ O _ 1 _ _ hchO
      obtain ⟨hzch, hqch, hlchT⟩ :=
        choiceCode_at_one_traceList hEx hTLx _ _ _ lch hlch
      rw [hlchT] at hlch
      have hsubC1 : evalT O (fuelOf (Circ.iteC cond x y))
          (progAll acode cond) 0
          = some (1, (evalC O (assign acode) cond).2.1,
              traceC O (assign acode) cond) := by
        simpa [hb] using hsubC
      have hwhole := evalT_comp_of O _ (choiceCode (progAll acode x)
          (progAll acode y)) (progAll acode cond) 0 _ _ _ _ _ _ hsubC1 hlch
      simpa [progAll, lazySelCode, traceC, evalC, hb, hzch, hqch] using hwhole
    · have hb' : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hb
      have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
        cases (evalC O (assign acode) y).1 <;> simp
      have hchO : OEvalnQ O (fuelOf (Circ.iteC cond x y))
          (choiceCode (progAll acode x) (progAll acode y)) 0
          = some ((if (evalC O (assign acode) y).1 then 1 else 0),
              (evalC O (assign acode) y).2.1) :=
        choiceCode_eval0_at hge10 hvy (evalT_spec _ O _ 0 _ _ _ hsubY).1
      obtain ⟨lch, hlch⟩ := evalT_of_some _ O _ 0 _ _ hchO
      obtain ⟨hzch, hqch, hlchT⟩ :=
        choiceCode_at_zero_traceList hEy hTLy _ _ _ lch hlch
      rw [hlchT] at hlch
      have hsubC0 : evalT O (fuelOf (Circ.iteC cond x y))
          (progAll acode cond) 0
          = some (0, (evalC O (assign acode) cond).2.1,
              traceC O (assign acode) cond) := by
        simpa [hb'] using hsubC
      have hwhole := evalT_comp_of O _ (choiceCode (progAll acode x)
          (progAll acode y)) (progAll acode cond) 0 _ _ _ _ _ _ hsubC0 hlch
      simpa [progAll, lazySelCode, traceC, evalC, hb', hzch, hqch] using hwhole

/-- tmCost form of progAll at the explicit fuelOf fuel:
the bits coordinate is the fuel, queries are the lazy count. -/
theorem progAll_tmCost_at_fuelOf (acode : Nat) (O : Nat → Bool)
    (c : Circ) :
    tmCost O (fuelOf c) (progAll acode c) 0
      = (fuelOf c, (evalC O (assign acode) c).2.1) := by
  have hspec := (evalT_spec (fuelOf c) O (progAll acode c) 0 _ _ _
    (progAll_evalT_at_fuelOf acode O c)).1
  simp [tmCost, hspec]


/-! ## 43. (loop_bridgecoding_18, Task 2) B1 slot instantiation
for the progAll coding class (sufficient-fuel form)

Scope, exactly: `ProgAllBridgeSlot acode` carries only the
B1-shaped field (`tm_grounded` in BridgeData form, sister
file BridgeTransferShadow, not imported here): a Circ-side
clock `beta : Circ -> Nat` and the identity
`tmCost O (beta c) (progAll acode c) 0
 = (beta c, (evalC O (assign acode) c).2.1)`
for all circuits c and oracles O. The instance
`progAllBridgeSlot acode` takes beta := fuelOf (section 42)
and discharges the field by `progAll_tmCost_at_fuelOf`.
This is NOT a BridgeData instance: no encode/decode
retraction is claimed (progAll image/surjectivity is not
proved here; cf. loop_03 encodeProg_no_retraction for the
prec coding), no B2/B3/B4 fields, and beta is a fuel clock
on circuits, not a frozen bridge clock on codes: the
loop_02 frozen-beta obstruction (no eval-preserving coding
at frozen bridgeBeta) is unaffected, because this grounding
is at sufficient fuel beta = fuelOf, varying with c. The
class is progAll-coded Circ inputs at input 0 only. -/

/-- B1-shaped slot for the progAll coding class (Circ-side
fuel clock, sufficient-fuel tmCost grounding). -/
structure ProgAllBridgeSlot (acode : Nat) where
  beta : Circ → Nat
  tm_grounded : ∀ (O : Nat → Bool) (c : Circ),
    tmCost O (beta c) (progAll acode c) 0
      = (beta c, (evalC O (assign acode) c).2.1)

/-- The progAll B1 slot at beta := fuelOf. -/
def progAllBridgeSlot (acode : Nat) : ProgAllBridgeSlot acode where
  beta := fuelOf
  tm_grounded := fun O c => progAll_tmCost_at_fuelOf acode O c

/-- The slot clock is the explicit fuelOf clock. -/
theorem progAllBridgeSlot_beta (acode : Nat) (c : Circ) :
    (progAllBridgeSlot acode).beta c = fuelOf c := rfl

/-- B1 grounding for progAll-coded circuits at beta=fuelOf:
tmCost bits are the fuel, queries are the lazy count, for
arbitrary Circ (not only iteElseFree/leakZeroAt classes). -/
theorem progAllBridgeSlot_tm_grounded (acode : Nat) (O : Nat → Bool)
    (c : Circ) :
    tmCost O ((progAllBridgeSlot acode).beta c) (progAll acode c) 0
      = ((progAllBridgeSlot acode).beta c,
          (evalC O (assign acode) c).2.1) :=
  (progAllBridgeSlot acode).tm_grounded O c


/-! ## 44. (loop_bridgecoding_19, Task 1) Fuel packaging for
arbitrary exact codings: uniformity hypothesis, choice
fuel, and an acode-unbounded refutation

- `UniformFuelBound coding` (named hypothesis): a bound
  B(c) working for all acodes and oracles simultaneously.
- `fuelOfC coding hU` (Classical.choose, standard trio
  axioms) + `fuelOfC_spec` + `coding_tmCost_at_fuelOfC`:
  tmCost form for arbitrary codings under the hypothesis.
- `progAll_uniformFuelBound`: progAll satisfies it with
  B = fuelOf (loop_18).
- `evalT_constNat_necessity`: constNat success implies
  k <= F and x < F (sharp threshold; loop_17's constNat_at
  is the strict sufficient form).
- `wasteCoding acode c`: progAll with a constNat-acode
  fuel-wasting prefix (discarded, trace-empty). List-exact
  for all acode/O/c (fuel max(fuelOf c, acode+2)).
- `wasteCoding_no_uniform_fuel` /
  `wasteCoding_not_uniformFuelBound`: no fuel function
  Circ -> Nat uniform over acode works for wasteCoding.
  So unconditional fuel packaging for arbitrary pointwise
  ListExactAt codings is FALSE (acode-uniformity reading);
  the named UniformFuelBound hypothesis is the exact
  extra content. (For fixed-acode codings the analogous
  O-uniformity is the named hypothesis above; progAll is
  the proved instance.) -/

/-- Necessity for constNat traced evaluation (sharp form:
success at fuel F input x forces k <= F and x < F). -/
theorem evalT_constNat_necessity : ∀ (k F x z q : Nat) (l : List Nat)
    (O : Nat → Bool),
    evalT O F (constNat k) x = some (z, q, l) →
    k ≤ F ∧ x < F ∧ z = k ∧ q = 0 ∧ l = [] := by
  intro k
  induction k with
  | zero =>
    intro F x z q l O h
    cases F with
    | zero => simp [constNat, evalT] at h
    | succ F' =>
      have hx : x ≤ F' := evalT_success_guard (F' + 1) O .zero x z q l h
      have h' : evalT O (F' + 1) OCode.zero x = some (z, q, l) := h
      simp [evalT, hx] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨by omega, by omega, rfl, rfl, rfl⟩
  | succ k ih =>
    intro F x z q l O h
    obtain ⟨u, qu, lu, v, qv, lv, hconst, hsucc, hv, hq, hl⟩ :=
      evalT_comp_append O F .succ (constNat k) x z q l h
    obtain ⟨hkF, hxF, hu, hqu, hlu⟩ := ih F x u qu lu O hconst
    have huF : u ≤ F - 1 :=
      evalT_success_guard F O OCode.succ u v qv lv hsucc
    have hsucc' : evalT O F OCode.succ u = some (u + 1, 0, []) := by
      cases F with
      | zero => omega
      | succ F'' => simp [evalT, show u ≤ F'' by omega]
    have heq := Option.some.inj (hsucc.symm.trans hsucc')
    obtain ⟨hv1, hrest⟩ := Prod.mk.injEq .. |>.mp heq
    obtain ⟨hqv, hlv⟩ := Prod.mk.injEq .. |>.mp hrest
    refine ⟨by omega, hxF, ?_, ?_, ?_⟩
    · rw [hv, hv1, hu]
    · rw [hq, hqu, hqv]
    · rw [hl, hlv, hlu]; rfl

/-- Uniform fuel bound hypothesis for a coding
(acode-indexed, as in loop_11 CodeDependsOnFlip form). -/
def UniformFuelBound (coding : Nat → Circ → OCode) : Prop :=
  ∀ c : Circ, ∃ B : Nat, ∀ (acode : Nat) (O : Nat → Bool),
    evalT O B (coding acode c) 0
      = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1,
          traceC O (assign acode) c)

/-- Choice-extracted uniform fuel for a coding satisfying
the named UniformFuelBound hypothesis. -/
noncomputable def fuelOfC (coding : Nat → Circ → OCode)
    (hU : UniformFuelBound coding) (c : Circ) : Nat :=
  Classical.choose (hU c)

/-- Spec of the choice-extracted fuel. -/
theorem fuelOfC_spec (coding : Nat → Circ → OCode)
    (hU : UniformFuelBound coding) (c : Circ) (acode : Nat)
    (O : Nat → Bool) :
    evalT O (fuelOfC coding hU c) (coding acode c) 0
      = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1,
          traceC O (assign acode) c) :=
  Classical.choose_spec (hU c) acode O

/-- tmCost form for arbitrary codings under UniformFuelBound. -/
theorem coding_tmCost_at_fuelOfC (coding : Nat → Circ → OCode)
    (hU : UniformFuelBound coding) (acode : Nat) (O : Nat → Bool)
    (c : Circ) :
    tmCost O (fuelOfC coding hU c) (coding acode c) 0
      = (fuelOfC coding hU c, (evalC O (assign acode) c).2.1) := by
  have hspec := (evalT_spec _ O _ 0 _ _ _
    (fuelOfC_spec coding hU c acode O)).1
  simp [tmCost, hspec]

/-- progAll satisfies UniformFuelBound, with bound fuelOf. -/
theorem progAll_uniformFuelBound :
    UniformFuelBound (fun acode c => progAll acode c) :=
  fun c => ⟨fuelOf c, fun acode O => progAll_evalT_at_fuelOf acode O c⟩

/-- Fuel-wasting variant of progAll: a discarded
constNat-acode prefix forces fuel > acode. -/
def wasteCoding (acode : Nat) (c : Circ) : OCode :=
  .comp (progAll acode c) (.comp .zero (constNat acode))

/-- wasteCoding is list-exact everywhere (fuel depends on acode). -/
theorem wasteCoding_listExactAt (acode : Nat) (O : Nat → Bool)
    (c : Circ) :
    ListExactAt (wasteCoding acode c) O acode c := by
  set F := max (fuelOf c) (acode + 2) with hFdef
  have hconst : evalT O F (constNat acode) 0 = some (acode, 0, []) :=
    evalT_constNat_at acode F 0 O (by omega) (by omega)
  have hzero : evalT O F OCode.zero acode = some (0, 0, []) :=
    evalT_zero_at O F acode (by omega)
  have hinner : evalT O F (.comp OCode.zero (constNat acode)) 0
      = some (0, 0, []) := by
    have h := evalT_comp_of O F OCode.zero (constNat acode) 0 acode 0 0 0
      [] [] hconst hzero
    simpa using h
  have hsub := evalT_mono_ge (fuelOf c) O (progAll acode c) 0 _ _ _
    (progAll_evalT_at_fuelOf acode O c) F (by omega)
  have hwhole := evalT_comp_of O F (progAll acode c)
    (.comp OCode.zero (constNat acode)) 0 0 _ 0 _ [] _ hinner hsub
  refine ⟨F, _, _, ?_, rfl, rfl⟩
  simpa [wasteCoding] using hwhole

/-- No acode-uniform fuel function works for wasteCoding:
at acode = Ff c + 1 the constNat prefix already exceeds
any candidate uniform fuel Ff c. -/
theorem wasteCoding_no_uniform_fuel :
    ¬ ∃ Ff : Circ → Nat, ∀ (acode : Nat) (O : Nat → Bool) (c : Circ),
      evalT O (Ff c) (wasteCoding acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
            (evalC O (assign acode) c).2.1,
            traceC O (assign acode) c) := by
  rintro ⟨Ff, hFf⟩
  have h := hFf (Ff Circ.constT + 1) (fun _ => true) Circ.constT
  have h' : evalT (fun _ => true) (Ff Circ.constT)
      (.comp (progAll (Ff Circ.constT + 1) Circ.constT)
        (.comp OCode.zero (constNat (Ff Circ.constT + 1)))) 0
      = some ((if (evalC (fun _ => true) (assign (Ff Circ.constT + 1))
            Circ.constT).1 then 1 else 0),
          (evalC (fun _ => true) (assign (Ff Circ.constT + 1))
            Circ.constT).2.1,
          traceC (fun _ => true) (assign (Ff Circ.constT + 1))
            Circ.constT) := h
  obtain ⟨u1, qu1, lu1, v1, qv1, lv1, hinner, -, -, -, -⟩ :=
    evalT_comp_append _ _ _ _ 0 _ _ _ h'
  obtain ⟨u2, qu2, lu2, v2, qv2, lv2, hconst, -, -, -, -⟩ :=
    evalT_comp_append _ _ OCode.zero (constNat (Ff Circ.constT + 1)) 0
      _ _ _ hinner
  obtain ⟨hkF, -, -, -, -⟩ := evalT_constNat_necessity _ _ 0 _ _ _
    (fun _ => true) hconst
  omega

/-- wasteCoding does not satisfy UniformFuelBound. -/
theorem wasteCoding_not_uniformFuelBound :
    ¬ UniformFuelBound (fun acode c => wasteCoding acode c) := by
  intro hU
  exact wasteCoding_no_uniform_fuel
    ⟨fuelOfC (fun acode c => wasteCoding acode c) hU,
      fun acode O c => fuelOfC_spec _ hU c acode O⟩

/-! ## 45. (loop_bridgecoding_19, Task 2) Mod-k uniformity of
the index-selective family (dial within the family)

- `indexSelGenCode k cc X Y idx`: selection by
  `idx % (k+1)`: 0 -> lazySel, 1 -> precSel,
  >=2 -> twoStageRfSel-with-choice.
- `indexSelGenCode_listExactAt_iff`: for every modulus k,
  under ExactAt + TraceListEqAt subcodes, list-exact iff
  resid 0, or (resid 1 and cond-false-or-empty-then-trace),
  or resid >= 2. Uniform in k: no break at any named k.
- `indexSelGenCode_one`: k=1 recovers loop_11 parity
  `indexSelCode` definitionally (code equality).
- `indexSelGenCode_two`: k=2 recovers loop_16
  `indexSelKCode` definitionally.
- `kWayGenCoding acode k idx : Circ -> OCode`: the
  generalized coding on all circuits; node
  characterization uniform in k. -/

/-- Generalized index-selective selector: selection by
idx % (k+1) among lazy / prec / twoStage-choice. -/
def indexSelGenCode (k : Nat) (cc X Y : OCode) (idx : Nat) : OCode :=
  if idx % (k + 1) = 0 then lazySelCode cc X Y
  else if idx % (k + 1) = 1 then precSelCode cc X Y
  else twoStageRfSel cc rfCode (choiceCode X Y)

/-- List-exactness of the generalized selector, uniform in k. -/
theorem indexSelGenCode_listExactAt_iff (k : Nat) {cc X Y : OCode}
    {O : Nat → Bool} {acode : Nat} {cond x y : Circ} {idx : Nat}
    (hc : ExactAt cc O acode cond) (hX : ExactAt X O acode x)
    (hY : ExactAt Y O acode y)
    (hccT : TraceListEqAt cc 0 O acode cond)
    (hXT : TraceListEqAt X 0 O acode x)
    (hYT : TraceListEqAt Y 0 O acode y) :
    ListExactAt (indexSelGenCode k cc X Y idx) O acode (.iteC cond x y)
      ↔ idx % (k + 1) = 0
        ∨ (idx % (k + 1) = 1
          ∧ ((evalC O (assign acode) cond).1 = false
            ∨ traceC O (assign acode) y = []))
        ∨ 2 ≤ idx % (k + 1) := by
  have hchoiceInput : ListExactInput (choiceCode X Y) O acode
      (if (evalC O (assign acode) cond).1 then 1 else 0)
      (if (evalC O (assign acode) cond).1 then x else y) := by
    by_cases hc0 : (evalC O (assign acode) cond).1 = true
    · have e1 : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
        simp [hc0]
      have e2 : (if (evalC O (assign acode) cond).1 then x else y) = x := by
        simp [hc0]
      rw [e1, e2]
      obtain ⟨F, hF⟩ := choiceCode_eval1 hX
      obtain ⟨l, hl⟩ := evalT_of_some F O _ 1 _ _ hF
      obtain ⟨hz, hq, hl'⟩ := choiceCode_at_one_traceList hX hXT F _ _ l hl
      exact ⟨F, _, _, l, hl, hz, hq, hl'⟩
    · have hc0' : (evalC O (assign acode) cond).1 = false := by
        cases h : (evalC O (assign acode) cond).1 with
        | false => rfl
        | true => exact absurd h hc0
      have e1 : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
        simp [hc0']
      have e2 : (if (evalC O (assign acode) cond).1 then x else y) = y := by
        simp [hc0']
      rw [e1, e2]
      obtain ⟨F, hF⟩ := choiceCode_eval0 hY
      obtain ⟨l, hl⟩ := evalT_of_some F O _ 0 _ _ hF
      obtain ⟨hz, hq, hl'⟩ := choiceCode_at_zero_traceList hY hYT F _ _ l hl
      exact ⟨F, _, _, l, hl, hz, hq, hl'⟩
  by_cases h0 : idx % (k + 1) = 0
  · have e : indexSelGenCode k cc X Y idx = lazySelCode cc X Y := by
      simp [indexSelGenCode, h0]
    constructor
    · intro _
      exact Or.inl h0
    · intro _
      rw [e]
      exact lazySelCode_listExactAt hc hX hY hccT hXT hYT
  · by_cases h1 : idx % (k + 1) = 1
    · have e : indexSelGenCode k cc X Y idx = precSelCode cc X Y := by
        simp [indexSelGenCode, h0, h1]
      rw [e, precSelCode_listExactAt_iff hc hX hY hccT hXT hYT]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨h1, h⟩)
      · intro h
        rcases h with h | ⟨_, h⟩ | h
        · exact absurd h h0
        · exact h
        · exact absurd h (by omega)
    · have h2 : 2 ≤ idx % (k + 1) := by omega
      have e : indexSelGenCode k cc X Y idx
          = twoStageRfSel cc rfCode (choiceCode X Y) := by
        simp [indexSelGenCode, h0, h1]
      constructor
      · intro _
        exact Or.inr (Or.inr h2)
      · intro _
        rw [e]
        exact (twoStageRfSel_listExactAt_iff hc).mpr ⟨hccT, hchoiceInput⟩

/-- Generalized coding on all circuits, uniform in k. -/
def kWayGenCoding (acode k idx : Nat) : Circ → OCode
  | .constF => constNat 0
  | .constT => constNat 1
  | .input i => constNat (if assign acode i then 1 else 0)
  | .oracleLeaf k0 => .comp .query (constNat k0)
  | .notC c => .comp notProg (kWayGenCoding acode k idx c)
  | .andC a b => .comp andProg
      (.pair (kWayGenCoding acode k idx a) (kWayGenCoding acode k idx b))
  | .orC a b => .comp orProg
      (.pair (kWayGenCoding acode k idx a) (kWayGenCoding acode k idx b))
  | .oracleOf c => .comp .query (kWayGenCoding acode k idx c)
  | .iteC cond x y => indexSelGenCode k (kWayGenCoding acode k idx cond)
      (kWayGenCoding acode k idx x) (kWayGenCoding acode k idx y) idx

/-- Node characterization of the generalized coding. -/
theorem kWayGenCoding_listExactAt_iteC (k : Nat) {acode idx : Nat}
    {O : Nat → Bool} {cond x y : Circ}
    (hc : ExactAt (kWayGenCoding acode k idx cond) O acode cond)
    (hX : ExactAt (kWayGenCoding acode k idx x) O acode x)
    (hY : ExactAt (kWayGenCoding acode k idx y) O acode y)
    (hccT : TraceListEqAt (kWayGenCoding acode k idx cond) 0 O acode cond)
    (hXT : TraceListEqAt (kWayGenCoding acode k idx x) 0 O acode x)
    (hYT : TraceListEqAt (kWayGenCoding acode k idx y) 0 O acode y) :
    ListExactAt (kWayGenCoding acode k idx (.iteC cond x y)) O acode
        (.iteC cond x y)
      ↔ idx % (k + 1) = 0
        ∨ (idx % (k + 1) = 1
          ∧ ((evalC O (assign acode) cond).1 = false
            ∨ traceC O (assign acode) y = []))
        ∨ 2 ≤ idx % (k + 1) := by
  have e : kWayGenCoding acode k idx (.iteC cond x y)
      = indexSelGenCode k (kWayGenCoding acode k idx cond)
          (kWayGenCoding acode k idx x) (kWayGenCoding acode k idx y) idx :=
    rfl
  rw [e]
  exact indexSelGenCode_listExactAt_iff k hc hX hY hccT hXT hYT

/-- k = 1 recovers the parity selector definitionally. -/
theorem indexSelGenCode_one (cc X Y : OCode) (idx : Nat) :
    indexSelGenCode 1 cc X Y idx = indexSelCode cc X Y idx := by
  by_cases h0 : idx % 2 = 0
  · simp [indexSelGenCode, indexSelCode, h0]
  · have h1 : idx % 2 = 1 := by omega
    simp [indexSelGenCode, indexSelCode, h0, h1]

/-- k = 2 recovers the loop_16 mod-3 selector definitionally. -/
theorem indexSelGenCode_two (cc X Y : OCode) (idx : Nat) :
    indexSelGenCode 2 cc X Y idx = indexSelKCode cc X Y idx := by
  by_cases h0 : idx % 3 = 0
  · simp [indexSelGenCode, indexSelKCode, h0]
  · by_cases h1 : idx % 3 = 1
    · simp [indexSelGenCode, indexSelKCode, h0, h1]
    · simp [indexSelGenCode, indexSelKCode, h0, h1]


/-! ## 46. (loop_bridgecoding_21, Phase 2) progAll injectivity:
refuted in general, exact fragment characterization

Verdict: REFUTED in general. Counterexamples (kernel):
`progAll acode (.oracleOf .constF) = progAll acode (.oracleLeaf 0)`
for every acode (both `.comp .query .zero`), and at acode 0,
`progAll 0 .constF = progAll 0 (.input 0)` (both constNat 0).
Hence no CodingInjectiveHyp instance for progAll
(TransferDecompShadow section: Function.Injective coding is
the named hypothesis; it is not inhabited by progAll).

Characterization: `injClean` (no input nodes; oracleOf only
over non-const-shaped subcodes) is the injective fragment,
and `collapseInput acode` (inputs replaced by constF/constT
per assign bit; oracleOf over constF/constT collapsed to
oracleLeaf 0/1) is a code-preserving retraction onto it:
`progAll_collapseInput`,
`collapseInput_eq_iff_injClean`, and
`progAll_injClean_injective`. Every non-clean circuit has
the distinct collapse mate with identical progAll code, so
the fragment is exact for this collapse. -/

/-- constNat is injective in the constant. -/
theorem constNat_inj {k k' : Nat} (h : constNat k = constNat k') :
    k = k' := by
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => rfl
    | succ k' => simp [constNat] at h
  | succ k ih =>
    cases k' with
    | zero => simp [constNat] at h
    | succ k' =>
      simp [constNat] at h
      exact congrArg Nat.succ (ih h)

/-- Counterexample 1: oracleOf constF collides with oracleLeaf 0
for every acode. -/
theorem progAll_oracleOf_constF_collision (acode : Nat) :
    progAll acode (Circ.oracleOf Circ.constF)
      = progAll acode (Circ.oracleLeaf 0) := rfl

/-- Counterexample 2: constF collides with input 0 at acode 0. -/
theorem progAll_constF_input_collision :
    progAll 0 Circ.constF = progAll 0 (Circ.input 0) := rfl

/-- progAll is not injective at any acode. -/
theorem progAll_not_injective (acode : Nat) :
    ¬ Function.Injective (progAll acode) := by
  intro hInj
  have h := hInj (progAll_oracleOf_constF_collision acode)
  exact (by decide : (Circ.oracleOf Circ.constF : Circ)
    ≠ Circ.oracleLeaf 0) h

/-- When progAll c is a constant code, c is const-shaped or
an input with the matching assign bit. -/
theorem progAll_eq_constNat {acode : Nat} {c : Circ} {k : Nat}
    (h : progAll acode c = constNat k) :
    (k = 0 ∧ (c = Circ.constF
      ∨ ∃ i, c = Circ.input i ∧ assign acode i = false))
    ∨ (k = 1 ∧ (c = Circ.constT
      ∨ ∃ i, c = Circ.input i ∧ assign acode i = true)) := by
  cases c with
  | constF => exact Or.inl ⟨(constNat_inj h).symm, Or.inl rfl⟩
  | constT => exact Or.inr ⟨(constNat_inj h).symm, Or.inl rfl⟩
  | input i =>
    have hk := constNat_inj h
    cases hb : assign acode i with
    | false =>
      refine Or.inl ⟨?_, Or.inr ⟨i, rfl, hb⟩⟩
      simpa [progAll, hb] using hk.symm
    | true =>
      refine Or.inr ⟨?_, Or.inr ⟨i, rfl, hb⟩⟩
      simpa [progAll, hb] using hk.symm
  | oracleLeaf k0 => cases k <;>
      simp [progAll, constNat] at h
  | notC c0 => cases k <;>
      simp [progAll, constNat, notProg] at h
  | andC a b => cases k <;>
      simp [progAll, constNat, andProg] at h
  | orC a b => cases k <;>
      simp [progAll, constNat, orProg] at h
  | oracleOf c0 => cases k <;>
      simp [progAll, constNat] at h
  | iteC cond x y => cases k <;>
      simp [progAll, constNat, lazySelCode, choiceCode, pickCode,
        yChoiceCode, notProg] at h

/-- Const-shaped circuits (constF/constT only). -/
def constShaped : Circ → Prop
  | .constF => True
  | .constT => True
  | _ => False

/-- The injective fragment: no inputs; oracleOf only over
non-const-shaped subcodes. -/
def injClean : Circ → Prop
  | .constF => True
  | .constT => True
  | .input _ => False
  | .oracleLeaf _ => True
  | .notC c => injClean c
  | .andC a b => injClean a ∧ injClean b
  | .orC a b => injClean a ∧ injClean b
  | .oracleOf c => injClean c ∧ ¬ constShaped c
  | .iteC cond x y => injClean cond ∧ injClean x ∧ injClean y

/-- Collapse inputs to consts (per assign bit) and
oracleOf-over-const to oracleLeaf; code-preserving. -/
def collapseInput (acode : Nat) : Circ → Circ
  | .constF => .constF
  | .constT => .constT
  | .input i => if assign acode i then .constT else .constF
  | .oracleLeaf k => .oracleLeaf k
  | .notC c => .notC (collapseInput acode c)
  | .andC a b => .andC (collapseInput acode a) (collapseInput acode b)
  | .orC a b => .orC (collapseInput acode a) (collapseInput acode b)
  | .oracleOf c => match collapseInput acode c with
    | .constF => .oracleLeaf 0
    | .constT => .oracleLeaf 1
    | c' => .oracleOf c'
  | .iteC cond x y => .iteC (collapseInput acode cond)
      (collapseInput acode x) (collapseInput acode y)

/-- collapseInput preserves the progAll code. -/
theorem progAll_collapseInput (acode : Nat) :
    ∀ c : Circ, progAll acode (collapseInput acode c)
      = progAll acode c := by
  intro c
  induction c with
  | constF => rfl
  | constT => rfl
  | input i => cases hb : assign acode i <;> simp [collapseInput, progAll, hb]
  | oracleLeaf k => rfl
  | notC c ih => simp [collapseInput, progAll, ih]
  | andC a b iha ihb => simp [collapseInput, progAll, iha, ihb]
  | orC a b iha ihb => simp [collapseInput, progAll, iha, ihb]
  | oracleOf c ih =>
    cases hcol : collapseInput acode c with
    | constF =>
      have e : collapseInput acode (Circ.oracleOf c) = Circ.oracleLeaf 0 := by
        simp [collapseInput, hcol]
      have hc0 : progAll acode c = constNat 0 := by
        rw [← ih, hcol]; rfl
      rw [e]; simp [progAll, hc0]
    | constT =>
      have e : collapseInput acode (Circ.oracleOf c) = Circ.oracleLeaf 1 := by
        simp [collapseInput, hcol]
      have hc1 : progAll acode c = constNat 1 := by
        rw [← ih, hcol]; rfl
      rw [e]; simp [progAll, hc1]
    | input i => simp_all [collapseInput, progAll]
    | oracleLeaf k => simp_all [collapseInput, progAll]
    | notC c0 => simp_all [collapseInput, progAll]
    | andC a0 b0 => simp_all [collapseInput, progAll]
    | orC a0 b0 => simp_all [collapseInput, progAll]
    | oracleOf c0 => simp_all [collapseInput, progAll]
    | iteC cond0 x0 y0 => simp_all [collapseInput, progAll]
  | iteC cond x y ihc ihx ihy =>
    simp [collapseInput, progAll, ihc, ihx, ihy]

/-- collapseInput at oracleOf over a non-const-shaped fixpoint. -/
theorem collapseInput_oracleOf_of_ne (acode : Nat) (c : Circ)
    (hcc : collapseInput acode c = c) (h1 : c ≠ Circ.constF)
    (h2 : c ≠ Circ.constT) :
    collapseInput acode (Circ.oracleOf c) = Circ.oracleOf c := by
  show (match collapseInput acode c with
    | Circ.constF => Circ.oracleLeaf 0
    | Circ.constT => Circ.oracleLeaf 1
    | c' => Circ.oracleOf c') = Circ.oracleOf c
  rw [hcc]
  cases c with
  | constF => exact absurd rfl h1
  | constT => exact absurd rfl h2
  | input i => rfl
  | oracleLeaf k => rfl
  | notC c0 => rfl
  | andC a0 b0 => rfl
  | orC a0 b0 => rfl
  | oracleOf c0 => rfl
  | iteC cond0 x0 y0 => rfl

/-- Clean circuits are exactly the collapse fixpoints (forward). -/
theorem collapseInput_eq_of_injClean (acode : Nat) :
    ∀ c : Circ, injClean c → collapseInput acode c = c := by
  intro c
  induction c with
  | constF => intro _; rfl
  | constT => intro _; rfl
  | input i => intro h; simp [injClean] at h
  | oracleLeaf k => intro _; rfl
  | notC c ih => intro h; simp [collapseInput, ih h]
  | andC a b iha ihb =>
    intro h; simp [collapseInput, iha h.1, ihb h.2]
  | orC a b iha ihb =>
    intro h; simp [collapseInput, iha h.1, ihb h.2]
  | oracleOf c ih =>
    intro h
    have hc1 : injClean c := h.1
    have hc2 : ¬ constShaped c := h.2
    have hcc : collapseInput acode c = c := ih hc1
    have hne1 : c ≠ Circ.constF := fun he => hc2 (by rw [he]; exact trivial)
    have hne2 : c ≠ Circ.constT := fun he => hc2 (by rw [he]; exact trivial)
    exact collapseInput_oracleOf_of_ne acode c hcc hne1 hne2
  | iteC cond x y ihc ihx ihy =>
    intro h; simp [collapseInput, ihc h.1, ihx h.2.1, ihy h.2.2]

/-- Clean circuits are exactly the collapse fixpoints (backward). -/
theorem injClean_of_collapseInput_eq (acode : Nat) :
    ∀ c : Circ, collapseInput acode c = c → injClean c := by
  intro c
  induction c with
  | constF => intro _; trivial
  | constT => intro _; trivial
  | input i =>
    intro h
    cases hb : assign acode i <;> simp [collapseInput, hb] at h
  | oracleLeaf k => intro _; trivial
  | notC c ih =>
    intro h
    simp only [collapseInput, Circ.notC.injEq] at h
    exact ih h
  | andC a b iha ihb =>
    intro h
    simp only [collapseInput, Circ.andC.injEq] at h
    exact ⟨iha h.1, ihb h.2⟩
  | orC a b iha ihb =>
    intro h
    simp only [collapseInput, Circ.orC.injEq] at h
    exact ⟨iha h.1, ihb h.2⟩
  | oracleOf c ih =>
    intro h
    have hcc : collapseInput acode c = c := by
      cases hcol : collapseInput acode c with
      | constF => simp [collapseInput, hcol] at h
      | constT => simp [collapseInput, hcol] at h
      | input i => simp [collapseInput, hcol] at h; exact h
      | oracleLeaf k => simp [collapseInput, hcol] at h; exact h
      | notC c0 => simp [collapseInput, hcol] at h; exact h
      | andC a0 b0 => simp [collapseInput, hcol] at h; exact h
      | orC a0 b0 => simp [collapseInput, hcol] at h; exact h
      | oracleOf c0 => simp [collapseInput, hcol] at h; exact h
      | iteC cond0 x0 y0 => simp [collapseInput, hcol] at h; exact h
    have hnc : ¬ constShaped c := by
      cases c with
      | constF => simp [collapseInput] at h
      | constT => simp [collapseInput] at h
      | input i => simp [constShaped]
      | oracleLeaf k => simp [constShaped]
      | notC c0 => simp [constShaped]
      | andC a0 b0 => simp [constShaped]
      | orC a0 b0 => simp [constShaped]
      | oracleOf c0 => simp [constShaped]
      | iteC cond0 x0 y0 => simp [constShaped]
    exact ⟨ih hcc, hnc⟩
  | iteC cond x y ihc ihx ihy =>
    intro h
    simp only [collapseInput, Circ.iteC.injEq] at h
    exact ⟨ihc h.1, ihx h.2.1, ihy h.2.2⟩

/-- InjClean iff fixpoint of collapseInput (exact fragment). -/
theorem collapseInput_eq_iff_injClean (acode : Nat) (c : Circ) :
    collapseInput acode c = c ↔ injClean c :=
  ⟨injClean_of_collapseInput_eq acode c,
   collapseInput_eq_of_injClean acode c⟩

/-- Every non-clean circuit has a distinct collapse mate with
the same progAll code (fragment maximality witnesses). -/
theorem not_injClean_has_collapse_mate (acode : Nat) (c : Circ)
    (h : ¬ injClean c) :
    collapseInput acode c ≠ c
    ∧ progAll acode (collapseInput acode c) = progAll acode c :=
  ⟨fun heq => h ((collapseInput_eq_iff_injClean acode c).mp heq),
   progAll_collapseInput acode c⟩

/-- progAll is injective on the injClean fragment. -/
theorem progAll_injClean_injective (acode : Nat) :
    ∀ {c1 c2 : Circ}, injClean c1 → injClean c2 →
      progAll acode c1 = progAll acode c2 → c1 = c2 := by
  intro c1
  induction c1 with
  | constF =>
    intro c2 _ hc2 h
    cases c2 <;>
      simp [progAll, notProg, andProg, orProg, lazySelCode, choiceCode,
        pickCode, yChoiceCode, constNat, injClean] at h hc2 ⊢
  | constT =>
    intro c2 _ hc2 h
    cases c2 <;>
      simp [progAll, notProg, andProg, orProg, lazySelCode, choiceCode,
        pickCode, yChoiceCode, constNat, injClean] at h hc2 ⊢
  | input i =>
    intro c2 hc1 _ _
    simp [injClean] at hc1
  | oracleLeaf k =>
    intro c2 _ hc2 h
    cases c2 with
    | constF => simp [progAll, constNat] at h
    | constT => simp [progAll, constNat] at h
    | input i => simp [injClean] at hc2
    | oracleLeaf k2 =>
      simp [progAll, constNat] at h
      exact congrArg Circ.oracleLeaf (constNat_inj h)
    | notC c => simp [progAll, notProg, constNat] at h
    | andC a b => simp [progAll, andProg, constNat] at h
    | orC a b => simp [progAll, orProg, constNat] at h
    | oracleOf c =>
      simp [progAll, constNat] at h
      obtain ⟨-, hc⟩ | ⟨-, hc⟩ := progAll_eq_constNat h.symm
      · have hc2' : injClean c ∧ ¬ constShaped c := hc2
        rcases hc with rfl | ⟨i, rfl, _⟩
        · simp [constShaped] at hc2'
        · simp [injClean] at hc2'
      · have hc2' : injClean c ∧ ¬ constShaped c := hc2
        rcases hc with rfl | ⟨i, rfl, _⟩
        · simp [constShaped] at hc2'
        · simp [injClean] at hc2'
    | iteC cond x y =>
      simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
  | notC c ih =>
    intro c2 hc1 hc2 h
    cases c2 with
    | constF => simp [progAll, notProg, constNat] at h
    | constT => simp [progAll, notProg, constNat] at h
    | input i => simp [injClean] at hc2
    | oracleLeaf k => simp [progAll, notProg, constNat] at h
    | notC c2 =>
      have hc1' : injClean c := hc1
      have hc2' : injClean c2 := hc2
      simp [progAll, notProg, constNat] at h
      exact congrArg Circ.notC (ih hc1' hc2' h)
    | andC a b => simp [progAll, notProg, andProg] at h
    | orC a b => simp [progAll, notProg, orProg] at h
    | oracleOf c2 => simp [progAll, notProg, constNat] at h
    | iteC cond x y =>
      simp [progAll, notProg, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
  | andC a b iha ihb =>
    intro c2 hc1 hc2 h
    cases c2 with
    | constF => simp [progAll, andProg, constNat] at h
    | constT => simp [progAll, andProg, constNat] at h
    | input i => simp [injClean] at hc2
    | oracleLeaf k => simp [progAll, andProg, constNat] at h
    | notC c => simp [progAll, andProg, notProg] at h
    | andC a2 b2 =>
      have hc1' : injClean a ∧ injClean b := hc1
      have hc2' : injClean a2 ∧ injClean b2 := hc2
      simp [progAll, andProg, constNat] at h
      rw [iha hc1'.1 hc2'.1 h.1, ihb hc1'.2 hc2'.2 h.2]
    | orC a2 b2 => simp [progAll, andProg, orProg] at h
    | oracleOf c2 => simp [progAll, andProg, constNat] at h
    | iteC cond x y =>
      simp [progAll, andProg, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
  | orC a b iha ihb =>
    intro c2 hc1 hc2 h
    cases c2 with
    | constF => simp [progAll, orProg, constNat] at h
    | constT => simp [progAll, orProg, constNat] at h
    | input i => simp [injClean] at hc2
    | oracleLeaf k => simp [progAll, orProg, constNat] at h
    | notC c => simp [progAll, orProg, notProg] at h
    | andC a2 b2 => simp [progAll, orProg, andProg] at h
    | orC a2 b2 =>
      have hc1' : injClean a ∧ injClean b := hc1
      have hc2' : injClean a2 ∧ injClean b2 := hc2
      simp [progAll, orProg, constNat] at h
      rw [iha hc1'.1 hc2'.1 h.1, ihb hc1'.2 hc2'.2 h.2]
    | oracleOf c2 => simp [progAll, orProg, constNat] at h
    | iteC cond x y =>
      simp [progAll, orProg, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
  | oracleOf c ih =>
    intro c2 hc1 hc2 h
    cases c2 with
    | constF => simp [progAll, constNat] at h
    | constT => simp [progAll, constNat] at h
    | input i => simp [injClean] at hc2
    | oracleLeaf k =>
      simp [progAll, constNat] at h
      obtain ⟨-, hc⟩ | ⟨-, hc⟩ := progAll_eq_constNat h
      · have hc1' : injClean c ∧ ¬ constShaped c := hc1
        rcases hc with rfl | ⟨i, rfl, _⟩
        · simp [constShaped] at hc1'
        · simp [injClean] at hc1'
      · have hc1' : injClean c ∧ ¬ constShaped c := hc1
        rcases hc with rfl | ⟨i, rfl, _⟩
        · simp [constShaped] at hc1'
        · simp [injClean] at hc1'
    | notC c2 => simp [progAll, notProg, constNat] at h
    | andC a b => simp [progAll, andProg, constNat] at h
    | orC a b => simp [progAll, orProg, constNat] at h
    | oracleOf c2 =>
      have hc1' : injClean c ∧ ¬ constShaped c := hc1
      have hc2' : injClean c2 ∧ ¬ constShaped c2 := hc2
      have hc1c : injClean c := hc1'.1
      have hc2c : injClean c2 := hc2'.1
      simp [progAll, constNat] at h
      exact congrArg Circ.oracleOf (ih hc1c hc2c h)
    | iteC cond x y =>
      simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
  | iteC cond x y ihc ihx ihy =>
    intro c2 hc1 hc2 h
    cases c2 with
    | constF => simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
    | constT => simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
    | input i => simp [injClean] at hc2
    | oracleLeaf k => simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
    | notC c => simp [progAll, lazySelCode, choiceCode, pickCode,
        yChoiceCode, notProg, constNat] at h
    | andC a b => simp [progAll, lazySelCode, choiceCode, pickCode,
        yChoiceCode, andProg, constNat] at h
    | orC a b => simp [progAll, lazySelCode, choiceCode, pickCode,
        yChoiceCode, orProg, constNat] at h
    | oracleOf c2 => simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode, notProg, constNat] at h
    | iteC cond2 x2 y2 =>
      have hc1' : injClean cond ∧ injClean x ∧ injClean y := hc1
      have hc2' : injClean cond2 ∧ injClean x2 ∧ injClean y2 := hc2
      simp [progAll, lazySelCode, choiceCode, pickCode, yChoiceCode,
        notProg] at h
      have hx : progAll acode x = progAll acode x2 := h.1.1
      have hy : progAll acode y = progAll acode y2 := h.1.2
      have hcc : progAll acode cond = progAll acode cond2 := h.2
      have e1 : cond = cond2 := ihc hc1'.1 hc2'.1 hcc
      have e2 : x = x2 := ihx hc1'.2.1 hc2'.2.1 hx
      have e3 : y = y2 := ihy hc1'.2.2 hc2'.2.2 hy
      exact ((congrArg (fun t => Circ.iteC t x y) e1).trans
        (congrArg (fun t => Circ.iteC cond2 t y) e2)).trans
        (congrArg (Circ.iteC cond2 x2) e3)

/-- Fragment form of CodingInjectiveHyp.injective for progAll:
the coding restricted to injClean circuits is injective. -/
theorem progAll_injClean_subtype_injective (acode : Nat) :
    Function.Injective
      (fun c : {c : Circ // injClean c} => progAll acode c.1) := by
  intro c1 c2 h
  exact Subtype.ext (progAll_injClean_injective acode c1.2 c2.2 h)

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
#print axioms OEvalnQ_mono
#print axioms constNat_eval
#print axioms notProg_eval
#print axioms andProg_eval
#print axioms orProg_eval
#print axioms prog_correct_iteFree
#print axioms prog_tmCost_iteFree
#print axioms prog_oracleLeaf2_beta_gap
#print axioms fuel1_eval
#print axioms no_evalPreserving_at_betaCons
#print axioms progL_correct
#print axioms lazyQ_eq_of_iteElseFree
#print axioms progL_tmCost_exact
#print axioms progL_leak_at_leakCirc
#print axioms prog_ne_rfind
#print axioms encodeProg_not_surjective
#print axioms encodeProg_no_retraction
#print axioms encode_decode_on_image
#print axioms lazyQ_eq_evalC_add_leak
#print axioms leakQ_eq_zero_iff
#print axioms leakQ_eq_zero_of_iteElseFree
#print axioms progL_exact_iff_leakZeroAt
#print axioms leakQ_zero_not_imp_iteElseFree
#print axioms prog_head
#print axioms encodeProg_decode_on_image
#print axioms routedSel_exact_iff_at
#print axioms routedSel_route_independent
#print axioms precSelProgL_eval00
#print axioms precSelProgL_eval11
#print axioms twoStageFull_exact_iff_leakZeroAt
#print axioms queries_zero_independent
#print axioms precSelGen_factor_then
#print axioms precSelGen_exact_imp
#print axioms precSelGen_exact_imp_strong
#print axioms precSelGen_not_exactAt_leakCirc
#print axioms precSelGen_not_exactAt_dupLeaf
#print axioms twoStageRfSel_exact_iff_at
#print axioms twoStageRfSel_exact_both
#print axioms precStage2_exact_imp
#print axioms precStage2_exact_imp_strong
#print axioms condExec_eval_true
#print axioms condExec_eval_false
#print axioms condRoute_counterexample
#print axioms queries_zero_independent
#print axioms precSelGen_factor_then
#print axioms precSelGen_exact_imp
#print axioms precSelGen_exact_imp_strong
#print axioms precSelGen_not_exactAt_leakCirc
#print axioms precSelGen_not_exactAt_dupLeaf
#print axioms OEvalnQ_rfind_first
#print axioms constNat_eval_at
#print axioms rfCode_eval00
#print axioms rfCode_eval10
#print axioms rfCode_eval11
#print axioms rfind_rfCode_eval
#print axioms fIdxCode_eval
#print axioms rfindSelLeaf_exactAt
#print axioms evalC_eq_of_agreeIdx
#print axioms lazyQ_eq_of_agreeIdx
#print axioms leakQ_eq_of_agreeIdx
#print axioms evalC_trace_eq_of_agreeTrace
#print axioms OEvalnQ_comp_inv
#print axioms OEvalnQ_pair_inv
#print axioms OEvalnQ_zero_inv
#print axioms OEvalnQ_prec_zero_inv
#print axioms OEvalnQ_prec_one_inv
#print axioms precSel_exact_imp
#print axioms eagerSel_exact_imp
#print axioms progL_iteC_eq_precSel
#print axioms progL_leaf_exactAt
#print axioms precSel_not_exactAt_leakCirc
#print axioms leakQ_pos_iteC_iff
#print axioms leakQ_pos_of_then_branch_query
#print axioms exists_leakQ_pos_iteC_of_then
#print axioms precLeakFamily_leakQ
#print axioms exists_mem_allFuncs_agree
#print axioms leakPossibleDec_eq_true_iff
#print axioms exists_leakQ_pos_iff_canLeak
#print axioms leakPossibleDec_eq_true_iff_canLeak
#print axioms unreachableElseCirc_leakQ_zero
#print axioms unreachableElseCirc_leakPossibleDec
#print axioms unreachableElseCirc_not_canLeak
#print axioms precLeakFamily_leakPossibleDec
#print axioms canLeak_iteC_of_then_query
#print axioms evalT_success_guard
#print axioms evalT_zero_at
#print axioms evalT_id_at
#print axioms evalT_notProg_at
#print axioms evalT_triple_of_exact
#print axioms evalT_query_at
#print axioms routedGen2_countExact_not_listExact
#print axioms stage2Vanish_of_traceSub
#print axioms traceSub_of_stage2Vanish_sensitive
#print axioms stage2Vanish_iff_traceSub_of_sensitive
#print axioms traceSub_not_imp_from_stage2Vanish
#print axioms stage2Vanish_iff_traceUnionJoint
#print axioms traceSub_of_traceUnionJoint_sensitive
#print axioms orStage2_naiveUnion_not_vanish
#print axioms redundantStage2_not_circuitUnion
#print axioms redundantStage2_traceUnionJoint
#print axioms twoStageRfSel_listExactAt_iff
#print axioms listExact_classification
#print axioms circuitRedundantIdx_decidable
#print axioms not_mem_oracleIdx_imp_circuitRedundant
#print axioms circuitRedundantIdx_dead_mem
#print axioms xorPairCode_evalT
#print axioms xorPairCode_joint_not_individual
#print axioms listExactAt_iff_evalT
#print axioms indexSelKCode_listExactAt_iff
#print axioms kWayCoding_listExactAt_iteC
#print axioms indexSelKCode_four_ne_parity
#print axioms traceListEqAt_of_listExactAt
#print axioms progAll_listExactAt
#print axioms progAll_exactAt
#print axioms fuelOf_pos
#print axioms yChoiceCode_eval1_at
#print axioms choiceCode_eval1_at
#print axioms yChoiceCode_eval0_at
#print axioms choiceCode_eval0_at
#print axioms progAll_evalT_at_fuelOf
#print axioms progAll_tmCost_at_fuelOf
#print axioms progAllBridgeSlot_beta
#print axioms progAllBridgeSlot_tm_grounded
#print axioms evalT_constNat_necessity
#print axioms fuelOfC_spec
#print axioms coding_tmCost_at_fuelOfC
#print axioms progAll_uniformFuelBound
#print axioms wasteCoding_listExactAt
#print axioms wasteCoding_no_uniform_fuel
#print axioms wasteCoding_not_uniformFuelBound
#print axioms indexSelGenCode_listExactAt_iff
#print axioms kWayGenCoding_listExactAt_iteC
#print axioms indexSelGenCode_one
#print axioms indexSelGenCode_two
#print axioms constNat_inj
#print axioms progAll_oracleOf_constF_collision
#print axioms progAll_constF_input_collision
#print axioms progAll_not_injective
#print axioms progAll_eq_constNat
#print axioms progAll_collapseInput
#print axioms collapseInput_oracleOf_of_ne
#print axioms collapseInput_eq_of_injClean
#print axioms injClean_of_collapseInput_eq
#print axioms collapseInput_eq_iff_injClean
#print axioms not_injClean_has_collapse_mate
#print axioms progAll_injClean_injective
#print axioms progAll_injClean_subtype_injective

end BridgeCodingShadow
