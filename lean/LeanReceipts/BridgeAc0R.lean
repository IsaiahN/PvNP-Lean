import LeanReceipts.Statement
import LeanReceipts.Bridge
import LeanReceipts.BridgeAc0
import LeanReceipts.Rung2
import LeanReceipts.Rung5
import Mathlib.Tactic

/-!
# B6 / BR3-b — THE AC0/S2 RUNG'S TRANSPORT, RE-PRICED: the richer middle layer

The third bridge rung's second session (per the BR3-b task): the Route-A
flattening, now over the RICHER middle layer — the honest resolution of
BR3-a's named REMAINDER R2 (the richer middle layer: middle gates as
ARBITRARY Boolean functions of a bounded wire-support, OR-AND-OR). BR3-a's
priced receipt (`ResistsC A3set 2`) is FALSE; this session's transport
consumes the BANKED S0 receipts instead (Rung2's `receipt_rung2` at A5, and
Rung5's `receipt_rung5` at Cert5), and it needs the richer encoding first.

§1. THE RICH ENCODING. `MidRich` is a support-w middle gate as its TRUTH
TABLE: the gate chooses a list `wires` of distinct wire indices (the
DISTINCTNESS is built into the data — the support is a set of wires in a
fixed order; see REMAINDER RR1) and a table `tt : List Bool` of length
`2 ^ wires.length`; the gate evaluates on an input `a` by reading
`a`'s bits on `wires` (MSB-first over the list order), assembling them into
the row index `patIdx wires a`, and returning `tt.getD (patIdx wires a)
false`. `Ac0Rich` is the top layer: an OR over `MidRich` gates (the same
shape as `Ac0Circ3`, with rich middles). `richSize` is the gate count; the
bottom literal gates are free exactly as in `Ac0Circ3`'s `ac0Size` pricing.
`richSupportW c w` = every gate's `|wires| ≤ w`; `richWidth n c` = every
gate reads only wires `< n` (the full-width fragment — the flattening's
correctness NEEDS the wires' completeness: a gate reading a wire ≥ n would
have its pin lost in the width-n term, and the row-exactness breaks; the
width condition is an explicit side condition, named and not hidden).

§2. THE EXACT FLATTENING. `flattenRich n c` turns each rich middle gate
with support `wires` into its 2^|wires|-term truth-table DNF — one
FULL-WIDTH term (over the circuit's width n) per TRUE row of the gate's
table: the literals pin the gate's wires to the row's bits (`pinWire`:
wire `i` in the support gets `bitLit (rowBit k r (posLoc wires i))`, the
literal accepting exactly row `r`'s bit at `i`'s position; every wire
outside the support is untouched, `Lit.any`), and the top's OR is the
concatenation (`List.flatMap`). Proven: `flattenRich_eval` — the eval
identity `evalRich c a = dnfVal (flattenRich n c) a` on width-n inputs
(the OR fires iff some gate fires iff some flattened row-term fires; the
row-exactness is `patIdx_bit` + `patIdx_eq_of_bits`, the wire-completeness
congruence, restated inline — Block5e's `termSat_congr` shape) — and
`flattenRich_length_le`: `(flattenRich n c).length ≤ richSize c * 2 ^ w`
under `richSupportW c w` (the s·2^w price: gate count times 2^w).

§3. THE TRANSPORT. `ResistsRich cert s w n` = every rich circuit with
`richSize = s`, `richSupportW ≤ w` and `richWidth n` errs on SOME
certificate point. `resistsRich_of_resistsC`: it follows from
`B5C.ResistsC cert (s * 2^w)` — the exact form from Block5c (`∀ terms,
terms.length = s → ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a`) — because a
correct-on-cert rich circuit would flatten to a correct ≤ s·2^w-term DNF,
padded with Bridge's off-width inert junk (`junkTerm n`, length ≠ n at
every n, inert at width n via `dnfVal_eq_live`) to EXACTLY s·2^w terms,
contradicting the resistance clause.

§4. THE CONSUMPTION OVER THE BANKED RECEIPTS. The receipts consumed are
the S0 receipts at their EXACT-fan-in forms, normalized to `B5C.ResistsC`
by `resistsC_of_resistsFullwidth` (the live/junk padding, Bridge's
`resistsC_of_resistsCirc` shape): `receipt_rung2` gives `ResistsC A5 2`,
so `A5` resists every support-w rich circuit with `s · 2^w ≤ 2` — the
arithmetic: `(s, w) = (1, 1)` (the 1-gate support-1 class: identity,
negation, and the two constants as ONE rich middle gate each) and
`(2, 0)` (two constant gates). `receipt_rung5` gives `ResistsC Cert5 5`,
so `Cert5` resists every support-w rich circuit with `s · 2^w ≤ 5` —
notably `(s, w) = (1, 2)`: the 1-gate SUPPORT-2 class (each of the 16
Boolean functions of two wires as ONE middle gate — the XOR shape BR3-a's
R2 named) is resisted at richSize 1, which NO Ac0Circ3 statement could
price (an XOR is not an AND over literal lists). `resistsC_monotone_down`
supplies the ≤-direction (resisting s implies resisting s' ≤ s, by
duplicating a member term). `A3set k` (the ∀k width-free receipt) covers
`(s, w) = (1, 0)` at every width k+4.

SCOPE: BR3-b banks the rich encoding, the flattening (the eval identity +
the s·2^w bound), the transport, and the consumption instances above.
Every definition is a FILTER on the receipts, never a claim about SAT or
circuits. There is NO P = NP claim and NO P != NP claim of any kind here
or downstream. Remainders are named in §6 (RR1–RR3).
-/

set_option maxHeartbeats 100000000

instance : Inhabited Lit := ⟨Lit.zero⟩

/-! ### 0. The bit-level helpers: the total reader `atIdx`, the support
positions, the row bits, the pattern index -/

/-- The `j`-th element of `l`, `default` past the end — TOTAL, no proof
obligations (this file avoids `List.getElem`'s bound proofs entirely). -/
def atIdx [Inhabited α] : List α → Nat → α
  | [], _ => default
  | a :: _, 0 => a
  | _ :: as, j + 1 => atIdx as j

theorem atIdx_zero [Inhabited α] (a : α) (as : List α) : atIdx (a :: as) 0 = a := rfl

theorem atIdx_succ [Inhabited α] (a : α) (as : List α) (j : Nat) :
    atIdx (a :: as) (j + 1) = atIdx as j := rfl

/-- The in-bounds reader lands in the list. -/
theorem atIdx_mem [Inhabited α] : ∀ (l : List α) (j : Nat), j < l.length →
    atIdx l j ∈ l := by
  intro l
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    cases j with
    | zero => simp [atIdx_zero]
    | succ j' =>
      rw [List.mem_cons]
      exact Or.inr (ih j' (by simp only [List.length_cons] at hj; omega))

/-- The reader through a map. -/
theorem atIdx_map [Inhabited α] [Inhabited β] (f : α → β) : ∀ (l : List α) (j : Nat),
    j < l.length → atIdx (l.map f) j = f (atIdx l j) := by
  intro l
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    cases j with
    | zero => rfl
    | succ j' =>
      show atIdx (xs.map f) j' = f (atIdx xs j')
      exact ih j' (by simp only [List.length_cons] at hj; omega)

/-- The reader into an append, left half. -/
theorem atIdx_append [Inhabited β] : ∀ (xs ys : List β) (j : Nat), j < xs.length →
    atIdx (xs ++ ys) j = atIdx xs j := by
  intro xs
  induction xs with
  | nil => intro ys j hj; simp at hj
  | cons x xs ih =>
    intro ys j hj
    cases j with
    | zero => rfl
    | succ j' =>
      show atIdx (xs ++ ys) j' = atIdx xs j'
      exact ih ys j' (by simp only [List.length_cons] at hj; omega)

/-- The reader into an append, right half. -/
theorem atIdx_append_right [Inhabited β] : ∀ (xs ys : List β) (j : Nat),
    xs.length ≤ j → atIdx (xs ++ ys) j = atIdx ys (j - xs.length) := by
  intro xs
  induction xs with
  | nil => intro ys j _; rfl
  | cons x xs ih =>
    intro ys j hj
    cases j with
    | zero => simp at hj
    | succ j' =>
      have hsub : j' + 1 - (x :: xs).length = j' - xs.length := by
        simp only [List.length_cons]
        omega
      rw [hsub]
      exact ih ys j' (by simp only [List.length_cons] at hj; omega)

/-- The reader into `List.range`. -/
theorem atIdx_range (n j : Nat) (hj : j < n) : atIdx (List.range n) j = j := by
  induction n with
  | zero => simp at hj
  | succ m ih =>
    rw [List.range_succ]
    rcases Nat.lt_or_ge j m with hlt | hge
    · rw [atIdx_append (List.range m) [m] j
        (by rw [List.length_range]; exact hlt), ih hlt]
    · have hjm : j = m := by omega
      have hlr : (List.range m).length = m := by rw [List.length_range]
      rw [atIdx_append_right (List.range m) [m] j (by rw [hlr]; omega),
        hjm, hlr, Nat.sub_self, atIdx_zero]

/-- The LOCAL position of the first occurrence of `i` in `ws` (`0` past the
end — junk, guarded by membership at every use). -/
def posLoc : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, i => if w = i then 0 else posLoc ws i + 1

theorem posLoc_cons_self (w : Nat) (ws : List Nat) : posLoc (w :: ws) w = 0 := by
  show (if w = w then 0 else posLoc ws w + 1) = 0
  rw [if_pos rfl]

theorem posLoc_cons_ne (w : Nat) (ws : List Nat) (i : Nat) (h : w ≠ i) :
    posLoc (w :: ws) i = posLoc ws i + 1 := by
  show (if w = i then 0 else posLoc ws i + 1) = posLoc ws i + 1
  rw [if_neg h]

/-- The first local position is in bounds when `i` occurs. -/
@[simp] theorem posLoc_lt : ∀ (ws : List Nat) (i : Nat) (h : i ∈ ws),
    posLoc ws i < ws.length := by
  intro ws
  induction ws with
  | nil => intro i h; simp at h
  | cons w ws' ih =>
    intro i h
    show (if w = i then 0 else posLoc ws' i + 1) < (w :: ws').length
    by_cases hb : w = i
    · rw [if_pos hb]; simp
    · rw [if_neg hb]
      have hi' : i ∈ ws' := by
        rw [List.mem_cons] at h
        rcases h with he | h'
        · exact absurd he.symm hb
        · exact h'
      have hbound := ih i hi'
      simp only [List.length_cons]
      omega

/-- With DISTINCT wires, the position of the `j`-th wire is `j` itself —
the wires-completeness bookkeeping the flattening's soundness consumes. -/
theorem posLoc_nth : ∀ (ws : List Nat) (j : Nat) (hj : j < ws.length), ws.Nodup →
    posLoc ws (atIdx ws j) = j := by
  intro ws
  induction ws with
  | nil => intro j hj _; simp at hj
  | cons w ws' ih =>
    intro j hj hnod
    obtain ⟨hnot, hnod'⟩ := List.nodup_cons.mp hnod
    cases j with
    | zero =>
      have hw : atIdx (w :: ws') 0 = w := rfl
      rw [hw, posLoc_cons_self]
    | succ l =>
      have hl : l < ws'.length := by
        simp only [List.length_cons] at hj
        omega
      have hwne : w ≠ atIdx ws' l := by
        intro heq
        have hwmem : w ∈ ws' := by rw [heq]; exact atIdx_mem ws' l hl
        exact hnot hwmem
      show posLoc (w :: ws') (atIdx ws' l) = l + 1
      simp only [posLoc]
      rw [if_neg hwne, ih l hl hnod']

/-- The bit row `r` carries at MSB-first position `j` (over a `k`-wire
support): the `(k - 1 - j)`-th binary digit of `r`. -/
def rowBit (k r j : Nat) : Bool := decide ((r / 2 ^ (k - 1 - j)) % 2 = 1)

/-- The division reshuffle: `(b · 2^k + r) / 2^m = b · 2^(k-m) + r / 2^m`
for `r < 2^k`, `m ≤ k`. -/
theorem div_add_pow (b r m k : Nat) (hr : r < 2 ^ k) (hm : m ≤ k) :
    (b * 2 ^ k + r) / 2 ^ m = b * 2 ^ (k - m) + r / 2 ^ m := by
  have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hm]
  have hmod : r % 2 ^ m < 2 ^ m := Nat.mod_lt r h2m
  have hdm : 2 ^ m * (r / 2 ^ m) + r % 2 ^ m = r := Nat.div_add_mod r (2 ^ m)
  have hnum : (r / 2 ^ m) * 2 ^ m + r % 2 ^ m = r := by
    rw [Nat.mul_comm (r / 2 ^ m) (2 ^ m)]
    exact hdm
  have h1 : b * 2 ^ k + r = (b * 2 ^ (k - m) + r / 2 ^ m) * 2 ^ m + r % 2 ^ m := by
    have e1 : b * 2 ^ k + r = b * (2 ^ m * 2 ^ (k - m)) + r := by rw [hpow]
    have e2 : b * (2 ^ m * 2 ^ (k - m)) + r
        = b * (2 ^ m * 2 ^ (k - m)) + ((r / 2 ^ m) * 2 ^ m + r % 2 ^ m) := by
      rw [hnum]
    have e3 : b * (2 ^ m * 2 ^ (k - m)) + ((r / 2 ^ m) * 2 ^ m + r % 2 ^ m)
        = (b * 2 ^ (k - m) + r / 2 ^ m) * 2 ^ m + r % 2 ^ m := by ring
    rw [e1, e2, e3]
  rw [h1, Nat.add_comm ((b * 2 ^ (k - m) + r / 2 ^ m) * 2 ^ m) (r % 2 ^ m),
    Nat.add_mul_div_right _ _ h2m, Nat.div_eq_of_lt hmod, Nat.zero_add]

/-- The pattern index: the input's bits on `ws` (MSB-first over the list
order) read as a binary number — the truth-table row the gate consults. -/
def patIdx : List Nat → List Bool → Nat
  | [], _ => 0
  | w :: ws, a => (if a.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws a

/-- The pattern index is a valid row. -/
theorem patIdx_lt : ∀ (ws : List Nat) (a : List Bool), patIdx ws a < 2 ^ ws.length := by
  intro ws
  induction ws with
  | nil => intro a; simp [patIdx]
  | cons w ws' ih =>
    intro a
    have hb : (if a.getD w false then 1 else 0) * 2 ^ ws'.length ≤ 2 ^ ws'.length := by
      split <;> simp
    show (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a
        < 2 ^ (ws'.length + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    calc (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a
        ≤ 2 ^ ws'.length + patIdx ws' a := Nat.add_le_add_right hb (patIdx ws' a)
      _ < 2 ^ ws'.length + 2 ^ ws'.length := Nat.add_lt_add_left (ih a) _

/-- THE ROW-EXACTNESS, forward: the pattern index's `j`-th bit IS the
input's bit on wire `ws[j]`. -/
theorem patIdx_bit : ∀ (ws : List Nat) (a : List Bool) (j : Nat) (hj : j < ws.length),
    (patIdx ws a / 2 ^ (ws.length - 1 - j)) % 2
      = (if a.getD (atIdx ws j) false then 1 else 0) := by
  intro ws
  induction ws with
  | nil => intro a j hj; simp at hj
  | cons w ws' ih =>
    intro a j hj
    have hr' : patIdx ws' a < 2 ^ ws'.length := patIdx_lt ws' a
    cases j with
    | zero =>
      show (((if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a)
        / 2 ^ ws'.length) % 2 = (if a.getD w false then 1 else 0)
      have hb : ((if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a)
          / 2 ^ ws'.length = (if a.getD w false then 1 else 0) := by
        have h2m : 0 < 2 ^ ws'.length := Nat.two_pow_pos ws'.length
        rw [Nat.add_comm ((if a.getD w false then 1 else 0) * 2 ^ ws'.length)
            (patIdx ws' a),
          Nat.add_mul_div_right _ _ h2m, Nat.div_eq_of_lt hr', Nat.zero_add]
      rw [hb]
      cases hb2 : a.getD w false <;> simp [hb2]
    | succ l =>
      have hl : l < ws'.length := by
        simp only [List.length_cons] at hj
        omega
      rw [show (w :: ws').length = ws'.length + 1 from rfl,
        show ws'.length + 1 - 1 - (l + 1) = ws'.length - 1 - l from by omega,
        atIdx_succ,
        show patIdx (w :: ws') a
          = (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a from rfl]
      have hml : ws'.length - 1 - l ≤ ws'.length := by omega
      have hdv : ((if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a)
          / 2 ^ (ws'.length - 1 - l)
          = patIdx ws' a / 2 ^ (ws'.length - 1 - l)
            + (if a.getD w false then 1 else 0) * 2 ^ (l + 1) := by
        rw [div_add_pow _ _ _ _ hr' hml,
          show ws'.length - (ws'.length - 1 - l) = l + 1 from by omega,
          Nat.add_comm (patIdx ws' a / 2 ^ (ws'.length - 1 - l))
            ((if a.getD w false then 1 else 0) * 2 ^ (l + 1))]
      have hpow : (if a.getD w false then 1 else 0) * 2 ^ (l + 1)
          = (if a.getD w false then 1 else 0) * 2 ^ l * 2 := by
        rw [Nat.pow_succ]; ring
      rw [hdv, hpow, Nat.add_mul_mod_self_right]
      exact ih a l hl

/-- THE ROW-EXACTNESS, consumed: the row bit at the `posLoc` position of
wire `j` IS `a`'s bit on wire `j`. -/
theorem rowBit_patIdx (ws : List Nat) (a : List Bool) (j : Nat) (hj : j ∈ ws) :
    rowBit ws.length (patIdx ws a) (posLoc ws j) = a.getD j false := by
  induction ws with
  | nil => simp at hj
  | cons w ws' ih =>
    by_cases hb : w = j
    · have hp : posLoc (w :: ws') j = 0 := by
        rw [hb]
        exact posLoc_cons_self j ws'
      show rowBit (w :: ws').length (patIdx (w :: ws') a) (posLoc (w :: ws') j)
          = a.getD j false
      rw [hp]
      unfold rowBit
      have h0 := patIdx_bit (w :: ws') a 0 (by simp)
      rw [show atIdx (w :: ws') 0 = w from rfl] at h0
      rw [← hb, h0]
      cases hb2 : a.getD w false <;> simp [hb2]
    · have hj' : j ∈ ws' := by
        rw [List.mem_cons] at hj
        rcases hj with he | h'
        · exact absurd he.symm hb
        · exact h'
      have hlt : posLoc ws' j < ws'.length := posLoc_lt ws' j hj'
      have hp := posLoc_cons_ne w ws' j hb
      show rowBit (w :: ws').length (patIdx (w :: ws') a) (posLoc (w :: ws') j)
          = a.getD j false
      rw [hp]
      unfold rowBit
      rw [show (w :: ws').length = ws'.length + 1 from rfl,
        show ws'.length + 1 - 1 - (posLoc ws' j + 1)
          = ws'.length - 1 - posLoc ws' j from by omega,
        show patIdx (w :: ws') a
          = (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a from rfl]
      have h1 := patIdx_bit ws' a (posLoc ws' j) hlt
      have hdv := div_add_pow (if a.getD w false then 1 else 0) (patIdx ws' a)
        (ws'.length - 1 - posLoc ws' j) ws'.length (patIdx_lt ws' a)
        (by omega)
      have hdv' : ((if a.getD w false then 1 else 0) * 2 ^ ws'.length
            + patIdx ws' a) / 2 ^ (ws'.length - 1 - posLoc ws' j)
          = patIdx ws' a / 2 ^ (ws'.length - 1 - posLoc ws' j)
            + (if a.getD w false then 1 else 0) * 2 ^ (posLoc ws' j + 1) := by
        rw [hdv,
          show ws'.length - (ws'.length - 1 - posLoc ws' j) = posLoc ws' j + 1
            from by omega,
          Nat.add_comm (patIdx ws' a / 2 ^ (ws'.length - 1 - posLoc ws' j))
            ((if a.getD w false then 1 else 0) * 2 ^ (posLoc ws' j + 1))]
      have hpow : (if a.getD w false then 1 else 0) * 2 ^ (posLoc ws' j + 1)
          = (if a.getD w false then 1 else 0) * 2 ^ (posLoc ws' j) * 2 := by
        rw [Nat.pow_succ]; ring
      rw [hdv', hpow, Nat.add_mul_mod_self_right, h1]
      have ih' := ih hj'
      unfold rowBit at ih'
      rw [← ih', h1]

/-- The mod/div shuffle: modding by `2^K` then dividing by `2^m` leaves the
bit at `m` intact, for `m < K`. -/
theorem mod_div_shuffle (r m K : Nat) (hm : m < K) :
    ((r % 2 ^ K) / 2 ^ m) % 2 = (r / 2 ^ m) % 2 := by
  have hK : 0 < 2 ^ K := Nat.two_pow_pos K
  have hmK : m ≤ K := by omega
  have hrK : r % 2 ^ K < 2 ^ K := Nat.mod_lt r hK
  have hdm : 2 ^ K * (r / 2 ^ K) + r % 2 ^ K = r := Nat.div_add_mod r (2 ^ K)
  have hnum : (r / 2 ^ K) * 2 ^ K + r % 2 ^ K = r := by
    rw [Nat.mul_comm (r / 2 ^ K) (2 ^ K)]
    exact hdm
  have hgoal : r / 2 ^ m = (r / 2 ^ K) * 2 ^ (K - m) + (r % 2 ^ K) / 2 ^ m := by
    have hstep := div_add_pow (r / 2 ^ K) (r % 2 ^ K) m K hrK hmK
    rw [hnum] at hstep
    exact hstep
  have hKm : 1 ≤ K - m := by omega
  have hpow2 : 2 ^ (K - m) = 2 ^ (K - m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hKm]
    rw [Nat.pow_succ]
  have hpow3 : (r / 2 ^ K) * 2 ^ (K - m) = (r / 2 ^ K * 2 ^ (K - m - 1)) * 2 := by
    rw [hpow2]; ring
  rw [hgoal, hpow3,
    Nat.add_comm (r / 2 ^ K * 2 ^ (K - m - 1) * 2) (r % 2 ^ K / 2 ^ m),
    Nat.add_mul_mod_self_right]

/-- THE ROW-EXACTNESS, backward: a row `r < 2^k` whose every position bit
agrees with the input's wire bits IS the pattern index. -/
theorem patIdx_eq_of_bits : ∀ (ws : List Nat) (a : List Bool) (r : Nat),
    r < 2 ^ ws.length →
    (∀ (j : Nat) (hj : j < ws.length),
      rowBit ws.length r j = a.getD (atIdx ws j) false) →
    patIdx ws a = r := by
  intro ws
  induction ws with
  | nil =>
    intro a r hr _
    show 0 = r
    have h1 : r < 1 := by simpa using hr
    omega
  | cons w ws' ih =>
    intro a r hr hbits
    have hr' : r < 2 ^ (ws'.length + 1) := hr
    have hb0 : rowBit (ws'.length + 1) r 0 = a.getD w false := by
      have hb := hbits 0 (by simp)
      rw [show atIdx (w :: ws') 0 = w from rfl] at hb
      exact hb
    have hlt1 : r / 2 ^ ws'.length < 2 := by
      refine Nat.div_lt_of_lt_mul ?_
      exact hr'
    by_cases hz : r / 2 ^ ws'.length = 0
    · have hbitnum : r / 2 ^ ws'.length = (if a.getD w false then 1 else 0) := by
        unfold rowBit at hb0
        rw [show (ws'.length + 1) - 1 - 0 = ws'.length from by omega] at hb0
        rw [hz] at hb0 ⊢
        have hb0' : a.getD w false = false := by simpa using hb0
        rw [hb0']
        rfl
      have htail : patIdx ws' a = r % 2 ^ ws'.length := by
        refine ih a (r % 2 ^ ws'.length) (Nat.mod_lt r (Nat.two_pow_pos ws'.length)) ?_
        intro j' hj'
        have hexp : ws'.length - 1 - j' < ws'.length := by omega
        have hb := hbits (j' + 1) (by
          have hlen : (w :: ws').length = ws'.length + 1 := rfl
          omega)
        rw [show (w :: ws').length = ws'.length + 1 from rfl, atIdx_succ] at hb
        unfold rowBit at hb
        rw [show ws'.length + 1 - 1 - (j' + 1) = ws'.length - 1 - j' from by omega] at hb
        show rowBit ws'.length (r % 2 ^ ws'.length) j' = a.getD (atIdx ws' j') false
        unfold rowBit
        rw [mod_div_shuffle r (ws'.length - 1 - j') ws'.length hexp, hb]
      show (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a = r
      have hdec : 2 ^ ws'.length * (r / 2 ^ ws'.length) + r % 2 ^ ws'.length = r :=
        Nat.div_add_mod r (2 ^ ws'.length)
      have hbit2 : 2 ^ ws'.length * (r / 2 ^ ws'.length)
          = (if a.getD w false then 1 else 0) * 2 ^ ws'.length := by
        rw [hbitnum]
        exact Nat.mul_comm _ _
      rw [htail, ← hbit2]
      exact hdec
    · have hone : r / 2 ^ ws'.length = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hlt1) (Nat.one_le_iff_ne_zero.mpr hz)
      have hbitnum : r / 2 ^ ws'.length = (if a.getD w false then 1 else 0) := by
        unfold rowBit at hb0
        rw [show (ws'.length + 1) - 1 - 0 = ws'.length from by omega] at hb0
        rw [hone] at hb0 ⊢
        have hb0' : a.getD w false = true := by simpa using hb0
        rw [hb0']
        rfl
      have htail : patIdx ws' a = r % 2 ^ ws'.length := by
        refine ih a (r % 2 ^ ws'.length) (Nat.mod_lt r (Nat.two_pow_pos ws'.length)) ?_
        intro j' hj'
        have hexp : ws'.length - 1 - j' < ws'.length := by omega
        have hb := hbits (j' + 1) (by
          have hlen : (w :: ws').length = ws'.length + 1 := rfl
          omega)
        rw [show (w :: ws').length = ws'.length + 1 from rfl, atIdx_succ] at hb
        unfold rowBit at hb
        rw [show ws'.length + 1 - 1 - (j' + 1) = ws'.length - 1 - j' from by omega] at hb
        show rowBit ws'.length (r % 2 ^ ws'.length) j' = a.getD (atIdx ws' j') false
        unfold rowBit
        rw [mod_div_shuffle r (ws'.length - 1 - j') ws'.length hexp, hb]
      show (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a = r
      have hdec : 2 ^ ws'.length * (r / 2 ^ ws'.length) + r % 2 ^ ws'.length = r :=
        Nat.div_add_mod r (2 ^ ws'.length)
      have hbit2 : 2 ^ ws'.length * (r / 2 ^ ws'.length)
          = (if a.getD w false then 1 else 0) * 2 ^ ws'.length := by
        rw [hbitnum]
        exact Nat.mul_comm _ _
      rw [htail, ← hbit2]
      exact hdec

/-! ### 1. THE RICH ENCODING: `MidRich`, `Ac0Rich`, the evaluation, the
measures and the fragments (the honest resolution of BR3-a's REMAINDER R2) -/

/-- **THE RICH MIDDLE GATE**: an arbitrary Boolean function on a bounded
wire-support, encoded as its TRUTH TABLE. `wires` = the gate's chosen
wires, in a fixed order, DISTINCT (`hnodup` — the support is a set of
wires; see REMAINDER RR1 for the duplicate form); `tt` = the table, one
`Bool` per input pattern, length `2 ^ wires.length`; the gate's value on
an input is `tt` at the row the input's bits on `wires` select
(`midEvalR`). -/
structure MidRich : Type where
  wires : List Nat
  tt : List Bool
  hlen : tt.length = 2 ^ wires.length
  hnodup : wires.Nodup

/-- **THE RICH DEPTH-3 CIRCUIT**: the top is an OR over rich middle gates —
`Ac0Circ3`'s shape with the rich middles. -/
inductive Ac0Rich : Type where
  | mk : List MidRich → Ac0Rich

/-- The rich middle gates of a circuit (the top OR's disjuncts). -/
def Ac0Rich.gates : Ac0Rich → List MidRich
  | .mk gs => gs

/-- The rich middle gate's evaluation: the truth-table row the input's
bits on `wires` select (MSB-first over the list order, `getD`'s fallback
`false` for a missing row). -/
def midEvalR (g : MidRich) (a : List Bool) : Bool :=
  g.tt.getD (patIdx g.wires a) false

/-- The rich circuit's evaluation: the top OR over the rich middle gates. -/
def evalRich (c : Ac0Rich) (a : List Bool) : Bool :=
  c.gates.any (fun g => midEvalR g a)

theorem evalRich_mk (gs : List MidRich) (a : List Bool) :
    evalRich (Ac0Rich.mk gs) a = gs.any (fun g => midEvalR g a) := rfl

/-- **THE RICH GATE-COUNT MEASURE** (the honest default, `ac0Size`'s
pricing: the top OR + the middle gates; the truth-table READ is free —
a table is data, not gates). -/
def richSize (c : Ac0Rich) : Nat := c.gates.length

theorem richSize_mk (gs : List MidRich) : richSize (Ac0Rich.mk gs) = gs.length := rfl

/-- **THE SUPPORT-w FRAGMENT**: every rich middle gate reads at most `w`
wires — the paper-form §3 Route A's class over the rich middles. -/
def richSupportW (c : Ac0Rich) (w : Nat) : Prop := ∀ g ∈ c.gates, g.wires.length ≤ w

/-- **THE FULL-WIDTH FRAGMENT**: every rich middle gate reads only wires
`< n` — the wires-completeness the flattening's soundness consumes (a gate
reading a wire ≥ n would have its pin lost in the width-n term; see
REMAINDER RR2). -/
def richWidth (n : Nat) (c : Ac0Rich) : Prop :=
  ∀ g ∈ c.gates, ∀ i ∈ g.wires, i < n

/-! ### 2. THE EXACT FLATTENING: `flattenRich`, the eval identity, the
s·2^w price -/

/-- The pin literal: wire `i` in the support is pinned to row `r`'s bit at
`i`'s position (`bitLit` accepts exactly that bit); a wire outside the
support is untouched. -/
def pinWire (ws : List Nat) (r : Nat) (i : Nat) : Lit :=
  if i ∈ ws then bitLit (rowBit ws.length r (posLoc ws i)) else Lit.any

theorem pinWire_mem (ws : List Nat) (r i : Nat) (h : i ∈ ws) :
    pinWire ws r i = bitLit (rowBit ws.length r (posLoc ws i)) := if_pos h

theorem pinWire_notmem (ws : List Nat) (r i : Nat) (h : i ∉ ws) :
    pinWire ws r i = Lit.any := if_neg h

/-- One full-width row-term: the pin literal for every wire `0 .. n - 1`
(the wire `i` literal sits at position `i`). -/
def flatTerm (n : Nat) (ws : List Nat) (r : Nat) : List Lit :=
  (List.range n).map (fun i => pinWire ws r i)

@[simp] theorem flatTerm_length (n : Nat) (ws : List Nat) (r : Nat) :
    (flatTerm n ws r).length = n := by
  simp [flatTerm]

theorem flatTerm_at (n : Nat) (ws : List Nat) (r j : Nat)
    (hj : j < (flatTerm n ws r).length) :
    atIdx (flatTerm n ws r) j = pinWire ws r j := by
  have hlen : (flatTerm n ws r).length = n := flatTerm_length n ws r
  rw [hlen] at hj
  have hmap := atIdx_map (pinWire ws r) (List.range n) j
    (by rw [List.length_range]; exact hj)
  have hrng := atIdx_range n j hj
  calc atIdx (flatTerm n ws r) j
      = atIdx ((List.range n).map (fun i => pinWire ws r i)) j := rfl
    _ = pinWire ws r (atIdx (List.range n) j) := hmap
    _ = pinWire ws r j := by rw [hrng]

/-- The typed termSat's position characterization on full-width terms —
the small congruence engine (Block5e's `termSat_congr` shape, restated
inline: what matters here is only that a full-width term fires exactly
when every position's literal accepts the input's bit). -/
theorem termSat_len_true_iff : ∀ (l : List Lit) (a : List Bool), l.length = a.length →
    (termSat l a = true ↔ ∀ (j : Nat) (hj : j < l.length),
      litGate (atIdx l j) (a.getD j false) = true) := by
  intro l
  induction l with
  | nil =>
    intro a hlen
    cases a with
    | nil => simp [termSat]
    | cons b bs =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | cons x xs ih =>
    intro a hlen
    cases a with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons b bs =>
      have hxs : xs.length = bs.length := by
        simp only [List.length_cons] at hlen
        omega
      constructor
      · intro hand j hj
        simp only [termSat, Bool.and_eq_true] at hand
        cases j with
        | zero => exact hand.1
        | succ j' =>
          rw [atIdx_succ, List.getD_cons_succ]
          exact (ih bs hxs).mp hand.2 j' (by simp only [List.length_cons] at hj; omega)
      · intro hall
        simp only [termSat, Bool.and_eq_true]
        refine ⟨hall 0 (by simp), ?_⟩
        refine (ih bs hxs).mpr ?_
        intro j' hj'
        exact hall (j' + 1) (by simp only [List.length_cons]; omega)

/-- The gate's own row-term fires on the gate's firing input (the eval
identity's forward half, per gate). -/
theorem flatTerm_fires (n : Nat) (g : MidRich) (a : List Bool) (ha : a.length = n)
    (hval : midEvalR g a = true) :
    termSat (flatTerm n g.wires (patIdx g.wires a)) a = true := by
  refine (termSat_len_true_iff (flatTerm n g.wires (patIdx g.wires a)) a
    (by rw [flatTerm_length]; exact ha.symm)).mpr ?_
  intro j hj
  rw [flatTerm_at n g.wires (patIdx g.wires a) j hj]
  show litGate (pinWire g.wires (patIdx g.wires a) j) (a.getD j false) = true
  by_cases hjw : j ∈ g.wires
  · rw [pinWire_mem _ _ _ hjw, rowBit_patIdx g.wires a j hjw, litGate_bitLit_self]
  · rw [pinWire_notmem _ _ _ hjw]
    simp [litGate, litSat]

/-- The gate's flattened truth-table DNF. -/
def flatGate (n : Nat) (g : MidRich) : List (List Lit) :=
  (List.range (2 ^ g.wires.length)).filter (fun r => g.tt.getD r false)
    |>.map (fun r => flatTerm n g.wires r)

/-- The circuit's flattening: the concatenation of the gates' row-term
DNFs (the top OR = the concatenation). -/
def flattenRich (n : Nat) (c : Ac0Rich) : List (List Lit) :=
  c.gates.flatMap (flatGate n)

/-- A row-term fires on an input iff the gate fires there — the
row-exactness (the wires-completeness congruence; needs `richWidth`:
a gate reading a wire ≥ n has no pin in the width-n term). -/
theorem flatTerm_sound (n : Nat) (g : MidRich) (a : List Bool) (ha : a.length = n)
    (hwidth : ∀ i ∈ g.wires, i < n)
    (r : Nat) (hr_lt : r < 2 ^ g.wires.length) (hr_tt : g.tt.getD r false = true)
    (hfire : termSat (flatTerm n g.wires r) a = true) :
    midEvalR g a = true := by
  have hpos := (termSat_len_true_iff (flatTerm n g.wires r) a
    (by rw [flatTerm_length]; exact ha.symm)).mp hfire
  have hbits : ∀ (j : Nat) (hj : j < g.wires.length),
      rowBit g.wires.length r j = a.getD (atIdx g.wires j) false := by
    intro j' hj'
    have hij : atIdx g.wires j' ∈ g.wires := atIdx_mem g.wires j' hj'
    have hilt : atIdx g.wires j' < n := hwidth _ hij
    have hpin := hpos (atIdx g.wires j')
      (by rw [flatTerm_length]; exact hilt)
    rw [flatTerm_at n g.wires r (atIdx g.wires j')
      (by rw [flatTerm_length]; exact hilt), pinWire_mem _ _ _ hij] at hpin
    have hkey : rowBit g.wires.length r (posLoc g.wires (atIdx g.wires j'))
        = a.getD (atIdx g.wires j') false := by
      by_contra hne
      rw [litGate_bitLit_ne hne] at hpin
      simp at hpin
    rw [posLoc_nth g.wires j' hj' g.hnodup] at hkey
    exact hkey
  have hidx : patIdx g.wires a = r :=
    patIdx_eq_of_bits g.wires a r hr_lt hbits
  show g.tt.getD (patIdx g.wires a) false = true
  rw [hidx]
  exact hr_tt

/-- **THE EVAL IDENTITY** (the flattening's correctness): on a width-n
input, the rich circuit's OR fires iff its flattened row-term DNF fires —
the OR fires iff some gate fires iff some gate's flattened terms' OR
fires (the row-exactness, per gate). -/
theorem flattenRich_eval (n : Nat) (c : Ac0Rich) (a : List Bool) (ha : a.length = n)
    (hwidth : richWidth n c) : evalRich c a = dnfVal (flattenRich n c) a := by
  cases hev : evalRich c a with
  | true =>
    have hany : c.gates.any (fun g => midEvalR g a) = true := hev
    obtain ⟨g, hgmem, hgfire⟩ := List.any_eq_true.mp hany
    have hrow : patIdx g.wires a ∈ (List.range (2 ^ g.wires.length)).filter
        (fun r => g.tt.getD r false) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (patIdx_lt g.wires a), hgfire⟩
    have hmem : flatTerm n g.wires (patIdx g.wires a) ∈ flatGate n g :=
      List.mem_map_of_mem hrow
    rw [dnfVal]
    exact (List.any_eq_true.mpr ⟨flatTerm n g.wires (patIdx g.wires a),
      List.mem_flatMap.mpr ⟨g, hgmem, hmem⟩,
      flatTerm_fires n g a ha hgfire⟩).symm
  | false =>
    have hany : c.gates.any (fun g => midEvalR g a) = false := hev
    have hall0 : ∀ g ∈ c.gates, ¬(midEvalR g a = true) := List.any_eq_false.mp hany
    have hall : ∀ g ∈ c.gates, midEvalR g a = false := by
      intro g hg
      cases hb : midEvalR g a with
      | false => rfl
      | true => exact absurd hb (hall0 g hg)
    rw [dnfVal]
    symm
    rw [List.any_eq_false]
    intro t hmem
    obtain ⟨g, hgmem, hgt⟩ := List.mem_flatMap.mp hmem
    obtain ⟨r, hrrow, hreq⟩ := List.mem_map.mp hgt
    obtain ⟨hrrange, hrtt⟩ := List.mem_filter.mp hrrow
    have hr_lt : r < 2 ^ g.wires.length := List.mem_range.mp hrrange
    by_contra hne
    have hval : termSat t a = true := by
      cases hb : termSat t a with
      | true => rfl
      | false =>
        rw [hb] at hne
        first
          | exact hne
          | exact absurd rfl hne
    rw [← hreq] at hval
    have h1 := flatTerm_sound n g a ha (hwidth g hgmem) r hr_lt hrtt hval
    rw [hall g hgmem] at h1
    simp at h1

/-- Each gate's flattening has at most one term per truth-table row. -/
theorem flatGate_length_le (n : Nat) (g : MidRich) :
    (flatGate n g).length ≤ 2 ^ g.wires.length := by
  rw [flatGate, List.length_map]
  have h := List.length_filter_le (fun r : Nat => g.tt.getD r false)
    (List.range (2 ^ g.wires.length))
  rw [List.length_range] at h
  exact h

/-- Sum-of-maps domination (the s·2^w bookkeeping's first step). -/
theorem sumMap_le_sumMap (f g : MidRich → Nat) : ∀ (l : List MidRich),
    (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    show f x + (xs.map f).sum ≤ g x + (xs.map g).sum
    have h1 : f x ≤ g x := h x (by simp)
    have h2 := ih (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))
    omega

/-- The gate-count times 2^w dominates the mapped sum. -/
theorem map_sum_le : ∀ (gs : List MidRich) (w : Nat),
    (∀ g ∈ gs, g.wires.length ≤ w) →
    (gs.map (fun g => 2 ^ g.wires.length)).sum ≤ gs.length * 2 ^ w := by
  intro gs
  induction gs with
  | nil => intro w _; simp
  | cons g gs ih =>
    intro w h
    have hmem : g ∈ g :: gs := by simp
    have hle : 2 ^ g.wires.length ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (h g hmem)
    have h2 := ih w (fun x hx => h x (by rw [List.mem_cons]; exact Or.inr hx))
    show 2 ^ g.wires.length + (gs.map (fun g => 2 ^ g.wires.length)).sum
        ≤ (gs.length + 1) * 2 ^ w
    calc 2 ^ g.wires.length + (gs.map (fun g => 2 ^ g.wires.length)).sum
        ≤ 2 ^ w + gs.length * 2 ^ w := Nat.add_le_add hle h2
      _ = (gs.length + 1) * 2 ^ w := by
          rw [Nat.add_mul, Nat.one_mul,
            Nat.add_comm (2 ^ w) (gs.length * 2 ^ w)]

/-- flatMap's length is the mapped lengths' sum. -/
theorem flatMap_length_sum : ∀ (gs : List MidRich) (n : Nat),
    (gs.flatMap (flatGate n)).length
      = (gs.map (fun g => (flatGate n g).length)).sum := by
  intro gs
  induction gs with
  | nil => intro _; simp [List.flatMap_nil]
  | cons g gs ih =>
    intro n
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]

/-- **THE s·2^w PRICE**: a support-w rich circuit flattens to at most
`richSize · 2^w` full-width terms — the gate count times 2^w. -/
theorem flattenRich_length_le (n : Nat) (c : Ac0Rich) (w : Nat) (hsupp : richSupportW c w) :
    (flattenRich n c).length ≤ richSize c * 2 ^ w := by
  have h1 := flatMap_length_sum c.gates n
  rw [flattenRich, h1]
  calc (c.gates.map (fun g => (flatGate n g).length)).sum
      ≤ (c.gates.map (fun g => 2 ^ g.wires.length)).sum :=
        sumMap_le_sumMap _ _ c.gates (fun g _ => flatGate_length_le n g)
    _ ≤ c.gates.length * 2 ^ w := map_sum_le c.gates w hsupp

/-- The flattened terms are full-width over the circuit's width. -/
theorem flatGate_fullwidth (n : Nat) (g : MidRich) :
    ∀ t ∈ flatGate n g, t.length = n := by
  intro t ht
  obtain ⟨r, _, hreq⟩ := List.mem_map.mp ht
  rw [← hreq]
  exact flatTerm_length n g.wires r

theorem flattenRich_fullwidth (n : Nat) (c : Ac0Rich) :
    ∀ t ∈ flattenRich n c, t.length = n := by
  intro t ht
  obtain ⟨g, _, hgt⟩ := List.mem_flatMap.mp ht
  exact flatGate_fullwidth n g t hgt

/-! ### 3. THE TRANSPORT: `ResistsRich` from the banked `ResistsC` -/

/-- **THE RICH-AC0 RESISTANCE CLAUSE** (the S2 clause over the rich
encoding, the support-w full-width fragment, at the gate-count measure):
every rich circuit of richSize `s` with support ≤ `w`, reading only wires
`< n`, errs on SOME certificate point. -/
def ResistsRich (cert : List (List Bool)) (s w n : Nat) : Prop :=
  ∀ c : Ac0Rich, richSize c = s → richSupportW c w → richWidth n c →
    ∃ a ∈ cert, evalRich c a ≠ satOfBits a

/-- Bridge's junk term is off-width at EVERY width — inert at width `n`
(`dnfVal_eq_live`), the padding the exact-fan-in form consumes. -/
theorem junkTerm_len_ne (n : Nat) : (junkTerm n).length ≠ n := by
  show (if n = 1 then [Lit.zero, Lit.zero] else [Lit.zero]).length ≠ n
  split
  · next hn =>
    simp only [List.length_cons, List.length_nil]
    omega
  · next hn =>
    simp only [List.length_cons, List.length_nil]
    omega

/-- **THE TRANSPORT (the re-priced consumption):** a uniform certificate
resisting every `(s·2^w)`-term DNF resists every rich circuit of richSize
`s` on the support-`w` full-width fragment — BECAUSE its flattening is a
correct-on-cert ≤ s·2^w-term DNF (the contrapositive: pad the flattening
to EXACTLY `s·2^w` terms with the wire-inert off-width junk and read the
err point off the exact-form resistance clause). -/
theorem resistsRich_of_resistsC (n : Nat) (cert : List (List Bool)) (s w : Nat)
    (hunif : ∀ a ∈ cert, a.length = n)
    (hres : B5C.ResistsC cert (s * 2 ^ w)) :
    ResistsRich cert s w n := by
  set M := s * 2 ^ w with hM
  intro c hs hsup hwidth
  by_contra hno
  have hcorr : ∀ a ∈ cert, evalRich c a = satOfBits a := by
    intro a ha
    by_contra hne
    exact hno ⟨a, ha, hne⟩
  have hlen : (flattenRich n c).length ≤ M := by
    have h0 := flattenRich_length_le n c w hsup
    rw [hs, ← hM] at h0
    exact h0
  have hpadlen : (List.replicate (M - (flattenRich n c).length) (junkTerm n)
      ++ flattenRich n c).length = M := by
    rw [List.length_append, List.length_replicate]
    omega
  obtain ⟨a, ha, hne⟩ :=
    hres (List.replicate (M - (flattenRich n c).length) (junkTerm n)
      ++ flattenRich n c) hpadlen
  have hval : dnfVal (List.replicate (M - (flattenRich n c).length) (junkTerm n)
      ++ flattenRich n c) a = satOfBits a := by
    rw [dnfVal_eq_live n _ a (hunif a ha), List.filter_append,
      List.filter_eq_nil_iff.mpr (fun x hx => by
        rw [List.eq_of_mem_replicate hx]
        intro hdec
        exact junkTerm_len_ne n (of_decide_eq_true hdec)),
      List.filter_eq_self.mpr (fun t ht => by
        rw [flattenRich_fullwidth n c t ht]; simp),
      List.nil_append,
      ← flattenRich_eval n c a (hunif a ha) hwidth]
    exact hcorr a ha
  exact hne hval

/-! ### 4. THE CONSUMPTION OVER THE BANKED RECEIPTS -/

/-- The full-width-only receipt form: no `m`-term DNF over width-`n` terms
is correct on `cert` — the form the banked rung receipts state
(`receipt_rung2`'s `¬ Correct2`, `receipt_rung5`'s `¬ Correct5`). -/
def ResistsFullwidth (cert : List (List Bool)) (m n : Nat) : Prop :=
  ∀ terms : List (List Lit), terms.length = m → (∀ t ∈ terms, t.length = n) →
    ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a

/-- The full-width receipt normalized to the banked exact-fan-in form
`B5C.ResistsC` — the junk normalization (Bridge's
`resistsC_of_resistsCirc` shape: the live part is padded with a
duplicated member term; the all-junk DNF is constant-false at width n and
errs at the certificate's ON point). -/
theorem resistsC_of_resistsFullwidth {n m : Nat} {cert : List (List Bool)}
    (hunif : ∀ a ∈ cert, a.length = n)
    (hon : ∃ a₀ ∈ cert, satOfBits a₀ = true)
    (hfull : ResistsFullwidth cert m n) : B5C.ResistsC cert m := by
  intro terms hlen
  by_cases hempty : (terms.filter (fun t : List Lit => t.length = n)) = []
  · -- the all-junk DNF: constant-false at width n; the ON point errs
    obtain ⟨a₀, ha₀, hlab⟩ := hon
    refine ⟨a₀, ha₀, ?_⟩
    rw [dnfVal_eq_live n terms a₀ (hunif a₀ ha₀), hempty]
    show (false : Bool) ≠ satOfBits a₀
    rw [hlab]
    simp
  · -- the live remainder: pad to exactly m live terms by duplicating a member
    obtain ⟨t₀, ht₀mem⟩ :=
      List.exists_mem_of_ne_nil (terms.filter (fun t : List Lit => t.length = n)) hempty
    have ht₀w : t₀.length = n := by simpa using (List.mem_filter.mp ht₀mem).2
    have hsub : (terms.filter (fun t : List Lit => t.length = n)).length ≤ m := by
      have h0 := List.length_filter_le (fun t : List Lit => t.length = n) terms
      rw [hlen] at h0
      exact h0
    have hpadlen : (List.replicate
        (m - (terms.filter (fun t : List Lit => t.length = n)).length) t₀
        ++ terms.filter (fun t : List Lit => t.length = n)).length = m := by
      rw [List.length_append, List.length_replicate]
      omega
    have hpadwidth : ∀ t ∈ (List.replicate
        (m - (terms.filter (fun t : List Lit => t.length = n)).length) t₀
        ++ terms.filter (fun t : List Lit => t.length = n)), t.length = n := by
      intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · rw [List.eq_of_mem_replicate ht]; exact ht₀w
      · simpa using (List.mem_filter.mp ht).2
    obtain ⟨a, ha, hne⟩ := hfull _ hpadlen hpadwidth
    refine ⟨a, ha, ?_⟩
    rw [dnfVal_eq_live n terms a (hunif a ha),
      ← dnfVal_replicate_mem t₀ (terms.filter (fun t : List Lit => t.length = n)) a ht₀mem
        (m - (terms.filter (fun t : List Lit => t.length = n)).length)]
    exact hne

/-- Resistance is downward monotone in the budget: resisting s-term DNFs
implies resisting s'-term DNFs for s' ≤ s (a member term duplicated fills
the padding — the OR absorbs its own members). -/
theorem resistsC_monotone_down {cert : List (List Bool)} {s s' : Nat}
    (h : B5C.ResistsC cert s) (hs : 1 ≤ s) (hs' : 1 ≤ s') (hle : s' ≤ s) :
    B5C.ResistsC cert s' := by
  intro terms hlen
  obtain ⟨t₀, ts, hterms⟩ : ∃ t₀ ts, terms = t₀ :: ts := by
    cases terms with
    | nil =>
      exfalso
      have h0 : ([] : List (List Lit)).length = 0 := rfl
      rw [h0] at hlen
      omega
    | cons t ts' => exact ⟨t, ts', rfl⟩
  subst hterms
  have hpad : (List.replicate (s - s') t₀ ++ (t₀ :: ts)).length = s := by
    rw [List.length_append, List.length_replicate]
    omega
  obtain ⟨a, ha, hne⟩ := h _ hpad
  refine ⟨a, ha, ?_⟩
  rw [← dnfVal_replicate_mem t₀ (t₀ :: ts) a (by simp) (s - s')]
  exact hne

/-- The two-term decomposition. -/
theorem list_len2 (l : List (List Lit)) (hlen : l.length = 2) :
    ∃ p1 p2 : List Lit, l = [p1, p2] := by
  cases l with
  | nil => exact absurd hlen (by simp)
  | cons p1 l1 =>
    cases l1 with
    | nil => exact absurd hlen (by simp)
    | cons p2 l2 =>
      cases l2 with
      | nil => exact ⟨p1, p2, rfl⟩
      | cons x xs =>
        exfalso
        have hx : (p1 :: p2 :: x :: xs).length = 3 + xs.length := by
          simp only [List.length_cons]
          omega
        omega

/-- The five-term decomposition. -/
theorem list_len5 (l : List (List Lit)) (hlen : l.length = 5) :
    ∃ p1 p2 p3 p4 p5 : List Lit, l = [p1, p2, p3, p4, p5] := by
  cases l with
  | nil => exact absurd hlen (by simp)
  | cons p1 l1 =>
    cases l1 with
    | nil => exact absurd hlen (by simp)
    | cons p2 l2 =>
      cases l2 with
      | nil => exact absurd hlen (by simp)
      | cons p3 l3 =>
        cases l3 with
        | nil => exact absurd hlen (by simp)
        | cons p4 l4 =>
          cases l4 with
          | nil => exact absurd hlen (by simp)
          | cons p5 l5 =>
            cases l5 with
            | nil => exact ⟨p1, p2, p3, p4, p5, rfl⟩
            | cons x xs =>
              exfalso
              have hx : (p1 :: p2 :: p3 :: p4 :: p5 :: x :: xs).length
                  = 6 + xs.length := by
                simp only [List.length_cons]
                omega
              omega

/-! #### 4a. The A5 consumption (Rung2's banked receipt, the deliverable's
instance) -/

/-- A5's points are uniform at width 8. -/
theorem a5_uniform : ∀ a ∈ A5, a.length = 8 := by
  intro a ha
  simp [A5] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  <;> simp

/-- A5's first point is ON — the all-junk case's err point. -/
theorem a5_head_on : satOfBits (false :: true :: List.replicate 6 false) = true := by
  simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- **A5 RESISTS EXACTLY-2-TERM DNFS** (Rung2's `receipt_rung2`, normalized
to the banked exact-fan-in form). -/
theorem a5_resistsFullwidth2 : ResistsFullwidth A5 2 8 := by
  intro terms hlen hwidth
  obtain ⟨p1, p2, hterms⟩ := list_len2 terms hlen
  subst hterms
  by_contra hno
  have hcorr : Correct2 p1 p2 := by
    intro a ha
    by_contra hne
    exact hno ⟨a, ha, fun heq => hne (by rw [heq]; simp)⟩
  exact receipt_rung2 p1 p2 (hwidth p1 (by simp)) (hwidth p2 (by simp)) hcorr

/-- **THE A5 RECEIPT AT THE BANKED FORM**: A5 resists every 2-term DNF
(any widths — the off-width terms are inert junk). -/
theorem a5_resistsC2 : B5C.ResistsC A5 2 :=
  resistsC_of_resistsFullwidth a5_uniform
    ⟨false :: true :: List.replicate 6 false, a5_a_mem, a5_head_on⟩
    a5_resistsFullwidth2

/-- **THE A5 CONSUMPTION INSTANCE** (the arithmetic: `s · 2^w ≤ 2` needs
`s = 1, w = 1`): A5 resists every rich circuit of richSize 1 on the
support-1 full-width fragment at width 8 — each of the four Boolean
functions of one wire (identity, negation, TRUE, FALSE) as ONE rich
middle gate, the class `Ac0Circ3` could only price as literal lists. -/
theorem a5_rich_resists : ResistsRich A5 1 1 8 :=
  resistsRich_of_resistsC 8 A5 1 1 a5_uniform a5_resistsC2

/-- The A5 consumption's second corner (`s, w) = (2, 0)`: two constant
gates. -/
theorem a5_rich_resists_constGates : ResistsRich A5 2 0 8 :=
  resistsRich_of_resistsC 8 A5 2 0 a5_uniform a5_resistsC2

/-! #### 4b. The Cert5 consumption (Rung5's banked receipt: the SUPPORT-2
class — the XOR shape BR3-a's R2 named — at richSize 1) -/

/-- Cert5's points are uniform at width 8. -/
theorem cert5_uniform : ∀ a ∈ Cert5, a.length = 8 := by
  intro a ha
  simp [Cert5] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  <;> simp

/-- Cert5's first point is ON. -/
theorem cert5_head_on : satOfBits (false :: true :: true :: List.replicate 5 false)
    = true := by
  simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- **CERT5 RESISTS EXACTLY-5-TERM DNFS** (Rung5's `receipt_rung5`,
normalized to the banked exact-fan-in form). -/
theorem cert5_resistsFullwidth5 : ResistsFullwidth Cert5 5 8 := by
  intro terms hlen hwidth
  obtain ⟨p1, p2, p3, p4, p5, hterms⟩ := list_len5 terms hlen
  subst hterms
  by_contra hno
  have hcorr : Correct5 p1 p2 p3 p4 p5 := by
    intro a ha
    by_contra hne
    exact hno ⟨a, ha, fun heq => hne (by rw [heq]; simp)⟩
  exact receipt_rung5 p1 p2 p3 p4 p5 (hwidth p1 (by simp)) (hwidth p2 (by simp))
    (hwidth p3 (by simp)) (hwidth p4 (by simp)) (hwidth p5 (by simp)) hcorr

/-- **THE CERT5 RECEIPT AT THE BANKED FORM**: Cert5 resists every 5-term
DNF. -/
theorem cert5_resistsC5 : B5C.ResistsC Cert5 5 :=
  resistsC_of_resistsFullwidth cert5_uniform
    ⟨false :: true :: true :: List.replicate 5 false, a8_c1_mem, cert5_head_on⟩
    cert5_resistsFullwidth5

/-- **THE CERT5 CONSUMPTION INSTANCE — THE R2 POINT** (the arithmetic:
`s · 2^w = 4 ≤ 5` via the down-monotonicity): Cert5 resists every rich
circuit of richSize 1 on the SUPPORT-2 full-width fragment at width 8 —
each of the 16 Boolean functions of two wires (the XOR shape BR3-a's
REMAINDER R2 named) as ONE rich middle gate. No `Ac0Circ3` statement
prices this class: an XOR is not an AND over literal lists. -/
theorem cert5_rich_resists : ResistsRich Cert5 1 2 8 :=
  resistsRich_of_resistsC 8 Cert5 1 2 cert5_uniform
    (resistsC_monotone_down cert5_resistsC5 (by omega) (by omega) (by omega))

/-- The Cert5 consumption's second corner (`s, w) = (2, 1)`: `4 ≤ 5`. -/
theorem cert5_rich_resists_support1 : ResistsRich Cert5 2 1 8 :=
  resistsRich_of_resistsC 8 Cert5 2 1 cert5_uniform
    (resistsC_monotone_down cert5_resistsC5 (by omega) (by omega) (by omega))

/-! #### 4c. The A3set consumption (the ∀k width-free receipt: the
transport at general n) -/

/-- A3set k's points are uniform at width k+4. -/
theorem a3set_uniform (k : Nat) : ∀ a ∈ A3set k, a.length = k + 4 := by
  intro a ha
  simp [A3set] at ha
  rcases ha with rfl | rfl | rfl
  <;> simp

/-- A3set k's first point is ON. -/
theorem a3set_head_on (k : Nat) :
    satOfBits (false :: true :: false :: false :: List.replicate k false) = true := by
  simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- **THE A3SET RECEIPT AT THE BANKED FORM, ∀k**: A3set k resists every
1-term DNF (the width-free general receipt, normalized). -/
theorem a3set_resistsC1 (k : Nat) : B5C.ResistsC (A3set k) 1 := by
  apply resistsC_of_resistsFullwidth (hunif := a3set_uniform k)
    (hon := ⟨false :: true :: false :: false :: List.replicate k false,
      by simp [A3set], a3set_head_on k⟩)
  intro terms hlen hwidth
  obtain ⟨p, hterms⟩ : ∃ p : List Lit, terms = [p] := by
    cases terms with
    | nil =>
      exfalso
      have h0 : ([] : List (List Lit)).length = 0 := rfl
      rw [h0] at hlen
      omega
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons y ys =>
        exfalso
        have hy : (x :: y :: ys).length = 2 + ys.length := by
          simp only [List.length_cons]
          omega
        omega
  subst hterms
  obtain ⟨a, ha, herr⟩ := receipt_general k p (hwidth p (by simp))
  have hne' : termSat p a ≠ satOfBits a := by
    intro heq
    rw [heq] at herr
    simp at herr
  refine ⟨a, ha, ?_⟩
  show (termSat p a || false) ≠ satOfBits a
  intro heq2
  rw [Bool.or_false] at heq2
  exact hne' heq2

/-- **THE A3SET CONSUMPTION INSTANCE** (the arithmetic: `s · 2^w = 1`
needs `s = 1, w = 0`): at every width k+4, A3set k resists every rich
circuit of richSize 1 whose single gate is a CONSTANT (support 0 — the
truth table is one row). -/
theorem a3set_rich_resists_const (k : Nat) :
    ResistsRich (A3set k) 1 0 (k + 4) :=
  resistsRich_of_resistsC (k + 4) (A3set k) 1 0 (a3set_uniform k) (a3set_resistsC1 k)

/-! ### 5. The pricing summary (the flattening's exact statement, the
consumption's arithmetic) -/

/-! **THE FLATTENING'S EXACT STATEMENT.**
`flattenRich_eval (n) (c) (a) (ha : a.length = n) (hwidth : richWidth n c) :
  evalRich c a = dnfVal (flattenRich n c) a`
and
`flattenRich_length_le (n) (c) (w) (hsupp : richSupportW c w) :
  (flattenRich n c).length ≤ richSize c * 2 ^ w`.
-/

/-! **THE CONSUMPTION'S ARITHMETIC.** The transport consumes
`ResistsC cert (s · 2^w)`; the banked receipts give exactly-s forms, so
the consumption window is `s · 2^w ≤` the banked fan-in (the ≤-direction
is `resistsC_monotone_down`, the duplicate-padding):
- A5 (banked at exactly 2): `s · 2^w ≤ 2` — the corners `(s, w) = (1, 1)`
  (`a5_rich_resists`) and `(2, 0)` (`a5_rich_resists_constGates`).
- Cert5 (banked at exactly 5): `s · 2^w ≤ 5` — notably `(s, w) = (1, 2)`
  (`cert5_rich_resists`: the SUPPORT-2 single gate, the XOR shape) and
  `(2, 1)` (`cert5_rich_resists_support1`).
- A3set k (banked at exactly 1, ∀k): `s · 2^w ≤ 1` — the corner `(1, 0)`
  (`a3set_rich_resists_const k`, at general width k+4).
-/

/-! ### 6. THE NAMED REMAINDERS (banked as comments only) -/

/-! **REMAINDER RR1 (the distinct-support restriction).** `MidRich` builds
`hnodup : wires.Nodup` into the data: the support is a SET of wires in a
fixed order. A duplicate-wire gate (two truth-table positions reading the
same wire) is harmless bookkeeping — the input's bits on duplicates are
EQUAL, so the rows `patIdx` can reach are exactly the duplicate-consistent
ones, and a duplicate-wire gate evaluates to a Boolean function of its
DISTINCT wires, representable as a Nodup gate over the distinct support
(the reduction is NOT proven here; the distinct form is the encoding).
The flattening's soundness consumes the distinctness via `posLoc_nth`. -/

/-! **REMAINDER RR2 (the attacking side is width-restricted).** The
transport is a FULL-WIDTH-fragment statement: `richWidth n` is a side
condition of `ResistsRich`, and `flattenRich_eval` fails without it (a
gate reading a wire ≥ n has no pin in the width-n term; the
row-exactness breaks in the backward direction). Rich attacking gates
reading wires ≥ n are NOT covered by this transport — the richer
encoding's analogue of BR3-a's REMAINDERS R3/R4. Closing it needs the
wire→typed normalization of the attacking gates on the uniform fragment,
as at BR3-a. -/

/-! **REMAINDER RR3 (the consumption window is thin).** The pricing is
`s · 2^w` terms, so the consumption window is `s · 2^w ≤` the banked
fan-in: at A5 only `(1, 1)` and `(2, 0)`; at Cert5 up to `(1, 2)` — the
support-2 single gate. The support-3 single gate (richSize 1, w = 3:
`8 > 5`) and every multi-gate support-w circuit beyond the corners are
NOT consumed — they need larger-fan-in receipts (Rung6+, the corrected
invariant's step) or the uniform ladder's step form (the banked frontier,
NOT touched here). -/
