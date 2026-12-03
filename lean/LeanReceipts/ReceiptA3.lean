import LeanReceipts.Statement
import LeanReceipts.Block5c

/-!
# BR3-b / BR3-c — THE S0 RE-PRICED DATUM: the 2-term DNF correct on `A3set k`

The BR3 pricing paper-form (`record/data/bridge_br3_ac0_rung_paper_form.md`,
Route A §3) prices rung one (s = 1, w = 1) of the exact-flattening transport
at the DNF receipt `ResistsC A3set 2` — the resistance of the canonical
3-point antichecker against 2-term DNFs (the transport CONSUMES the DNF
receipt at the blown-up size `s * 2^w = 2`). THIS FILE BANKS THE DATUM, and
the verdict is the REFUTATION:

**`ResistsC (A3set k) 2` is FALSE for every k.** The 2-term DNF of the two
exact ON-point cubes — the banked s2wall pair shape `*1******` / `1*******`
at width k+4 (`defeatA3 k`) — is correct on all three canonical points:

- `a = '0100' ++ zeros` decodes to `va` (satisfiable) — **ON**;
- `b = '0000' ++ zeros` decodes to `fls` — **OFF**;
- `c = '1000' ++ zeros` decodes to `NOT fls` (satisfiable) — **ON**.

(the honest label census: A3set carries TWO ON points and ONE OFF point;
the "one ON point, two OFF" gloss in Bridge.lean's rung-one comment is a
comment slip — the labels are kernel-verified below as `sat_a3_pt1/2/3`.)

`t1 = *1` + any-tail fires on `a` (bit 1 = 1) and is refused by `b` (bit 1
= 0) and `c` (bit 1 = 0). `t2 = 1*` + any-tail fires on `c` (bit 0 = 1) and
is refused by `a` (bit 0 = 0) and `b`. So the pair's DNF value is TRUE on
both ON points and FALSE on the OFF point — correct everywhere.

**Falsifier F-BR3-3 FIRES** (pre-registered in the BR3 paper-form §5, item
BR3-c: "a 2-term DNF correct on A3set — one harness run decides"). The
refutation is kernel-checked here, no enumeration: the pair's correctness
on the three points is three concrete `simp` computations. Route A's rung
one at w = 1 does NOT stand on `A3set`; per the paper-form the floor moves
to w = 0 (where `s * 2^w = 1` and the banked `ReceiptGeneral` DOES hold —
A3set resists every 1-term DNF) or to larger certificates (more ON points
than the blow-up budget: any uniform certificate with at most 2 ON points
whose points are pairwise distinct is defeated by the two exact ON-point
cubes, since a full-width cube fixed at a point's own bits is refused by
every differing point).

This is exactly the banked s2wall datum generalized: `A8 = A3set 4`, and
`ReceiptS2Wall` certifies the same pair CORRECT on A8 (positively). The
resistance the S0 receipts bank for A3set is at s = 1, not s = 2.

SCOPE: toy-invariant work only. There is NO P = NP and NO P != NP claim of
any kind here or downstream. Every definition below is a FILTER on the
receipts, never a claim about SAT or circuits. A failed rung is a banked
negative.
-/

set_option maxHeartbeats 100000000

namespace ReceiptA3

/-! ### The evaluation helpers -/

/-- An all-`any` term of length m fires on every input of length m (the
any-tail's evaluation: every literal gate accepts). -/
theorem anyRep_fires : ∀ (m : Nat) (bs : List Bool), bs.length = m →
    termSat (List.replicate m Lit.any) bs = true := by
  intro m
  induction m with
  | zero =>
    intro bs hbs
    cases bs with
    | nil => rfl
    | cons b bs => simp at hbs
  | succ m ih =>
    intro bs hbs
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      have hbs' : bs.length = m := by
        simp only [List.length_cons] at hbs
        omega
      simp only [List.replicate, termSat, litSat, ih bs hbs', Bool.and_true]

/-- The any-tail at width k+2 fires on the shared tail `false :: false ++
zeros k` of all three canonical points (their bits 2,3 and the k zero tail
are all `false`, and `any` accepts every bit). -/
theorem tail_fires (k : Nat) :
    termSat (List.replicate (k + 2) Lit.any)
      (false :: false :: List.replicate k false) = true :=
  anyRep_fires (k + 2) (false :: false :: List.replicate k false) (by simp)

/-! ### The canonical points' labels (the honest label census, kernel-checked) -/

/-- `a = '0100' ++ zeros` decodes to `va` (satisfiable): the first ON point. -/
theorem sat_a3_pt1 (k : Nat) :
    satOfBits (false :: true :: false :: false :: List.replicate k false) = true := by
  simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- `b = '0000' ++ zeros` decodes to `fls`: the OFF point. -/
theorem sat_a3_pt2 (k : Nat) :
    satOfBits (false :: false :: false :: false :: List.replicate k false) = false := by
  simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- `c = '1000' ++ zeros` decodes to `NOT fls` (satisfiable): the second ON
point. -/
theorem sat_a3_pt3 (k : Nat) :
    satOfBits (true :: false :: false :: false :: List.replicate k false) = true := by
  simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-! ### The refutation: the 2-term DNF correct on all three points -/

/-- **THE DEFEATING PAIR** — the exact-flattening rung-one transport's
consumed receipt is refuted by the banked s2wall pair shape `*1******` /
`1*******` at width k+4: two full-width cubes, one per ON point, each
refused by the OFF point and by the other ON point. -/
def defeatA3 (k : Nat) : List (List Lit) :=
  [Lit.any :: Lit.one :: List.replicate (k + 2) Lit.any,
   Lit.one :: Lit.any :: List.replicate (k + 2) Lit.any]

/-- **THE DATUM (kernel-checked):** `defeatA3 k` is a 2-term DNF that is
CORRECT on all three canonical points — `dnfVal` equals `satOfBits` on
every point of `A3set k`. Per point: on `a` (ON) `t1` fires and `t2` is
refused at bit 0; on `b` (OFF) both terms are refused (bit 1 resp. bit 0
= 0 against the points' 0); on `c` (ON) `t2` fires and `t1` is refused at
bit 1. No enumeration, no axioms beyond the simp computations. -/
theorem defeats_A3set_2 (k : Nat) :
    (defeatA3 k).length = 2 ∧ ∀ a ∈ A3set k, dnfVal (defeatA3 k) a = satOfBits a := by
  refine ⟨rfl, ?_⟩
  intro a ha
  simp only [A3set, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · -- a = '0100' ++ zeros (ON): t1 fires, t2 refused at bit 0
    simp [defeatA3, dnfVal, termSat, litSat, tail_fires, satOfBits, parseLen, parseLenF,
      satF, evalF]
  · -- a = '0000' ++ zeros (OFF): both terms refused
    simp [defeatA3, dnfVal, termSat, litSat, tail_fires, satOfBits, parseLen, parseLenF,
      satF, evalF]
  · -- a = '1000' ++ zeros (ON): t2 fires, t1 refused at bit 1
    simp [defeatA3, dnfVal, termSat, litSat, tail_fires, satOfBits, parseLen, parseLenF,
      satF, evalF]

/-- **THE REFUTATION, in Route A's exact consumed form:** the existential
the rung-one flattening transport (s = 1, w = 1) would need to fail — a
2-term DNF (terms.length = 2) with NO error point on `A3set k` — holds.
This is falsifier F-BR3-3 firing, kernel-checked. -/
theorem exists_defeating_pair (k : Nat) :
    ∃ terms : List (List Lit), terms.length = 2 ∧
      ∀ a ∈ A3set k, dnfVal terms a = satOfBits a :=
  ⟨defeatA3 k, rfl, (defeats_A3set_2 k).2⟩

/-- **THE REFUTATION, in `B5C.ResistsC`'s own form:** `ResistsC (A3set k) 2`
is FALSE for every k — the S0 frontier datum the BR3 Route-A pricing asked
to bank is a banked NEGATIVE at w = 1. -/
theorem no_resistsC_A3set_2 (k : Nat) : ¬ B5C.ResistsC (A3set k) 2 := by
  intro h
  obtain ⟨a, ha, hne⟩ := h (defeatA3 k) rfl
  exact hne ((defeats_A3set_2 k).2 a ha)

end ReceiptA3
