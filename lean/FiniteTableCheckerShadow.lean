import SlotIIAtom

/-!
# Finite table checkers at OCode grade (shadow, design only)

Uniform generalization of the eq/le/zeroPair exhibits (SlotIIAtom
S19, S25, S29, S33): a finite table is DATA, a `List Cost`, and the
checker code is built uniformly in the table by recursion on the
list. No per-table hand proof is used anywhere below.

Two uniform constructions, both over Mathlib `Nat.Partrec.Code`
(composed through `TMConstructivePoly.of_code_poly`, S29, at the end):

* Accept table: `tableCode T` on input `Nat.pair a b` outputs `0`
  iff `(a, b) ∈ T`. It is the fold, over entries, of
  `entryDistCode n0` (the S33 `eqCode` applied to the encoded input
  `pair a b` and the encoded entry `n0`, giving
  `(N - n0) + (n0 - N)`, zero iff `N = n0`), combined by `minCode`
  (`e - (e - r)`, built from S33 `subCode`).
* Reject table: `rejTableCode T` outputs `0` iff `(a, b) ∉ T`. It is
  the sum (S19 `addCode`) over entries of `neEntryCode n0`
  (`1 - min (dist) 1`, zero iff `N ≠ n0`).

Fuel honesty: every component code is run at one common fuel
`k + 1` with `k ≥ fuelBoundNat (4 * U + 4)`, where
`U = 2 * (s + C + 2)^2 + s + C + 10`, `s = a + b` is the input size
and `C = tableMeasure T = tableMaxEnc T + T.length` is the table
measure (largest encoded entry plus length). All fuel obligations
of S33 (`subCode`, `eqCode`, `addCode`) have components and slacks
at most `4 * U + 4`, so the bound is the S33 nested-pair bound at
that parameter: an explicit polynomial of degree 8 in `(s + C)`,
packaged as `tablePoly T` (a polynomial in `s` whose coefficients
depend on the fixed table through `C`). No `rfind'` search is used
and no exponential-in-table fuel occurs: `evaln` fuel here is a
depth/subcall budget dominated by the maximum obligation, not a
sum over entries. For a fixed table this is a polynomial in the
input size `a + b`, as `TMConstructivePoly` (S25) requires.

Agreement hypothesis (precise): the bridge theorems assume
`∀ c : Cost, S.Qb c = true ↔ c ∈ T` (accept) resp.
`∀ c : Cost, S.Qb c = true ↔ c ∉ T` (reject), for ALL costs `c`.
The table decides membership everywhere, with default reject
(resp. default accept) outside the listed entries. A hypothesis
that only holds on a proper subdomain does NOT yield
`TMConstructivePoly`, whose quantifier is over all costs.

TM2 grade: not claimed. The missing simulation lemma is exactly:
(M1) a uniform TM2 machine construction `T ↦ tm_T` with a
`tm2Run` characterization (verdict symbol on the output stack iff
`(a, b) ∈ T`, resp. `∉ T`) in time polynomial in `a + b + 1`, and
(M2) halt-uniqueness (step-none) for `tm_T`; then the S34 concrete
bridge (`TM2SimByOCode` instance) plus `evaln_tableCode_poly`
below would give `TM2ConstructivePoly`. Neither (M1) nor (M2) is
proved here; the OCode grade is the endpoint of this file.

No filler instance is claimed, no existence claim, no P=NP or
P≠NP claim, no circuit lower bound. The two exhibits at the end
are concrete-property checkers in the sense of zeroPair.

Axiom audit: `#print axioms` per theorem at the end. No
`native_decide` is used in this file.
-/

namespace FiniteTableCheckerShadow

open SlotIIAtom

/-! ## Table measure and the master fuel bound -/

/-- Largest encoded entry of a table: max of `Nat.pair c.1 c.2`. -/
def tableMaxEnc : List Cost → Nat
  | [] => 0
  | c :: T => max (Nat.pair c.1 c.2) (tableMaxEnc T)

/-- Table measure: largest encoded entry plus length. -/
def tableMeasure (T : List Cost) : Nat := tableMaxEnc T + T.length

/-- Master value bound at input size `s` for table `T`: dominates
the encoded input `Nat.pair a b`, every encoded entry, every entry
distance, and (through the length summand in the measure) every
reject-fold partial sum. -/
def tableU (T : List Cost) (s : Nat) : Nat :=
  2 * (s + tableMeasure T + 2) ^ 2 + s + tableMeasure T + 10

/-- The S33 nested-pair bound at parameter `M` (`pair_nested_le`). -/
def fuelBoundNat (M : Nat) : Nat := (4 * (M + 2) ^ 2 + 3) ^ 2 + M + 2

theorem fuelBoundNat_ge (M : Nat) : M ≤ fuelBoundNat M := by
  unfold fuelBoundNat
  omega

theorem fuelBoundNat_mono {M M' : Nat} (h : M ≤ M') :
    fuelBoundNat M ≤ fuelBoundNat M' := by
  unfold fuelBoundNat
  have hsq : (M + 2) ^ 2 ≤ (M' + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (4 * (M + 2) ^ 2 + 3) ^ 2 ≤ (4 * (M' + 2) ^ 2 + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- Nested-pair obligation form: components and slack all
`≤ M + 2` imply the pair expression is `≤ fuelBoundNat M`. -/
theorem pair3_le {M x y z t : Nat}
    (hx : x ≤ M + 2) (hy : y ≤ M + 2) (hz : z ≤ M + 2) (ht : t ≤ M + 2) :
    Nat.pair x (Nat.pair y z) + t ≤ fuelBoundNat M := by
  simpa [fuelBoundNat] using pair_nested_le hx hy hz ht

/-- Flat-pair obligation form, reduced to `pair3_le` at `z = 0, t = 0`. -/
theorem pair2_le {M x y : Nat} (hx : x ≤ M + 2) (hy : y ≤ M + 2) :
    Nat.pair x y ≤ fuelBoundNat M := by
  have hmono : Nat.pair x y ≤ Nat.pair x (Nat.pair y 0) :=
    pair_le_pair' le_rfl (Nat.left_le_pair y 0)
  have h3 := pair3_le hx hy (Nat.zero_le _) (Nat.zero_le _)
  omega

theorem tableMaxEnc_cons_ge (c : Cost) (T : List Cost) :
    tableMaxEnc T ≤ tableMaxEnc (c :: T) := by
  simp [tableMaxEnc]

theorem enc_le_tableMeasure {c : Cost} {T : List Cost} (hc : c ∈ T) :
    Nat.pair c.1 c.2 ≤ tableMeasure T := by
  induction T with
  | nil => simp at hc
  | cons d T ih =>
    rw [List.mem_cons] at hc
    unfold tableMeasure tableMaxEnc
    simp only [List.length_cons]
    rcases hc with rfl | hc
    · have h := le_max_left (Nat.pair c.1 c.2) (tableMaxEnc T)
      omega
    · have hih := ih hc
      unfold tableMeasure at hih
      have h := le_max_right (Nat.pair d.1 d.2) (tableMaxEnc T)
      omega

theorem tableMeasure_cons_mono (c : Cost) (T : List Cost) :
    tableMeasure T ≤ tableMeasure (c :: T) := by
  have h := tableMaxEnc_cons_ge c T
  unfold tableMeasure
  simp only [List.length_cons]
  omega

theorem tableU_mono_measure {C C' s : Nat} (h : C ≤ C') :
    2 * (s + C + 2) ^ 2 + s + C + 10 ≤ 2 * (s + C' + 2) ^ 2 + s + C' + 10 := by
  have hsq : (s + C + 2) ^ 2 ≤ (s + C' + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

theorem tableU_cons_mono (c : Cost) (T : List Cost) (s : Nat) :
    tableU T s ≤ tableU (c :: T) s :=
  tableU_mono_measure (tableMeasure_cons_mono c T)

/-- The encoded input is dominated by `tableU` at its own size. -/
theorem pair_le_tableU (T : List Cost) (a b : Nat) :
    Nat.pair a b ≤ tableU T (a + b) := by
  have h1 : Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
  have hmax : max a b ≤ a + b :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsq : (max a b + 1) ^ 2 ≤ (a + b + tableMeasure T + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  unfold tableU
  omega

/-- Every encoded entry is dominated by `tableU`. -/
theorem enc_le_tableU {c : Cost} {T : List Cost} (hc : c ∈ T) (s : Nat) :
    Nat.pair c.1 c.2 ≤ tableU T s := by
  have h := enc_le_tableMeasure hc
  unfold tableU
  omega

/-! ## Component codes: constants, pair-identity, entry distance,
min, and the single-entry reject test -/

/-- Constant code: `n ↦ n` ignoring the input, by `n` succ steps
on top of zero. -/
def constCode : Nat → Nat.Partrec.Code
  | 0 => .zero
  | n + 1 => .comp .succ (constCode n)

theorem evaln_constCode {n inp k : Nat} (hinp : inp ≤ k) (hn : n ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) (constCode n) inp = some n := by
  induction n generalizing inp with
  | zero => exact evaln_zero_of hinp
  | succ n ih =>
    exact evaln_comp_of hinp (ih hinp (by omega)) (evaln_succ_of (by omega))

/-- Identity on inputs known to be pairs: `pair a b ↦ pair a b`. -/
def idPairCode : Nat.Partrec.Code := .pair .left .right

theorem evaln_idPairCode {k a b : Nat} (h : Nat.pair a b ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) idPairCode (Nat.pair a b)
      = some (Nat.pair a b) := by
  have hl : Nat.Partrec.Code.evaln (k + 1) Nat.Partrec.Code.left (Nat.pair a b)
      = some a := by
    have hh := evaln_left_of h
    rwa [Nat.unpair_pair] at hh
  have hr : Nat.Partrec.Code.evaln (k + 1) Nat.Partrec.Code.right (Nat.pair a b)
      = some b := by
    have hh := evaln_right_of h
    rwa [Nat.unpair_pair] at hh
  exact evaln_pair_of h hl hr

/-- Entry distance test: on encoded input `N = pair a b`, returns
`(N - n0) + (n0 - N)` for the encoded entry `n0`; zero iff `N = n0`.
Uniform in the entry via the S33 `eqCode`. -/
def entryDistCode (n0 : Nat) : Nat.Partrec.Code :=
  .comp eqCode (.pair idPairCode (constCode n0))

theorem evaln_entryDistCode {U k a b n0 : Nat}
    (hk : fuelBoundNat (4 * U + 4) ≤ k)
    (hN : Nat.pair a b ≤ U) (hn0 : n0 ≤ U) :
    Nat.Partrec.Code.evaln (k + 1) (entryDistCode n0) (Nat.pair a b)
      = some ((Nat.pair a b - n0) + (n0 - Nat.pair a b)) := by
  have hNk : Nat.pair a b ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have hn0k : n0 ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have hpairc : Nat.Partrec.Code.evaln (k + 1)
      (.pair idPairCode (constCode n0)) (Nat.pair a b)
      = some (Nat.pair (Nat.pair a b) n0) :=
    evaln_pair_of hNk (evaln_idPairCode hNk) (evaln_constCode hNk hn0k)
  have heq : Nat.Partrec.Code.evaln (k + 1) eqCode
      (Nat.pair (Nat.pair a b) n0)
      = some ((Nat.pair a b - n0) + (n0 - Nat.pair a b)) := by
    apply evaln_eqCode
    · have h3 := pair2_le (M := 4 * U + 4) (x := Nat.pair a b) (y := n0)
        (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := Nat.pair a b) (y := n0 + 1)
        (z := Nat.pair a b) (t := n0 + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := Nat.pair a b + 1)
        (y := Nat.pair a b + 1) (z := Nat.pair a b + 1)
        (t := (Nat.pair a b + 1) + n0) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := n0) (y := Nat.pair a b + 1)
        (z := n0) (t := Nat.pair a b + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := n0 + 1) (y := n0 + 1)
        (z := n0 + 1) (t := (n0 + 1) + Nat.pair a b)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := Nat.pair a b - n0)
        (y := n0 - Nat.pair a b)
        (z := (Nat.pair a b - n0) + (n0 - Nat.pair a b)) (t := 0)
        (by omega) (by omega) (by omega) (by omega)
      omega
  exact evaln_comp_of hNk hpairc heq

/-- Minimum of a pair: `pair e r ↦ e - (e - r)`, from S33 `subCode`
applied twice, with the pair-identity in between. -/
def minCode : Nat.Partrec.Code :=
  .comp subCode (.pair .left (.comp subCode idPairCode))

theorem evaln_minCode {U k e r : Nat}
    (hk : fuelBoundNat (4 * U + 4) ≤ k)
    (he : e ≤ 2 * U) (hr : r ≤ 2 * U) :
    Nat.Partrec.Code.evaln (k + 1) minCode (Nat.pair e r)
      = some (e - (e - r)) := by
  have hpairk : Nat.pair e r ≤ k := by
    have h2 := pair2_le (M := 4 * U + 4) (x := e) (y := r) (by omega) (by omega)
    omega
  have hid : Nat.Partrec.Code.evaln (k + 1) idPairCode (Nat.pair e r)
      = some (Nat.pair e r) := evaln_idPairCode hpairk
  have hsub1 : Nat.Partrec.Code.evaln (k + 1) subCode (Nat.pair e r)
      = some (e - r) := by
    apply evaln_subCode
    · have h3 := pair3_le (M := 4 * U + 4) (x := e) (y := r + 1) (z := e)
        (t := r + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := e + 1) (y := e + 1) (z := e + 1)
        (t := (e + 1) + r) (by omega) (by omega) (by omega) (by omega)
      omega
  have hinner : Nat.Partrec.Code.evaln (k + 1) (.comp subCode idPairCode)
      (Nat.pair e r) = some (e - r) :=
    evaln_comp_of hpairk hid hsub1
  have hleft : Nat.Partrec.Code.evaln (k + 1) Nat.Partrec.Code.left
      (Nat.pair e r) = some e := by
    have hh := evaln_left_of hpairk
    rwa [Nat.unpair_pair] at hh
  have hpairc : Nat.Partrec.Code.evaln (k + 1)
      (.pair Nat.Partrec.Code.left (.comp subCode idPairCode)) (Nat.pair e r)
      = some (Nat.pair e (e - r)) :=
    evaln_pair_of hpairk hleft hinner
  have hsub2 : Nat.Partrec.Code.evaln (k + 1) subCode (Nat.pair e (e - r))
      = some (e - (e - r)) := by
    apply evaln_subCode
    · have h3 := pair3_le (M := 4 * U + 4) (x := e) (y := (e - r) + 1) (z := e)
        (t := (e - r) + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := e + 1) (y := e + 1) (z := e + 1)
        (t := (e + 1) + (e - r)) (by omega) (by omega) (by omega) (by omega)
      omega
  exact evaln_comp_of hpairk hpairc hsub2

/-- Single-entry reject test: `1 - min (dist) 1`; zero iff the
encoded input differs from the encoded entry `n0`. -/
def neEntryCode (n0 : Nat) : Nat.Partrec.Code :=
  .comp subCode (.pair (constCode 1)
    (.comp minCode (.pair (entryDistCode n0) (constCode 1))))

theorem evaln_neEntryCode {U k a b n0 : Nat}
    (hk : fuelBoundNat (4 * U + 4) ≤ k)
    (hN : Nat.pair a b ≤ U) (hn0 : n0 ≤ U) (hU : 1 ≤ U) :
    Nat.Partrec.Code.evaln (k + 1) (neEntryCode n0) (Nat.pair a b)
      = some (1 - (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1))) := by
  have hNk : Nat.pair a b ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have h1k : 1 ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have hdist := evaln_entryDistCode hk hN hn0
  have hdistle : (Nat.pair a b - n0) + (n0 - Nat.pair a b) ≤ 2 * U := by omega
  have hpair1 : Nat.Partrec.Code.evaln (k + 1)
      (.pair (entryDistCode n0) (constCode 1)) (Nat.pair a b)
      = some (Nat.pair ((Nat.pair a b - n0) + (n0 - Nat.pair a b)) 1) :=
    evaln_pair_of hNk hdist (evaln_constCode hNk h1k)
  have hmin := evaln_minCode hk hdistle (r := 1) (by omega)
  have hcompmin : Nat.Partrec.Code.evaln (k + 1)
      (.comp minCode (.pair (entryDistCode n0) (constCode 1))) (Nat.pair a b)
      = some (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)) :=
    evaln_comp_of hNk hpair1 hmin
  have hpair2 : Nat.Partrec.Code.evaln (k + 1)
      (.pair (constCode 1)
        (.comp minCode (.pair (entryDistCode n0) (constCode 1)))) (Nat.pair a b)
      = some (Nat.pair 1 (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1))) :=
    evaln_pair_of hNk (evaln_constCode hNk h1k) hcompmin
  have hsub : Nat.Partrec.Code.evaln (k + 1) subCode
      (Nat.pair 1 (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
        - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)))
      = some (1 - (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1))) := by
    apply evaln_subCode
    · have hm : ((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1) ≤ 1 := by omega
      have h3 := pair3_le (M := 4 * U + 4) (x := 1)
        (y := (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)) + 1) (z := 1)
        (t := (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)) + 1)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have hm : ((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1) ≤ 1 := by omega
      have h3 := pair3_le (M := 4 * U + 4) (x := 1 + 1) (y := 1 + 1) (z := 1 + 1)
        (t := (1 + 1) + (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)))
        (by omega) (by omega) (by omega) (by omega)
      omega
  exact evaln_comp_of hNk hpair2 hsub

/-! ## The uniform table codes -/

/-- Accept-table checker: fold of entry distances by `minCode`;
constant `1` (reject) on the empty table. -/
def tableCode : List Cost → Nat.Partrec.Code
  | [] => constCode 1
  | c :: T => .comp minCode (.pair (entryDistCode (Nat.pair c.1 c.2)) (tableCode T))

/-- Reject-table checker: sum of single-entry reject tests by
S19 `addCode`; constant `0` (accept) on the empty table. -/
def rejTableCode : List Cost → Nat.Partrec.Code
  | [] => constCode 0
  | c :: T => .comp addCode (.pair (neEntryCode (Nat.pair c.1 c.2)) (rejTableCode T))

theorem evaln_tableCode : ∀ (T : List Cost) (a b k : Nat),
    fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k →
    ∃ y, Nat.Partrec.Code.evaln (k + 1) (tableCode T) (Nat.pair a b) = some y
      ∧ (y = 0 ↔ (a, b) ∈ T) ∧ y ≤ tableU T (a + b) := by
  intro T
  induction T with
  | nil =>
    intro a b k hk
    have hNk : Nat.pair a b ≤ k := by
      have h1 := pair_le_tableU [] a b
      have hge := fuelBoundNat_ge (4 * tableU [] (a + b) + 4)
      omega
    have h1k : 1 ≤ k := by
      have hge := fuelBoundNat_ge (4 * tableU [] (a + b) + 4)
      omega
    refine ⟨1, evaln_constCode hNk h1k, by simp, by
      unfold tableU
      omega⟩
  | cons c T ih =>
    intro a b k hk
    have hUmono : tableU T (a + b) ≤ tableU (c :: T) (a + b) :=
      tableU_cons_mono c T (a + b)
    have hkT : fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k := by
      have hmono := fuelBoundNat_mono (M := 4 * tableU T (a + b) + 4)
        (M' := 4 * tableU (c :: T) (a + b) + 4) (by omega)
      omega
    obtain ⟨r, hr, hr0, hrle⟩ := ih a b k hkT
    have hN : Nat.pair a b ≤ tableU (c :: T) (a + b) := pair_le_tableU _ a b
    have hn0 : Nat.pair c.1 c.2 ≤ tableU (c :: T) (a + b) :=
      enc_le_tableU (by simp) _
    have hNk : Nat.pair a b ≤ k := by
      have hge := fuelBoundNat_ge (4 * tableU (c :: T) (a + b) + 4)
      omega
    have hentry := evaln_entryDistCode hk hN hn0
    have hele : (Nat.pair a b - Nat.pair c.1 c.2)
        + (Nat.pair c.1 c.2 - Nat.pair a b) ≤ 2 * tableU (c :: T) (a + b) := by
      omega
    have hpairc : Nat.Partrec.Code.evaln (k + 1)
        (.pair (entryDistCode (Nat.pair c.1 c.2)) (tableCode T)) (Nat.pair a b)
        = some (Nat.pair ((Nat.pair a b - Nat.pair c.1 c.2)
            + (Nat.pair c.1 c.2 - Nat.pair a b)) r) :=
      evaln_pair_of hNk hentry hr
    have hmin := evaln_minCode hk hele (r := r) (by omega)
    have hcomp : Nat.Partrec.Code.evaln (k + 1)
        (.comp minCode (.pair (entryDistCode (Nat.pair c.1 c.2)) (tableCode T)))
        (Nat.pair a b)
        = some (((Nat.pair a b - Nat.pair c.1 c.2)
            + (Nat.pair c.1 c.2 - Nat.pair a b))
            - (((Nat.pair a b - Nat.pair c.1 c.2)
              + (Nat.pair c.1 c.2 - Nat.pair a b)) - r)) :=
      evaln_comp_of hNk hpairc hmin
    refine ⟨((Nat.pair a b - Nat.pair c.1 c.2)
        + (Nat.pair c.1 c.2 - Nat.pair a b))
        - (((Nat.pair a b - Nat.pair c.1 c.2)
          + (Nat.pair c.1 c.2 - Nat.pair a b)) - r), hcomp, ?_, by omega⟩
    have hpairEq : (Nat.pair a b = Nat.pair c.1 c.2) ↔ (a, b) = c := by
      constructor
      · intro h
        have hh := congrArg Nat.unpair h
        simp only [Nat.unpair_pair] at hh
        simpa using hh
      · intro h
        have ha : a = c.1 := congrArg Prod.fst h
        have hb : b = c.2 := congrArg Prod.snd h
        rw [ha, hb]
    have he0 : ((Nat.pair a b - Nat.pair c.1 c.2)
        + (Nat.pair c.1 c.2 - Nat.pair a b) = 0)
        ↔ (a, b) = c := by
      constructor
      · intro h
        apply hpairEq.mp
        omega
      · intro h
        have hh : Nat.pair a b = Nat.pair c.1 c.2 := hpairEq.mpr h
        omega
    rw [List.mem_cons, ← hr0]
    constructor
    · intro hy
      by_cases hr' : r = 0
      · exact Or.inr hr'
      · exact Or.inl (he0.mp (by omega))
    · intro h
      rcases h with h | h
      · have he00 := he0.mpr h
        omega
      · omega

theorem evaln_rejTableCode : ∀ (T : List Cost) (a b k : Nat),
    fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k →
    ∃ y, Nat.Partrec.Code.evaln (k + 1) (rejTableCode T) (Nat.pair a b) = some y
      ∧ (y = 0 ↔ (a, b) ∉ T) ∧ y ≤ T.length := by
  intro T
  induction T with
  | nil =>
    intro a b k hk
    have hNk : Nat.pair a b ≤ k := by
      have h1 := pair_le_tableU [] a b
      have hge := fuelBoundNat_ge (4 * tableU [] (a + b) + 4)
      omega
    have h0k : 0 ≤ k := Nat.zero_le _
    exact ⟨0, evaln_constCode hNk h0k, by simp, le_refl 0⟩
  | cons c T ih =>
    intro a b k hk
    have hUmono : tableU T (a + b) ≤ tableU (c :: T) (a + b) :=
      tableU_cons_mono c T (a + b)
    have hkT : fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k := by
      have hmono := fuelBoundNat_mono (M := 4 * tableU T (a + b) + 4)
        (M' := 4 * tableU (c :: T) (a + b) + 4) (by omega)
      omega
    obtain ⟨r, hr, hr0, hrle⟩ := ih a b k hkT
    have hN : Nat.pair a b ≤ tableU (c :: T) (a + b) := pair_le_tableU _ a b
    have hn0 : Nat.pair c.1 c.2 ≤ tableU (c :: T) (a + b) :=
      enc_le_tableU (by simp) _
    have hNk : Nat.pair a b ≤ k := by
      have hge := fuelBoundNat_ge (4 * tableU (c :: T) (a + b) + 4)
      omega
    have hU1 : 1 ≤ tableU (c :: T) (a + b) := by
      unfold tableU
      omega
    have hne := evaln_neEntryCode hk hN hn0 hU1
    -- abbreviations for the distance and its min-with-1 form
    set d := (Nat.pair a b - Nat.pair c.1 c.2)
      + (Nat.pair c.1 c.2 - Nat.pair a b) with hd
    set x := 1 - (d - (d - 1)) with hx
    have hxle : x ≤ 1 := by omega
    have hpairc : Nat.Partrec.Code.evaln (k + 1)
        (.pair (neEntryCode (Nat.pair c.1 c.2)) (rejTableCode T)) (Nat.pair a b)
        = some (Nat.pair x r) :=
      evaln_pair_of hNk hne hr
    have haddbound : Nat.pair x (Nat.pair r (x + r)) < k + 1 := by
      have hmeas : r ≤ tableU (c :: T) (a + b) := by
        have hlen : T.length ≤ tableMeasure (c :: T) := by
          unfold tableMeasure
          simp only [List.length_cons]
          omega
        have hUge : tableMeasure (c :: T) ≤ tableU (c :: T) (a + b) := by
          unfold tableU
          omega
        omega
      have h3 := pair3_le (M := 4 * tableU (c :: T) (a + b) + 4)
        (x := x) (y := r) (z := x + r) (t := 0)
        (by omega) (by omega) (by omega) (by omega)
      omega
    have hadd : Nat.Partrec.Code.evaln (k + 1) addCode (Nat.pair x r)
        = some (x + r) := evaln_addCode _ _ _ haddbound
    have hcomp : Nat.Partrec.Code.evaln (k + 1)
        (.comp addCode (.pair (neEntryCode (Nat.pair c.1 c.2)) (rejTableCode T)))
        (Nat.pair a b) = some (x + r) :=
      evaln_comp_of hNk hpairc hadd
    refine ⟨x + r, hcomp, ?_, by simp only [List.length_cons]; omega⟩
    have hpairEq : (Nat.pair a b = Nat.pair c.1 c.2) ↔ (a, b) = c := by
      constructor
      · intro h
        have hh := congrArg Nat.unpair h
        simp only [Nat.unpair_pair] at hh
        simpa using hh
      · intro h
        have ha : a = c.1 := congrArg Prod.fst h
        have hb : b = c.2 := congrArg Prod.snd h
        rw [ha, hb]
    have hx0 : x = 0 ↔ (a, b) ≠ c := by
      constructor
      · intro h hceq
        have hh : Nat.pair a b = Nat.pair c.1 c.2 := hpairEq.mpr hceq
        omega
      · intro h
        have hd0 : d ≠ 0 := by
          intro hd0
          apply h
          apply hpairEq.mp
          omega
        omega
    constructor
    · intro hsum hmem
      rw [List.mem_cons] at hmem
      have hx00 : x = 0 := by omega
      have hr00 : r = 0 := by omega
      rcases hmem with hmem | hmem
      · exact (hx0.mp hx00) hmem
      · exact (hr0.mp hr00) hmem
    · intro hnot
      have hne1 : (a, b) ≠ c := by
        intro hceq
        apply hnot
        rw [List.mem_cons]
        exact Or.inl hceq
      have hnotT : (a, b) ∉ T := by
        intro hmem
        apply hnot
        rw [List.mem_cons]
        exact Or.inr hmem
      have hx00 : x = 0 := hx0.mpr hne1
      have hr00 : r = 0 := hr0.mpr hnotT
      omega

/-! ## The table polynomial and the `TMConstructivePoly` bridges -/

/-- The fuel polynomial for table `T`: its value at input size `s`
is `fuelBoundNat (4 * tableU T s + 4) + 1`, an explicit degree-8
expression in `s + tableMeasure T` (degree 8 in `s` for fixed `T`,
coefficients depending on the fixed table measure). -/
noncomputable def tablePoly (T : List Cost) : Polynomial Nat :=
  let C : Polynomial Nat := (tableMeasure T : Polynomial Nat)
  let U : Polynomial Nat := 2 * (Polynomial.X + C + 2) ^ 2 + Polynomial.X + C + 10
  let M : Polynomial Nat := 4 * U + 4
  (4 * (M + 2) ^ 2 + 3) ^ 2 + M + 3

theorem tablePoly_eval (T : List Cost) (s : Nat) :
    (tablePoly T).eval s = fuelBoundNat (4 * tableU T s + 4) + 1 := by
  unfold tablePoly tableU fuelBoundNat
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast,
    Nat.cast_id]
  ring

/-- Poly-fuel form of the accept-table checker (the OCode half of
an S34-style `TM2SimByOCode` instance; the TM2 machine half is the
missing lemma named in the header). -/
theorem evaln_tableCode_poly (T : List Cost) (a b : Nat) :
    ∃ y, Nat.Partrec.Code.evaln ((tablePoly T).eval (a + b)) (tableCode T)
        (Nat.pair a b) = some y ∧ (y = 0 ↔ (a, b) ∈ T) := by
  obtain ⟨y, hy, hy0, -⟩ := evaln_tableCode T a b
    (fuelBoundNat (4 * tableU T (a + b) + 4)) le_rfl
  rw [tablePoly_eval]
  exact ⟨y, hy, hy0⟩

/-- Bridge, accept form (uniform in the table): any slot whose
`Qb` agrees with membership in the accept table `T` at EVERY cost
is `TMConstructivePoly`, via `tableCode T` at fuel `tablePoly T`. -/
theorem tmConstructivePoly_of_acceptTable (S : SlotData) (T : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ T)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S (tableCode T) (tablePoly T)
  intro c
  obtain ⟨y, hy, hy0⟩ := evaln_tableCode_poly T c.1 c.2
  refine ⟨y, hy, ?_⟩
  rw [hS c]
  have heta : (c.1, c.2) = c := Prod.eta c
  rw [heta] at hy0
  exact hy0

/-- Bridge, reject form (uniform in the table): any slot whose
`Qb` agrees with nonmembership in the reject table `T` at EVERY
cost is `TMConstructivePoly`, via `rejTableCode T`. -/
theorem tmConstructivePoly_of_rejectTable (S : SlotData) (T : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ T)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S (rejTableCode T) (tablePoly T)
  intro c
  obtain ⟨y, hy, hy0, -⟩ := evaln_rejTableCode T c.1 c.2
    (fuelBoundNat (4 * tableU T (c.1 + c.2) + 4)) le_rfl
  rw [tablePoly_eval]
  refine ⟨y, hy, ?_⟩
  rw [hS c]
  have heta : (c.1, c.2) = c := Prod.eta c
  rw [heta] at hy0
  exact hy0

/-! ## Exhibits -/

/-- The generated clock-3 empty spectrum as DATA (item1_03, C1
point): the generated table `spectrumCosts empty 3` over
`codesUpTo 2` in CandidatePhaseShadow, computed by `#eval` this
loop (recorded in papers/loop_fintable_01.md), deduplicated:
`[(3, 0), (3, 1)]`. Completeness landed meanwhile in the sister
room (commit a39eea76, CandidateAttainShadow: `clock3_complete`,
the generated table exhausts all codes of size `≤ 2` at clock 3);
it is credited here, not imported or reproved in this file. The
identification `∀ c, AttainableAtClock3 c ↔ c ∈ clock3Table` is
that sister theorem composed with the deduplication above. -/
def clock3Table : List Cost := [(3, 0), (3, 1)]

/-- The C1 point is absent from the generated clock-3 table
(kernel `decide` over explicit data; matches the sister room's
`spec_clock3_C1` over the generated table). -/
theorem clock3_not_mem_32 : (3, 2) ∉ clock3Table := by decide

/-- Clock-3 exhibit: any slot whose `Qb` is membership in the
generated clock-3 table is `TMConstructivePoly`. Completeness of
the generated table (identification with the true clock-3
spectrum) is the sister room's landed `clock3_complete`
(a39eea76), credited above and NOT reproved here. -/
theorem tmConstructivePoly_clock3Table (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ clock3Table)) :
    TMConstructivePoly S :=
  tmConstructivePoly_of_acceptTable S clock3Table hS

/-- Toy size-4 spectrum slice: the sizeEvasion point `(4, 4)`
(item1_08) as a one-entry reject table. Labelled toy-spectrum
exhibit, NOT a filler and NOT a spectrum completeness claim. -/
def size4RejectTable : List Cost := [(4, 4)]

/-- Size-4 slice exhibit: any slot with `Qb c = true ↔ c ≠ (4, 4)`
is `TMConstructivePoly`, via the reject-table checker. This is a
concrete-property checker at the evasion point, in the sense of
zeroPair; no filler existence is claimed. -/
theorem tmConstructivePoly_ne44 (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ≠ (4, 4))) :
    TMConstructivePoly S := by
  apply tmConstructivePoly_of_rejectTable S size4RejectTable
  intro c
  rw [hS c]
  simp [size4RejectTable]

/-! ## Axiom audit (no `native_decide` anywhere in this file) -/

#print axioms fuelBoundNat_ge
#print axioms pair3_le
#print axioms pair2_le
#print axioms enc_le_tableMeasure
#print axioms pair_le_tableU
#print axioms evaln_constCode
#print axioms evaln_idPairCode
#print axioms evaln_entryDistCode
#print axioms evaln_minCode
#print axioms evaln_neEntryCode
#print axioms evaln_tableCode
#print axioms evaln_rejTableCode
#print axioms tablePoly_eval
#print axioms evaln_tableCode_poly
#print axioms tmConstructivePoly_of_acceptTable
#print axioms tmConstructivePoly_of_rejectTable
#print axioms clock3_not_mem_32
#print axioms tmConstructivePoly_clock3Table
#print axioms tmConstructivePoly_ne44

end FiniteTableCheckerShadow
