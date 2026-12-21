import SlotIIAtom

/-!
# Squared/product spectra shadow: kernel-verified attainments at the
# probe thresholds (sqspectra room, design/shadow only)

Attribution: `codeSize`, `evalB`/`costB`/`costB_eq_tmCost` and the code
table infrastructure are `SlotIIAtom`'s (imported, not replayed). The
gadget block (`tmCost_guard`, `tmCost_pair_zero`, `padPair`,
`rfind_query_threshold`, `pair_one_lt/le`, `gadget2b_eval_from`) is
replayed from `SquaredBoundShadow.lean` (sqbound_02/15 room, READ ONLY
there), and the product blocks (`rfindAlt`/`altQ`/`altCode` with
`rfindAlt_eval`, `towerInner`/`towerCode` with `towerCode_eval`,
`junkCode`, `pair_tmcost_add`, `rfindQuery_empty_eval`, and
`constCode`/`subFrom`/`queryTree`/`depth3Code` definitions) are replayed
from `BothCollapseShadow.lean` (collapse room, READ ONLY there), each
following the house pattern of the sister shadow files. New here:
the `gadget_k13` instance at fuel 169 (guard verified directly, not at
a family fuel `(M+2)^2`), junk-padding at input 2, tower+junk and
tower+rfind-query padding closed forms, `depth3Code` instances kernel
by `costB` decide, and the finite witness attainments
(`sqw_k8`..`sqw_k16`, `prodw_d0`..`prodw_d2`) kernel-verified by
`decide +kernel` on `costB` (single-code evaluations; direct
`OEvalnQ` kernel decide is stuck at `Nat.unpair`, as measured in
sqbound_11/13, while `evalB`-budget kernel reduction succeeds on
these instances).

DISCLOSED native chunks: none. Every theorem below is kernel
(standard trio, or no axioms for the pure `costB` decide instances);
see `#print axioms`. No maximality/exhaustiveness claim is made in
this file: the spectra maxima in `papers/loop_sqspectra_01.md` beyond
the witnessed attainments are compiled-probe data (Node/Python
replicas, labelled there), not theorems. No filler existence is
claimed, no P vs NP claim, no circuit lower bound.
-/

namespace SqSpectraShadow

open SlotIIAtom

/-- Squared clock `sq1`: `(size + input + 1)^2` (replayed definition). -/
def clockSq1 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2 + 1) ^ 2

/-- Product clock: `size * (input + 1)` (replayed definition). -/
def clockProd : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

theorem pair_eq (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

theorem eval_succ_guard {O : Nat → Bool} {F : Nat} {c : OCode}
    {z : Nat} {r : Nat × Nat} (h : OEvalnQ O (F + 1) c z = some r) :
    z ≤ F := by
  cases c <;> simp only [OEvalnQ] at h <;>
    (by_cases hz : z ≤ F
     · exact hz
     · simp [hz] at h)

/-! ## Refutation of the conjectured linear empty bound

The combined room's candidate `q <= s + x + 2*floor(sqrt(x+1)) + 2`
(for the empty oracle, at clock fuel) is false in general. The
counterexample is a wide query tree inside `prec`: with
`queryTree n` the right-nested pair tree of `n+1` query leaves
(size `2n+1`), the code `prec succ (queryTree 17)` has size 37,
and at input `16 = pair 0 4` its `prec` iterates 4 times, each
iteration evaluating all 18 query leaves of the tree at inputs
below the clock fuel (empty answers make every tree output 0, so
successive `prec` values stay 0). Empty query count is therefore
`4 * 18 = 72`, at clockSq1 fuel `(37+16+1)^2 = 2916` (resp.
clockSq0 fuel `(37+16)^2 = 2809`), while the conjectured bound
gives `37 + 16 + 2*4 + 2 = 63`. The combined room's probe
(sizes <= 5) could not see this: a wide tree needs size growing
with the leaf count, while the bound grows only with total size
plus the input. -/

theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

theorem tmCost_pair_zero (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    tmCost O F (.pair c .zero) x = tmCost O F c x := by
  cases F with
  | zero => simp [tmCost, OEvalnQ]
  | succ k =>
    by_cases hx : x ≤ k
    · cases h : OEvalnQ O (k + 1) c x with
      | none => simp [tmCost, OEvalnQ, hx, h]
      | some r =>
        obtain ⟨y, q⟩ := r
        simp [tmCost, OEvalnQ, hx, h]
    · have hg := tmCost_guard (O := O) (k := k) (c := c) (x := x) (by omega)
      rw [hg]
      simp [tmCost, OEvalnQ, hx]

def padPair : OCode → Nat → OCode
  | c, 0 => c
  | c, k + 1 => .pair (padPair c k) .zero

theorem padPair_size (c : OCode) :
    ∀ k, codeSize (padPair c k) = codeSize c + 2 * k := by
  intro k
  induction k with
  | zero => simp [padPair]
  | succ k ih =>
    simp [padPair, codeSize, ih]
    omega

theorem padPair_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    ∀ k, tmCost O F (padPair c k) x = tmCost O F c x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show tmCost O F (.pair (padPair c k) .zero) x = _
    rw [tmCost_pair_zero, ih]

def junkCode : Nat → OCode
  | 0 => .zero
  | s + 1 => .rfind' (junkCode s)

theorem codeSize_junkCode : ∀ s, codeSize (junkCode s) = s + 1 := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    show codeSize (.rfind' (junkCode s)) = s + 1 + 1
    simp [codeSize, ih]
    omega

theorem junkCode_eval_zero : ∀ (s F : Nat), 1 ≤ F →
    OEvalnQ (fun _ => false) F (junkCode s) 0 = some (0, 0) := by
  intro s
  induction s with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp [junkCode, OEvalnQ]
  | succ s ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have h1 : OEvalnQ (fun _ => false) (F' + 1) (junkCode s) 0 = some (0, 0) :=
      ih (F' + 1) (by omega)
    have e00 : Nat.pair 0 0 = 0 := rfl
    simp [junkCode, OEvalnQ, h1, e00]


theorem junkCode_eval_at_two (O : Nat → Bool) : ∀ (u F : Nat), 3 ≤ F →
    OEvalnQ O F (junkCode u) 2 = some (0, 0) := by
  intro u
  induction u with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
    have hg : (2 : Nat) ≤ F' + 2 := by omega
    simp [junkCode, OEvalnQ, hg]
  | succ u ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
    have e : Nat.pair 1 0 = 2 := rfl
    have hg : (2 : Nat) ≤ F' + 2 := by omega
    have hih := ih (F' + 3) (by omega)
    have hu2 : Nat.unpair 2 = (1, 0) := by
      rw [← show Nat.pair 1 0 = 2 from rfl]
      exact Nat.unpair_pair 1 0
    show OEvalnQ O (F' + 3) (junkCode (u + 1)) (Nat.pair 1 0)
      = some (0, 0)
    simp [junkCode, OEvalnQ, Nat.unpair_pair, e, hg, hih, hu2]

theorem pair_tmCost_some (O : Nat → Bool) (F : Nat) (c1 c2 : OCode) (x : Nat)
    (y1 q1 y2 q2 : Nat)
    (h1 : OEvalnQ O F c1 x = some (y1, q1))
    (h2 : OEvalnQ O F c2 x = some (y2, q2)) (hF : 1 ≤ F) :
    tmCost O F (.pair c1 c2) x = (F, q1 + q2) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have hx : x ≤ G := eval_succ_guard h1
  simp [tmCost, OEvalnQ, hx, h1, h2]

theorem rfind_query_threshold (T : Nat) :
    ∀ (t F a m : Nat), t < F →
      T < Nat.pair a (m + t) →
      (∀ j < t, Nat.pair a (m + j) ≤ T) →
      (∀ j ≤ t, Nat.pair a (m + j) ≤ F - j - 1) →
      OEvalnQ (fun n => decide (n ≤ T)) F (.rfind' .query)
        (Nat.pair a m) = some (m + t, t + 1) := by
  intro t
  induction t with
  | zero =>
    intro F a m hF hstop _ hguard
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    have hg0 : Nat.pair a m ≤ f := by
      have := hguard 0 (by omega)
      simp at this
      omega
    have hT : ¬ Nat.pair a m ≤ T := by
      have := hstop
      simp at this
      omega
    simp [OEvalnQ, Nat.unpair_pair, hg0, hT]
  | succ t ih =>
    intro F a m hF hstop hbefore hguard
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    have hg0 : Nat.pair a m ≤ f := by
      have := hguard 0 (by omega)
      simp at this
      omega
    have hT0 : Nat.pair a m ≤ T := by
      have := hbefore 0 (by omega)
      simpa using this
    have hrec := ih f a (m + 1) (by omega)
      (by
        have h1 : m + 1 + t = m + (t + 1) := by ring
        rw [h1]
        exact hstop)
      (by
        intro j hj
        have := hbefore (j + 1) (by omega)
        have h1 : m + 1 + j = m + (j + 1) := by ring
        rw [h1]
        exact this)
      (by
        intro j hj
        have hthis := hguard (j + 1) (by omega)
        have h1 : m + 1 + j = m + (j + 1) := by ring
        rw [h1]
        have h2 : f + 1 - (j + 1) - 1 = f - j - 1 := by omega
        rw [h2] at hthis
        exact hthis)
    simp [OEvalnQ, Nat.unpair_pair, hg0, hT0, hrec]
    congr 1
    omega

theorem pair_one_lt (j : Nat) (hj : 1 < j) :
    Nat.pair 1 j = j * j + 1 := by
  rw [pair_eq]
  simp [hj]

theorem pair_one_le (j M : Nat) (hj : j ≤ M) (hM : 2 ≤ M) :
    Nat.pair 1 j ≤ M * M + 1 := by
  by_cases hj1 : 1 < j
  · rw [pair_one_lt j hj1]
    have hmono : j * j ≤ M * M := Nat.mul_le_mul hj hj
    omega
  · have hjle1 : j ≤ 1 := by omega
    interval_cases j
    · have h1 : Nat.pair 1 0 = 2 := rfl
      rw [h1]
      nlinarith [hM]
    · have h1 : Nat.pair 1 1 = 3 := rfl
      rw [h1]
      nlinarith [hM]

def gadget2b : OCode := .rfind' (.comp .right (.rfind' .query))

theorem gadget2b_eval_from (a T M : Nat) (ha : 2 ≤ a)
    (hM : M = a * a + a) (hT : T = (M - 2) * (M - 2) + 1) :
    ∀ (d m g : Nat), m + d = M →
      (∀ j, m ≤ j → j ≤ M → Nat.pair 1 j ≤ g - (j - m) - 1) →
      OEvalnQ (fun n => decide (n ≤ T)) g gadget2b
        (Nat.pair 1 m) = some (M, d * (d + 1) / 2 + 1) := by
  have hM6 : 6 ≤ M := by
    rw [hM]
    nlinarith [ha]
  have hpairM1 : Nat.pair 1 (M - 1) = (M - 1) * (M - 1) + 1 :=
    pair_one_lt (M - 1) (by omega)
  have hpairM : Nat.pair 1 M = M * M + 1 :=
    pair_one_lt M (by omega)
  have hunpairM1 : (M - 1).unpair.2 = a := by
    have h1 : Nat.pair (a - 1) a = M - 1 := by
      rw [pair_eq, hM]
      have hlt : a - 1 < a := by omega
      simp only [hlt, if_true]
      omega
    have h2 := Nat.unpair_pair (a - 1) a
    rw [h1] at h2
    have h3 : (M - 1).unpair = (a - 1, a) := h2
    rw [h3]
  have hunpairM : M.unpair.2 = 0 := by
    have h1 : Nat.pair a 0 = M := by
      rw [pair_eq, hM]
      simp
    have h2 := Nat.unpair_pair a 0
    rw [h1] at h2
    rw [h2]
  intro d
  induction d with
  | zero =>
    intro m g hm hguard
    have hmM : m = M := by omega
    subst m
    have hg1 : 1 ≤ g := by
      have h1 := hguard M le_rfl le_rfl
      rw [hpairM] at h1
      simp at h1
      omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hinner : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        (.rfind' .query) (Nat.pair 1 M) = some (M, 1) := by
      have h := rfind_query_threshold T 0 (g' + 1) 1 M (by omega) (by
        simp only [Nat.add_zero]
        rw [hpairM, hT]
        obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith [Nat.zero_le n]) (by intro j hj; omega) (by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.add_zero, Nat.sub_zero]
        have h1 := hguard M le_rfl le_rfl
        simp at h1 ⊢
        omega)
      simpa using h
    have hgM : M ≤ g' := by
      have h1 := hguard M le_rfl le_rfl
      simp at h1
      rw [hpairM] at h1
      have hMM : M ≤ M * M := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hright : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        .right M = some (0, 0) := by
      simp [OEvalnQ, hgM, hunpairM]
    have hgouter : Nat.pair 1 M ≤ g' := by
      have h1 := hguard M le_rfl le_rfl
      simp at h1
      omega
    simp [gadget2b, OEvalnQ, Nat.unpair_pair, hgouter, hinner, hright,
      hunpairM, hgM]
  | succ d ih =>
    intro m g hm hguard
    have hg1 : 1 ≤ g := by
      have h1 := hguard (M - 1) (by omega) (by omega)
      rw [hpairM1] at h1
      have hidx : (M - 1) - m = d := by omega
      rw [hidx] at h1
      omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hinner : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        (.rfind' .query) (Nat.pair 1 m) = some (M - 1, d + 1) := by
      have h := rfind_query_threshold T d (g' + 1) 1 m (by
        have h1 := hguard (M - 1) (by omega) (by omega)
        rw [hpairM1] at h1
        have hidx : (M - 1) - m = d := by omega
        rw [hidx] at h1
        omega) (by
        have hidx : m + d = M - 1 := by omega
        rw [hidx, hpairM1, hT]
        obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith [Nat.zero_le n, show 4 <= n by omega]) (by
        intro j hj
        have hjle : m + j ≤ M - 2 := by omega
        have hle := pair_one_le (m + j) (M - 2) hjle (by omega)
        rw [hT]
        exact hle) (by
        intro j hj
        have h1 := hguard (m + j) (by omega) (by omega)
        have hidx : (m + j) - m = j := by omega
        rw [hidx] at h1
        simpa using h1)
      have hidx : m + d = M - 1 := by omega
      rw [hidx] at h
      simpa using h
    have hgM : M - 1 ≤ g' := by
      have h1 := hguard (M - 1) (by omega) (by omega)
      rw [hpairM1] at h1
      have hidx : (M - 1) - m = d := by omega
      rw [hidx] at h1
      have hMM : M - 1 ≤ (M - 1) * (M - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hright : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        .right (M - 1) = some (a, 0) := by
      simp [OEvalnQ, hgM, hunpairM1]
    have hgouter : Nat.pair 1 m ≤ g' := by
      have h1 := hguard m le_rfl (by omega)
      simp at h1
      omega
    have hrec := ih (m + 1) g' (by omega) (by
      intro j hj1 hj2
      have h1 := hguard j (by omega) hj2
      omega)
    have hrec' : OEvalnQ (fun n => decide (n ≤ T)) g'
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 (m + 1))
        = some (M, d * (d + 1) / 2 + 1) := hrec
    have ha0 : a ≠ 0 := by omega
    have hqeq : (d + 1) * (d + 2) / 2 + 1
        = (d + 1) + (d * (d + 1) / 2 + 1) := by
      have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      omega
    simp [gadget2b, OEvalnQ, Nat.unpair_pair, hgouter, hinner, hright,
      ha0, hrec', hqeq, hunpairM1, hgM]


/-- Kernel instance at the sqbound_01 gap point `k=8`: threshold `17`,
fuel `64`, input `2 = pair 1 0`, `22` queries (replayed proof pattern). -/
theorem gadget_k8 :
    tmCost (fun n => decide (n ≤ 17)) 64 gadget2b 2 = (64, 22) := by
  have heval := gadget2b_eval_from 2 17 6 (by norm_num) rfl rfl 6 0 64
    (by norm_num) (by
      intro j hj1 hj2
      interval_cases j <;> decide)
  show tmCost (fun n => decide (n ≤ 17)) 64 gadget2b (Nat.pair 1 0) = (64, 22)
  simp [tmCost, heval]

theorem gadget_k8_clock : clockSq1 (gadget2b, 2) = 64 := by decide

/-- Kernel instance at `k=13` (not a family fuel): `a=3`, `M=12`,
threshold `101`, fuel `169`, padded by `pair` with `junkCode 3`
(size `10`) at input `2`, attaining `79` queries. The guard is
`pair 1 j ≤ 169 - j - 1` for `j ≤ 12`, from `pair_one_le`. -/
theorem gadget_k13 :
    tmCost (fun n => decide (n ≤ 101)) 169 (.pair gadget2b (junkCode 3)) 2
      = (169, 79) := by
  have heval := gadget2b_eval_from 3 101 12 (by norm_num) rfl rfl 12 0 169
    (by omega) (by
      intro j hj1 hj2
      have hle := pair_one_le j 12 hj2 (by norm_num)
      simp only [Nat.sub_zero]
      omega)
  have hpair102 : Nat.pair 1 0 = 2 := rfl
  rw [hpair102] at heval
  have hjunk := junkCode_eval_at_two (fun n => decide (n ≤ 101)) 3 169 (by norm_num)
  have h := pair_tmCost_some (fun n => decide (n ≤ 101)) 169 gadget2b
    (junkCode 3) 2 12 (12 * (12 + 1) / 2 + 1) 0 0 heval hjunk (by norm_num)
  rw [h]

theorem gadget_k13_clock : clockSq1 ((.pair gadget2b (junkCode 3)), 2) = 169 := by
  decide

/-- Kernel instance at the family point `k=14` (`a=3`, `M=12`): padded
by three `padPair` layers (size `11`) at input `2`, fuel `196`,
attaining `79` queries. -/
theorem gadget_k14 :
    tmCost (fun n => decide (n ≤ 101)) 196 (padPair gadget2b 3) 2
      = (196, 79) := by
  rw [padPair_tmCost]
  have heval := gadget2b_eval_from 3 101 12 (by norm_num) rfl rfl 12 0 196
    (by omega) (by
      intro j hj1 hj2
      have hle := pair_one_le j 12 hj2 (by norm_num)
      simp only [Nat.sub_zero]
      omega)
  have hpair102 : Nat.pair 1 0 = 2 := rfl
  rw [hpair102] at heval
  simp [tmCost, heval]

theorem gadget_k14_clock : clockSq1 ((padPair gadget2b 3), 2) = 196 := by
  decide

def rfindAlt : Nat → OCode
  | 0 => .rfind' .query
  | d + 1 => .rfind' (.prec (rfindAlt d) .query)

def altQ : Nat → Nat
  | 0 => 2
  | d + 1 => 3 * altQ d + 1

def altCode (d : Nat) : OCode := .comp .succ (rfindAlt d)

theorem codeSize_rfindAlt : ∀ d, codeSize (rfindAlt d) = 3 * d + 2 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.rfind' (.prec (rfindAlt d) .query)) = 3 * (d + 1) + 2
    simp [codeSize, ih]
    omega

theorem codeSize_altCode (d : Nat) : codeSize (altCode d) = 3 * d + 4 := by
  simp [altCode, codeSize, codeSize_rfindAlt]
  omega

theorem altQ_formula : ∀ d, altQ d = (5 * 3 ^ d - 1) / 2 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    show 3 * altQ d + 1 = (5 * 3 ^ (d + 1) - 1) / 2
    rw [ih, h3]
    have hmod : 3 ^ d % 2 = 1 := by
      have h := Nat.pow_mod 3 d 2
      simp at h
      exact h
    omega

theorem rfindAlt_eval : ∀ (d F : Nat), 3 * d + 3 ≤ F →
    OEvalnQ (fun n => decide (n = 0)) F (rfindAlt d) 0
      = some (1, altQ d) := by
  intro d
  induction d with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
    have e00 : Nat.pair 0 0 = 0 := rfl
    have e01 : Nat.pair 0 1 = 1 := rfl
    have g1 : (1 : Nat) ≤ F' + 1 := by omega
    simp [rfindAlt, OEvalnQ, e00, e01, altQ, g1]; decide
  | succ d ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
    have ih3 : OEvalnQ (fun n => decide (n = 0)) (F' + 3) (rfindAlt d) 0
        = some (1, altQ d) := ih (F' + 3) (by omega)
    have ih2 : OEvalnQ (fun n => decide (n = 0)) (F' + 2) (rfindAlt d) 0
        = some (1, altQ d) := ih (F' + 2) (by omega)
    have ih1 : OEvalnQ (fun n => decide (n = 0)) (F' + 1) (rfindAlt d) 0
        = some (1, altQ d) := ih (F' + 1) (by omega)
    have hprec3 : OEvalnQ (fun n => decide (n = 0)) (F' + 3)
        (.prec (rfindAlt d) .query) (Nat.pair 0 0) = some (1, altQ d) := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      simp [OEvalnQ, ih3, e00]
    have hprec1 : OEvalnQ (fun n => decide (n = 0)) (F' + 2)
        (.prec (rfindAlt d) .query) (Nat.pair 0 1)
        = some (0, altQ d + altQ d + 1) := by
      have hrec0 : OEvalnQ (fun n => decide (n = 0)) (F' + 1)
          (.prec (rfindAlt d) .query) (Nat.pair 0 0) = some (1, altQ d) := by
        have e00 : Nat.pair 0 0 = 0 := rfl
        simp [OEvalnQ, ih1, e00]
      have hcg : OEvalnQ (fun n => decide (n = 0)) (F' + 2) .query
          (Nat.pair 0 (Nat.pair 0 1)) = some (0, 1) := by
        have e1 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
        rw [e1]
        have hg : (1 : Nat) ≤ F' + 1 := by omega
        simp [OEvalnQ, hg]
      have g1 : (1 : Nat) ≤ F' + 1 := by omega
      have e01 : Nat.pair 0 1 = 1 := rfl
      have g2 : Nat.pair 0 1 ≤ F' + 1 := by
        have e01 : Nat.pair 0 1 = 1 := rfl
        omega
      have g0F : Nat.pair 0 0 ≤ F' := by
        have e00 : Nat.pair 0 0 = 0 := rfl
        omega
      have g3 : Nat.pair 0 (Nat.pair 0 1) ≤ F' + 1 := by
        have e1 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
        omega
      have hne : Nat.pair 0 (Nat.pair 0 1) ≠ 0 := by decide
      simp [OEvalnQ, ih1, ih2, hrec0, hcg, g1, g2, g0F, g3, hne]
    have hfin : OEvalnQ (fun n => decide (n = 0)) (F' + 3)
        (.rfind' (.prec (rfindAlt d) .query)) (Nat.pair 0 0)
        = some (1, altQ d + (altQ d + altQ d + 1)) := by
      have g1 : (1 : Nat) ≤ F' + 1 := by omega
      have g0 : Nat.pair 0 0 ≤ F' + 2 := by
        have e00 : Nat.pair 0 0 = 0 := rfl
        omega
      have g2 : Nat.pair 0 1 ≤ F' + 1 := by
        have e01 : Nat.pair 0 1 = 1 := rfl
        omega
      simp [OEvalnQ, hprec3, hprec1, g1, g0, g2, ← Nat.add_assoc]
    show OEvalnQ (fun n => decide (n = 0)) (F' + 3)
      (.rfind' (.prec (rfindAlt d) .query)) (Nat.pair 0 0)
      = some (1, altQ (d + 1))
    rw [hfin]
    have hq : altQ (d + 1) = altQ d + (altQ d + altQ d + 1) := by
      simp only [altQ]
      omega
    rw [hq]

theorem altCode_tmcost (d : Nat) :
    tmCost (fun n => decide (n = 0)) (3 * d + 4) (altCode d) 0
      = (3 * d + 4, altQ d) := by
  have h := rfindAlt_eval d (3 * d + 4) (by omega)
  simp [tmCost, altCode, OEvalnQ, h]


theorem altQ_table :
    altQ 0 = 2 ∧ altQ 1 = 7 ∧ altQ 2 = 22 ∧ altQ 3 = 67 ∧ altQ 4 = 202
      ∧ altQ 5 = 607 ∧ altQ 6 = 1822 ∧ altQ 7 = 5467 ∧ altQ 8 = 16402
      ∧ altQ 9 = 49207 ∧ altQ 10 = 147622 ∧ altQ 11 = 442867
      ∧ altQ 12 = 1328602 := by
  decide

theorem altCode_clockProd (d : Nat) :
    clockProd ((altCode d), 0) = 3 * d + 4 := by
  show codeSize (altCode d) * (0 + 1) = 3 * d + 4
  rw [codeSize_altCode]
  simp

def towerInner : Nat → OCode
  | 0 => .prec .query .query
  | d + 1 => .prec .succ (towerInner d)

def towerCode (d : Nat) : OCode :=
  .rfind' (.comp .right (.rfind' (towerInner d)))

theorem codeSize_towerInner : ∀ d, codeSize (towerInner d) = 2 * d + 3 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.prec .succ (towerInner d)) = 2 * (d + 1) + 3
    simp [codeSize, ih]
    omega

theorem codeSize_towerCode (d : Nat) : codeSize (towerCode d) = 2 * d + 7 := by
  simp [towerCode, codeSize, codeSize_towerInner]
  omega

theorem towerInner_at_zero : ∀ (t F : Nat), 1 ≤ F →
    OEvalnQ (fun _ => false) F (towerInner (t + 1)) 0 = some (1, 0) := by
  intro t F hF
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := rfl
  show OEvalnQ (fun _ => false) (F' + 1) (towerInner (t + 1)) (Nat.pair 0 0)
    = some (1, 0)
  simp [towerInner, OEvalnQ, e00]

theorem towerInner_at_one : ∀ (t F : Nat), 2 ≤ F →
    OEvalnQ (fun _ => false) F (towerInner t) (Nat.pair 0 1) = some (0, 3) := by
  intro t
  induction t with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
    have e01 : Nat.pair 0 1 = 1 := rfl
    have g1 : Nat.pair 0 1 ≤ F' + 1 := by omega
    have g0 : Nat.pair 0 0 ≤ F' := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      omega
    have ecg : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl
    have hf : OEvalnQ (fun _ => false) (F' + 2) .query 0 = some (0, 1) := by
      simp [OEvalnQ]
    have hrec : OEvalnQ (fun _ => false) (F' + 1) (.prec .query .query)
        (Nat.pair 0 0) = some (0, 1) := by
      have hf1 : OEvalnQ (fun _ => false) (F' + 1) .query 0 = some (0, 1) := by
        simp [OEvalnQ]
      simp [OEvalnQ, hf1, g0]
    have hcg : OEvalnQ (fun _ => false) (F' + 2) .query
        (Nat.pair 0 (Nat.pair 0 0)) = some (0, 1) := by
      rw [ecg]
      simp [OEvalnQ]
    simp [towerInner, OEvalnQ, hf, hrec, hcg, g1, g0, ecg]
  | succ t ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
    have ihF : OEvalnQ (fun _ => false) (F' + 1 + 1) (towerInner t)
        (Nat.pair 0 (Nat.pair 0 1)) = some (0, 3) := ih (F' + 1 + 1) (by omega)
    have ih0 : OEvalnQ (fun _ => false) (F' + 1) (.prec .succ (towerInner t))
        (Nat.pair 0 0) = some (1, 0) := towerInner_at_zero t (F' + 1) (by omega)
    have hf : OEvalnQ (fun _ => false) (F' + 2) .succ 0 = some (1, 0) := by
      simp [OEvalnQ]
    have e01 : Nat.pair 0 1 = 1 := rfl
    have g1 : Nat.pair 0 1 ≤ F' + 1 := by omega
    have g0 : Nat.pair 0 0 ≤ F' := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      omega
    have gcg : Nat.pair 0 (Nat.pair 0 1) ≤ F' + 1 := by
      have e1 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
      omega
    have e00 : Nat.pair 0 0 = 0 := rfl
    simp only [towerInner, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hf, ih0, ihF, g1, g0, gcg, e00] <;> simp [e00]
    exact ihF

theorem towerInner_at_two : ∀ (t F : Nat), 5 ≤ F →
    OEvalnQ (fun _ => false) F (towerInner t) (Nat.pair 0 2)
      = some (0, 3 * t + 5) := by
  intro t
  induction t with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
    have ih1 : OEvalnQ (fun _ => false) (F' + 4) (.prec .query .query)
        (Nat.pair 0 1) = some (0, 3) := towerInner_at_one 0 (F' + 4) (by omega)
    have hf : OEvalnQ (fun _ => false) (F' + 5) .query 0 = some (0, 1) := by
      simp [OEvalnQ]
    have hcg : OEvalnQ (fun _ => false) (F' + 5) .query
        (Nat.pair 0 (Nat.pair 1 0)) = some (0, 1) := by
      have ecg : Nat.pair 0 (Nat.pair 1 0) = 4 := rfl
      rw [ecg]
      have hg4 : (4 : Nat) ≤ F' + 4 := by omega
      simp [OEvalnQ, hg4]
    have e01 : Nat.pair 0 1 = 1 := rfl
    have e02 : Nat.pair 0 2 = 4 := rfl
    have g2 : Nat.pair 0 2 ≤ F' + 4 := by omega
    have g1 : Nat.pair 0 1 ≤ F' + 3 := by omega
    show OEvalnQ (fun _ => false) (F' + 5) (.prec .query .query) (Nat.pair 0 2)
      = some (0, 5)
    unfold OEvalnQ
    simp only [Nat.unpaired, Nat.unpair_pair, hf, ih1, hcg, g2, g1]
    show ((guard True : Option Unit).bind fun _ =>
      (some (0, 1)).bind fun _base =>
      (OEvalnQ (fun _ => false) (F' + 4) (.prec .query .query)
        (Nat.pair 0 1)).bind fun i =>
      (OEvalnQ (fun _ => false) (F' + 5) .query
        (Nat.pair 0 (Nat.pair 1 i.1))).bind fun z =>
      some (z.1, _base.2 + i.2 + z.2)) = some (0, 5)
    simp only [ih1, hcg, Option.bind_some] <;> rfl
  | succ t ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
    have ihF : OEvalnQ (fun _ => false) (F' + 5) (towerInner t)
        (Nat.pair 0 (Nat.pair 1 0)) = some (0, 3 * t + 5) :=
      ih (F' + 5) (by omega)
    have ih1 : OEvalnQ (fun _ => false) (F' + 4) (.prec .succ (towerInner t))
        (Nat.pair 0 1) = some (0, 3) := towerInner_at_one (t + 1) (F' + 4) (by omega)
    have hf : OEvalnQ (fun _ => false) (F' + 5) .succ 0 = some (1, 0) := by
      simp [OEvalnQ]
    have e01 : Nat.pair 0 1 = 1 := rfl
    have e02 : Nat.pair 0 2 = 4 := rfl
    have e120 : Nat.pair 1 0 = 2 := rfl
    have g2 : Nat.pair 0 2 ≤ F' + 4 := by omega
    have g1 : Nat.pair 0 1 ≤ F' + 3 := by omega
    have gcg : Nat.pair 0 (Nat.pair 1 0) ≤ F' + 4 := by
      have e1 : Nat.pair 0 (Nat.pair 1 0) = 4 := rfl
      omega
    show OEvalnQ (fun _ => false) (F' + 5) (.prec .succ (towerInner t))
      (Nat.pair 0 2) = some (0, 3 * (t + 1) + 5)
    unfold OEvalnQ
    simp only [Nat.unpaired, Nat.unpair_pair, hf, ih1, ihF, g2, g1, gcg]
    show ((guard True : Option Unit).bind fun _ =>
      (some (1, 0)).bind fun _base =>
      (OEvalnQ (fun _ => false) (F' + 4) (.prec .succ (towerInner t))
        (Nat.pair 0 1)).bind fun i =>
      (OEvalnQ (fun _ => false) (F' + 5) (towerInner t)
        (Nat.pair 0 (Nat.pair 1 i.1))).bind fun z =>
      some (z.1, _base.2 + i.2 + z.2)) = some (0, 3 * (t + 1) + 5)
    simp only [ih1, ihF, Option.bind_some] <;> simp
    try simp only [Option.some.injEq, Prod.mk.injEq]
    omega

theorem towerCode_eval : ∀ (t F : Nat), 2 * t + 9 ≤ F →
    OEvalnQ (fun _ => false) F (towerCode (t + 1)) 0 = some (2, 3 * t + 14) := by
  intro t F hF
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 * t + 9 := ⟨F - (2 * t + 9), by omega⟩
  have hTI0 : OEvalnQ (fun _ => false) (F' + 2 * t + 9) (towerInner (t + 1)) 0
      = some (1, 0) := towerInner_at_zero t _ (by omega)
  have hTI1a : OEvalnQ (fun _ => false) (F' + 2 * t + 8) (towerInner (t + 1))
      (Nat.pair 0 1) = some (0, 3) := towerInner_at_one (t + 1) _ (by omega)
  have hTI2 : OEvalnQ (fun _ => false) (F' + 2 * t + 7) (towerInner (t + 1))
      (Nat.pair 0 2) = some (0, 3 * t + 8) := by
    have h := towerInner_at_two (t + 1) (F' + 2 * t + 7) (by omega)
    calc OEvalnQ (fun _ => false) (F' + 2 * t + 7) (towerInner (t + 1))
          (Nat.pair 0 2)
        = some (0, 3 * (t + 1) + 5) := h
      _ = some (0, 3 * t + 8) := by congr 1 <;> omega
  have hu1 : Nat.unpair 1 = (0, 1) := by
    rw [← show Nat.pair 0 1 = 1 from rfl]
    exact Nat.unpair_pair 0 1
  have hu2 : Nat.unpair 2 = (1, 0) := by
    rw [← show Nat.pair 1 0 = 2 from rfl]
    exact Nat.unpair_pair 1 0
  have e01 : Nat.pair 0 1 = 1 := rfl
  have e02 : Nat.pair 0 2 = 4 := rfl
  have g00 : Nat.pair 0 0 ≤ F' + 2 * t + 8 := by
    have e00 : Nat.pair 0 0 = 0 := rfl
    omega
  have g01 : Nat.pair 0 1 ≤ F' + 2 * t + 7 := by omega
  have g02 : Nat.pair 0 2 ≤ F' + 2 * t + 6 := by omega
  have g1F : (1 : Nat) ≤ F' + 2 * t + 8 := by omega
  have g2F : (2 : Nat) ≤ F' + 2 * t + 6 := by omega
  have hcf0 : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
      (.comp .right (.rfind' (towerInner (t + 1)))) 0 = some (1, 3) := by
    have hinner : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
        (.rfind' (towerInner (t + 1))) 0 = some (1, 3) := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      simp [OEvalnQ, hTI0, hTI1a, e00, g00, g01]
    simp [OEvalnQ, hinner, hu1, g1F]
  have hcf1 : OEvalnQ (fun _ => false) (F' + 2 * t + 8)
      (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 1)
      = some (1, 3) := by
    have hinner : OEvalnQ (fun _ => false) (F' + 2 * t + 8)
        (.rfind' (towerInner (t + 1))) (Nat.pair 0 1) = some (1, 3) := by
      simp [OEvalnQ, hTI1a, g01]
    simp [OEvalnQ, hinner, hu1, g1F, g01]
  have hcf2 : OEvalnQ (fun _ => false) (F' + 2 * t + 7)
      (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 2)
      = some (0, 3 * t + 8) := by
    have hinner : OEvalnQ (fun _ => false) (F' + 2 * t + 7)
        (.rfind' (towerInner (t + 1))) (Nat.pair 0 2) = some (2, 3 * t + 8) := by
      simp [OEvalnQ, hTI2, g02]
    simp [OEvalnQ, hinner, hu2, g2F, g02]
  show OEvalnQ (fun _ => false) (F' + 2 * t + 9) (towerCode (t + 1))
    (Nat.pair 0 0) = some (2, 3 * t + 14)
  cases hf0 : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
      (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 0) with
  | none =>
    have hcf0' : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
        (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 0)
        = some (1, 3) := hcf0
    rw [hf0] at hcf0'
    simp at hcf0'
  | some pf0 =>
    obtain ⟨y0, q0⟩ := pf0
    cases hf1 : OEvalnQ (fun _ => false) (F' + 2 * t + 8)
        (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 1) with
    | none => rw [hf1] at hcf1; simp at hcf1
    | some pf1 =>
      obtain ⟨y1, q1⟩ := pf1
      cases hf2 : OEvalnQ (fun _ => false) (F' + 2 * t + 7)
          (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 2) with
      | none => rw [hf2] at hcf2; simp at hcf2
      | some pf2 =>
        obtain ⟨y2, q2⟩ := pf2
        have h0 : y0 = 1 ∧ q0 = 3 := by
          have h0eq : (some (y0, q0) : Option (Nat × Nat)) = some (1, 3) := by
            rw [← hf0]; exact hcf0
          simpa using h0eq
        have h1 : 1 = y1 ∧ 3 = q1 := by
          rw [hcf1] at hf1; simp at hf1; exact hf1
        have h2 : 0 = y2 ∧ 3 * t + 8 = q2 := by
          rw [hcf2] at hf2; simp at hf2; exact hf2
        obtain ⟨rfl, rfl⟩ := h0
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        simp [towerCode, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hf0, hf1, hf2, g00, g01, g02] <;> try simp only [Option.some.injEq, Prod.mk.injEq]
        omega

theorem towerCode_tmcost : ∀ (t F : Nat), 2 * t + 9 ≤ F →
    tmCost (fun _ => false) F (towerCode (t + 1)) 0 = (F, 3 * t + 14) := by
  intro t F hF
  have h := towerCode_eval t F hF
  simp [tmCost, h]

theorem pair_tmcost_add (F : Nat) (hF : 1 ≤ F) (c1 c2 : OCode)
    (q1 q2 y1 y2 : Nat)
    (h1 : OEvalnQ (fun _ => false) F c1 0 = some (y1, q1))
    (h2 : OEvalnQ (fun _ => false) F c2 0 = some (y2, q2)) :
    tmCost (fun _ => false) F (.pair c1 c2) 0 = (F, q1 + q2) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  simp [tmCost, OEvalnQ, h1, h2]

theorem rfindQuery_empty_eval (F : Nat) (hF : 1 ≤ F) :
    OEvalnQ (fun _ => false) F (.rfind' .query) 0 = some (0, 1) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := by unfold Nat.pair; split <;> omega
  simp only [OEvalnQ, e00]
  simp [e00]


/-- Tower padded with junk at input `0`: size and clock value
`2t + u + 11`, queries `3t + 14` (junk contributes `0`). -/
theorem tower_junk_tmcost (t u : Nat) :
    tmCost (fun _ => false) (2 * t + u + 11)
      (.pair (towerCode (t + 1)) (junkCode u)) 0 = (2 * t + u + 11, 3 * t + 14) := by
  have h1 := towerCode_eval t (2 * t + u + 11) (by omega)
  have h2 := junkCode_eval_zero u (2 * t + u + 11) (by omega)
  have h := pair_tmcost_add (2 * t + u + 11) (by omega) _ _ _ _ _ _ h1 h2
  rw [h]

theorem tower_junk_clockProd (t u : Nat) :
    clockProd ((.pair (towerCode (t + 1)) (junkCode u)), 0) = 2 * t + u + 11 := by
  show codeSize (.pair (towerCode (t + 1)) (junkCode u)) * (0 + 1) = 2 * t + u + 11
  simp only [codeSize, codeSize_towerCode, codeSize_junkCode, Nat.mul_one]
  omega

/-- Tower paired with `rfind' query` at input `0`: size and clock
value `2t + 12`, queries `3t + 15`. -/
theorem tower_rfQuery_tmcost (t : Nat) :
    tmCost (fun _ => false) (2 * t + 12)
      (.pair (towerCode (t + 1)) (.rfind' .query)) 0 = (2 * t + 12, 3 * t + 15) := by
  have h1 := towerCode_eval t (2 * t + 12) (by omega)
  have h2 := rfindQuery_empty_eval (2 * t + 12) (by omega)
  have h := pair_tmcost_add (2 * t + 12) (by omega) _ _ _ _ _ _ h1 h2
  rw [h]

theorem tower_rfQuery_clockProd (t : Nat) :
    clockProd ((.pair (towerCode (t + 1)) (.rfind' .query)), 0) = 2 * t + 12 := by
  show codeSize (.pair (towerCode (t + 1)) (.rfind' .query)) * (0 + 1) = 2 * t + 12
  simp only [codeSize, codeSize_towerCode, Nat.mul_one]
  omega

/-- Unpadded tower at its own size (odd clock values `2t + 9`):
queries `3t + 14` at input `0`. -/
theorem tower_clockProd (t : Nat) :
    clockProd ((towerCode (t + 1)), 0) = 2 * t + 9 := by
  show codeSize (towerCode (t + 1)) * (0 + 1) = 2 * t + 9
  rw [codeSize_towerCode]
  omega

def constCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .comp .succ (constCode n)

theorem codeSize_constCode : ∀ n, codeSize (constCode n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show codeSize (.comp .succ (constCode n)) = 2 * (n + 1) + 1
    simp [codeSize, ih]
    omega

def subFrom : Nat → OCode
  | 0 => .prec .zero .zero
  | T + 1 => .prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))

theorem codeSize_subFrom : ∀ T, codeSize (subFrom T) = 2 * T * T + 8 * T + 3 := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    show codeSize (.prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right))))
      = 2 * (T + 1) * (T + 1) + 8 * (T + 1) + 3
    simp [codeSize, codeSize_constCode, ih]
    ring

def queryTree : Nat → OCode
  | 0 => .query
  | n + 1 => .pair .query (queryTree n)

theorem codeSize_queryTree : ∀ n, codeSize (queryTree n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show codeSize (.pair .query (queryTree n)) = 2 * (n + 1) + 1
    simp [codeSize, ih]
    omega

def depth3Code : Nat → OCode
  | T => .prec (.rfind' (.pair (subFrom T) (.prec .succ (queryTree 3)))) .query

theorem codeSize_depth3Code : ∀ T,
    codeSize (depth3Code T) = 2 * T * T + 8 * T + 16 := by
  intro T
  show codeSize (.prec (.rfind' (.pair (subFrom T)
    (.prec .succ (queryTree 3)))) .query) = 2 * T * T + 8 * T + 16
  simp [codeSize, codeSize_subFrom, codeSize_queryTree]
  ring


set_option maxRecDepth 100000 in
/-- Kernel `costB` decide instance: `depth3Code 0` at its size fuel. -/
theorem depth3Code0_costB :
    costB (fun _ => false) 16 (depth3Code 0) 0 = (16, 4) := by
  decide +kernel

theorem depth3Code0_tmCost :
    tmCost (fun _ => false) 16 (depth3Code 0) 0 = (16, 4) := by
  rw [← costB_eq_tmCost]; exact depth3Code0_costB

set_option maxRecDepth 100000 in
/-- Kernel `costB` decide instance: `depth3Code 2` at its size fuel. -/
theorem depth3Code2_costB :
    costB (fun _ => false) 40 (depth3Code 2) 0 = (40, 12) := by
  decide +kernel

theorem depth3Code2_tmCost :
    tmCost (fun _ => false) 40 (depth3Code 2) 0 = (40, 12) := by
  rw [← costB_eq_tmCost]; exact depth3Code2_costB

set_option maxRecDepth 100000 in
/-- Kernel failure instance: `depth3Code 3` (size `58`) does not
evaluate successfully at fuel `58`, input `0` (`evalB` decide, then
the `evalB`/`OEvalnQ` agreement). This is the guard wall at own-size
fuel recorded in the probe table. -/
theorem depth3Code3_none :
    OEvalnQ (fun _ => false) 58 (depth3Code 3) 0 = none := by
  have hB : evalB (fun _ => false) (58 + codeSize (depth3Code 3) + 1) 58
      (depth3Code 3) 0 = none := by
    decide +kernel
  have h := evalB_eq_OEvalnQ (fun _ => false)
    (58 + codeSize (depth3Code 3) + 1) 58 (depth3Code 3) 0 (by omega)
  rw [hB] at h
  exact h.symm


/-! ## Finite empty witness attainments (kernel `costB` decide)

Each code below is the maximum attainer over its size class in the
compiled exhaustive probe (`papers/loop_sqspectra_01.md`, Node
replica of `OEvalnQ`); the theorems here kernel-verify only the
single-code attainment (fuel, queries), at the clock representation
displayed. No maximality is claimed kernel-side. -/

set_option maxRecDepth 100000 in
theorem sqw_k8_costB : costB (fun _ => false) 64
    (.rfind' (.prec .query (.prec .succ .query))) 1 = (64, 8) := by
  decide +kernel

theorem sqw_k8 : tmCost (fun _ => false) 64
    (.rfind' (.prec .query (.prec .succ .query))) 1 = (64, 8) := by
  rw [← costB_eq_tmCost]; exact sqw_k8_costB

theorem sqw_k8_clock :
    clockSq1 ((.rfind' (.prec .query (.prec .succ .query))), 1) = 64 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k9_costB : costB (fun _ => false) 81
    (.rfind' (.comp .right (.rfind' (.prec .query .query)))) 1 = (81, 8) := by
  decide +kernel

theorem sqw_k9 : tmCost (fun _ => false) 81
    (.rfind' (.comp .right (.rfind' (.prec .query .query)))) 1 = (81, 8) := by
  rw [← costB_eq_tmCost]; exact sqw_k9_costB

theorem sqw_k9_clock :
    clockSq1 ((.rfind' (.comp .right (.rfind' (.prec .query .query)))), 1) = 81 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k10_costB : costB (fun _ => false) 100
    (.rfind' (.comp (.rfind' (.prec (.rfind' .query) .query)) .right)) 1
    = (100, 21) := by
  decide +kernel

theorem sqw_k10 : tmCost (fun _ => false) 100
    (.rfind' (.comp (.rfind' (.prec (.rfind' .query) .query)) .right)) 1
    = (100, 21) := by
  rw [← costB_eq_tmCost]; exact sqw_k10_costB

theorem sqw_k10_clock :
    clockSq1 ((.rfind' (.comp (.rfind' (.prec (.rfind' .query) .query)) .right)), 1)
    = 100 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k11_costB : costB (fun _ => false) 121
    (.rfind' (.comp (.rfind' (.prec (.prec .query .succ) .query)) .right)) 1
    = (121, 29) := by
  decide +kernel

theorem sqw_k11 : tmCost (fun _ => false) 121
    (.rfind' (.comp (.rfind' (.prec (.prec .query .succ) .query)) .right)) 1
    = (121, 29) := by
  rw [← costB_eq_tmCost]; exact sqw_k11_costB

theorem sqw_k11_clock :
    clockSq1 ((.rfind' (.comp (.rfind' (.prec (.prec .query .succ) .query)) .right)), 1)
    = 121 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k12_costB : costB (fun _ => false) 144
    (.rfind' (.comp (.rfind' (.prec (.rfind' (.prec .query .query)) .query)) .right)) 1
    = (144, 37) := by
  decide +kernel

theorem sqw_k12 : tmCost (fun _ => false) 144
    (.rfind' (.comp (.rfind' (.prec (.rfind' (.prec .query .query)) .query)) .right)) 1
    = (144, 37) := by
  rw [← costB_eq_tmCost]; exact sqw_k12_costB

theorem sqw_k12_clock :
    clockSq1 ((.rfind' (.comp (.rfind' (.prec (.rfind' (.prec .query .query)) .query)) .right)), 1)
    = 144 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k13_costB : costB (fun _ => false) 169
    (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query))))) 2
    = (169, 35) := by
  decide +kernel

theorem sqw_k13 : tmCost (fun _ => false) 169
    (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query))))) 2
    = (169, 35) := by
  rw [← costB_eq_tmCost]; exact sqw_k13_costB

theorem sqw_k13_clock :
    clockSq1 ((.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query))))), 2)
    = 169 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k14_costB : costB (fun _ => false) 196
    (.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .query)) 3
    = (196, 44) := by
  decide +kernel

theorem sqw_k14 : tmCost (fun _ => false) 196
    (.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .query)) 3
    = (196, 44) := by
  rw [← costB_eq_tmCost]; exact sqw_k14_costB

theorem sqw_k14_clock :
    clockSq1 ((.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .query)), 3)
    = 196 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k15_costB : costB (fun _ => false) 225
    (.prec .right (.prec .succ (.prec (.prec .query .query) .query))) 5
    = (225, 49) := by
  decide +kernel

theorem sqw_k15 : tmCost (fun _ => false) 225
    (.prec .right (.prec .succ (.prec (.prec .query .query) .query))) 5
    = (225, 49) := by
  rw [← costB_eq_tmCost]; exact sqw_k15_costB

theorem sqw_k15_clock :
    clockSq1 ((.prec .right (.prec .succ (.prec (.prec .query .query) .query))), 5)
    = 225 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k16_costB : costB (fun _ => false) 256
    (.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .left)) 5
    = (256, 72) := by
  decide +kernel

theorem sqw_k16 : tmCost (fun _ => false) 256
    (.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .left)) 5
    = (256, 72) := by
  rw [← costB_eq_tmCost]; exact sqw_k16_costB

theorem sqw_k16_clock :
    clockSq1 ((.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .left)), 5)
    = 256 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k13_s12_costB : costB (fun _ => false) 169
    (.rfind' (.comp (.rfind' .query)
      (.rfind' (.prec (.pair .succ .query) (.prec .query .query))))) 0
    = (169, 43) := by
  decide +kernel

theorem sqw_k13_s12 : tmCost (fun _ => false) 169
    (.rfind' (.comp (.rfind' .query)
      (.rfind' (.prec (.pair .succ .query) (.prec .query .query))))) 0
    = (169, 43) := by
  rw [← costB_eq_tmCost]; exact sqw_k13_s12_costB

theorem sqw_k13_s12_clock :
    clockSq1 ((.rfind' (.comp (.rfind' .query)
      (.rfind' (.prec (.pair .succ .query) (.prec .query .query))))), 0)
    = 169 := by
  decide

set_option maxRecDepth 100000 in
theorem sqw_k14_s13_costB : costB (fun _ => false) 196
    (.rfind' (.prec
      (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query)))))
      .query)) 0
    = (196, 52) := by
  decide +kernel

theorem sqw_k14_s13 : tmCost (fun _ => false) 196
    (.rfind' (.prec
      (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query)))))
      .query)) 0
    = (196, 52) := by
  rw [← costB_eq_tmCost]; exact sqw_k14_s13_costB

theorem sqw_k14_s13_clock :
    clockSq1 ((.rfind' (.prec
      (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query)))))
      .query)), 0)
    = 196 := by
  decide

set_option maxRecDepth 100000 in
theorem prodw_d0_costB : costB (fun _ => false) 4
    (.rfind' (.pair .query .query)) 0 = (4, 2) := by
  decide +kernel

theorem prodw_d0 : tmCost (fun _ => false) 4
    (.rfind' (.pair .query .query)) 0 = (4, 2) := by
  rw [← costB_eq_tmCost]; exact prodw_d0_costB

theorem prodw_d0_clock :
    clockProd ((.rfind' (.pair .query .query)), 0) = 4 := by
  decide

set_option maxRecDepth 100000 in
theorem prodw_d1_costB : costB (fun _ => false) 7
    (.comp (.prec (.pair .query .query) .query) .succ) 0 = (7, 5) := by
  decide +kernel

theorem prodw_d1 : tmCost (fun _ => false) 7
    (.comp (.prec (.pair .query .query) .query) .succ) 0 = (7, 5) := by
  rw [← costB_eq_tmCost]; exact prodw_d1_costB

theorem prodw_d1_clock :
    clockProd ((.comp (.prec (.pair .query .query) .query) .succ), 0) = 7 := by
  decide

set_option maxRecDepth 100000 in
theorem prodw_d2_costB : costB (fun _ => false) 10
    (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query))))) 0
    = (10, 17) := by
  decide +kernel

theorem prodw_d2 : tmCost (fun _ => false) 10
    (.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query))))) 0
    = (10, 17) := by
  rw [← costB_eq_tmCost]; exact prodw_d2_costB

theorem prodw_d2_clock :
    clockProd ((.rfind' (.comp (.rfind' .query) (.rfind' (.prec .succ (.prec .query .query))))), 0)
    = 10 := by
  decide


end SqSpectraShadow

#print axioms SqSpectraShadow.gadget_k8
#print axioms SqSpectraShadow.gadget_k13
#print axioms SqSpectraShadow.gadget_k14
#print axioms SqSpectraShadow.altCode_tmcost
#print axioms SqSpectraShadow.altQ_table
#print axioms SqSpectraShadow.towerCode_tmcost
#print axioms SqSpectraShadow.tower_junk_tmcost
#print axioms SqSpectraShadow.tower_rfQuery_tmcost
#print axioms SqSpectraShadow.depth3Code0_tmCost
#print axioms SqSpectraShadow.depth3Code2_tmCost
#print axioms SqSpectraShadow.depth3Code3_none
#print axioms SqSpectraShadow.sqw_k8
#print axioms SqSpectraShadow.sqw_k10
#print axioms SqSpectraShadow.sqw_k12
#print axioms SqSpectraShadow.sqw_k14
#print axioms SqSpectraShadow.sqw_k16
#print axioms SqSpectraShadow.sqw_k13_s12
#print axioms SqSpectraShadow.sqw_k14_s13
#print axioms SqSpectraShadow.prodw_d0
#print axioms SqSpectraShadow.prodw_d1
#print axioms SqSpectraShadow.prodw_d2
