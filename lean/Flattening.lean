import Mathlib.Tactic

/-!
# Flattening - THE FLATTENING LEMMA: POLY ENVELOPE + POLY PATH COUNT => ADAPTIVITY IS NOT LOAD-BEARING

THE ONE QUESTION: when is a reduction's ADAPTIVITY load-bearing? The answer this
file kernel-checks: if the query ENVELOPE is small (polynomial) and the number of
answer PATHS is small (polynomial), then there is a NONADAPTIVE reduction with
the SAME OUTPUT on every path - the adaptive schedule can be flattened, and the
flattening asks at most one query per reachable history.

THE FIGURES (the corridor's voice): the adaptive-schedule room at Run 1475 wrote
a concrete schedule and REFUSED it by this lemma. The refusal is the point: a
schedule that asks its next query only after seeing an answer is a tree of
answer paths; if the tree is small and every query ever asked lies in a small
envelope, then asking the WHOLE envelope up front - nonadaptively - and
replaying the adaptive run offline on the recorded answers reproduces the
adaptive output EXACTLY. The adaptivity bought nothing the envelope did not
already pay for.

WHAT THIS FILE IS: a fully finite, self-contained toy model in the corridor's
style (`TwoCurrencies`, `HillAssemblySpec`): every run is a decidable recursion
with explicit fuel, the main theorems hold for ARBITRARY types `Q A B` with an
explicit finite answer alphabet `as : List A`, and the toy facts are closed by
`decide`.

THE ENVELOPE IS A LIST, NOT A SET (no `eraseDups`): `envelopeL` records every
query asked along every reachable history, WITH REPETITION. That is the honest
object a flattening schedule asks, and its length is the query count the lemma
bounds; the number of DISTINCT queries is at most that length. Nothing is
deduplicated.

WHAT IS PROVED (exactly what the file contains).
- THE MODEL: an oracle `O : Q → A`; an adaptive strategy (`next : List A →
  Option Q` reads the answer history, `out : List A → B` reads the final one);
  the adaptive RUN by recursion (with fuel); its OUTPUT.
- THE REPLAY: `replay` runs the strategy against a PARTIAL answer table
  `Q → Option A`, stuck exactly when the table does not know the next query.
  `replay_full`: against the full table `fun q => some (O q)` the replay IS the
  adaptive run - every history, every fuel. This needs no envelope at all.
- THE ENVELOPE AND THE PATH COUNT: `pathsL as i` is the list of answer
  histories of exactly `i` steps over the answer alphabet `as`; `treeL as n` is
  every reachable history of `≤ n` steps (THE PATH COUNT is its length, and it
  is duplicate-free - `treeL_nodup`); `envelopeL as n` is every query asked from
  a reachable history (THE ENVELOPE). Every history at depth `i` has length `i`;
  extending a reachable history along an asked query stays reachable.
- THE FLATTENING THEOREM: for every oracle `O`, if a fixed query list `L` covers
  the envelope then the flattened run - ask `L` nonadaptively, replay offline -
  returns `some` of the adaptive output (`flattening_of_covers`); in particular
  with `L` the envelope itself (`flattening`). The query list is a function of
  `L` alone, never of the oracle's answers (`queryPhase_nonadaptive`).
- THE ARITHMETIC: the flattened query count is `|envelopeL|`; it is at most the
  path count `|treeL|` (one query per history), which is at most the path count
  times the per-path query bound `n + 1`, and at most `sum_{i ≤ n} |as|^i`.
- THE TOY: `Q = Fin 3`, `A = Bool`, a three-query strategy whose envelope is
  `[0, 1, 2]` and whose tree has seven distinct histories; the adaptive and
  flattened runs are exhibited for two oracles and the equality checked by
  `decide`.

WHAT IS NOT PROVED (named, never claimed): nothing here is asymptotic, nothing
here is a claim about a real reduction, a machine model, or P vs NP. The real
lemma speaks of a POLYNOMIAL envelope and a POLYNOMIAL path count as functions
of an input length; here both are literally finite lists at a fixed fuel `n`,
and the "polynomial" reading is the arithmetic of Section 4, not a complexity
class. The real reduction queries an infinite oracle; here the answer alphabet
is the finite list `as` (assumed to cover `A`). The proof SHAPE - replay on
recorded answers, no classical choice - is what is certified.

THE HONEST SCOPE: the flattening is an identity of OUTPUTS, not of costs; the
flattened schedule asks every envelope query even on the paths that needed two.
That is the price the lemma names, and it is bounded by the path count times the
per-path bound. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace Flattening

/-! ### 0. THE MODEL: ORACLES, ADAPTIVE STRATEGIES, RUNS -/

variable {Q A B : Type}

/-- An oracle: a function from queries to answers. The only thing a run may
learn about it is the answer to a query it actually asks. -/
abbrev Oracle (Q A : Type) : Type := Q → A

/-- An ADAPTIVE strategy: `next` reads the answer history and returns the next
query (or `none`, stop); `out` reads the final history and returns the output.
The adaptivity is exactly the `List A` argument of `next`. -/
structure Adaptive (Q A B : Type) where
  next : List A → Option Q
  out : List A → B

/-- The adaptive run against `O`, from history `h`, with `n` steps of fuel: ask
the next query (if any) and append the oracle's answer, `n` times or until the
strategy stops. Fuel makes the recursion structural - every run here is
finite. -/
def runFrom (s : Adaptive Q A B) (O : Oracle Q A) : Nat → List A → List A
  | 0, h => h
  | n + 1, h =>
    match s.next h with
    | none => h
    | some q => runFrom s O n (h ++ [O q])

/-- The full adaptive run against `O`. -/
def run (s : Adaptive Q A B) (O : Oracle Q A) (n : Nat) : List A :=
  runFrom s O n []

/-- The adaptive OUTPUT against `O`. -/
def runOut (s : Adaptive Q A B) (O : Oracle Q A) (n : Nat) : B :=
  s.out (run s O n)

/-- Replay the strategy against a (possibly partial) answer table: `none` means
the table does not know that query and the replay is stuck. This is the offline
half of the flattened run. -/
def replay (s : Adaptive Q A B) (T : Q → Option A) : Nat → List A → Option (List A)
  | 0, h => some h
  | n + 1, h =>
    match s.next h with
    | none => some h
    | some q =>
      match T q with
      | none => none
      | some a => replay s T n (h ++ [a])

/-- **THE REPLAY IS THE RUN:** against the FULL table (`fun q => some (O q)`) the
replay reproduces the adaptive run exactly - same history, every history, every
fuel. This is the identity the flattening rests on; it needs no envelope. -/
theorem replay_full (s : Adaptive Q A B) (O : Oracle Q A) :
    ∀ (n : Nat) (h : List A), replay s (fun q => some (O q)) n h = some (runFrom s O n h) := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [replay, runFrom]
    cases hq : s.next h with
    | none => rfl
    | some q => exact ih (h ++ [O q])

/-! ### 1. THE NONADAPTIVE QUERY PHASE AND THE FLATTENED RUN

The flattened reduction has two halves: a NONADAPTIVE query phase (ask every
query of a fixed list, in order, record the answers) and the offline replay.
The query list is the input - no answer ever influences a later query. -/

variable [DecidableEq Q]

/-- The nonadaptive query phase: ask every query of `L`, in order, recording
the answers. Nothing here reads an earlier answer to choose a later query. -/
def queryPhase (O : Oracle Q A) (L : List Q) : List (Q × A) :=
  L.map (fun q => (q, O q))

/-- The table the query phase builds: every queried `q` answered by `O`. -/
def table (O : Oracle Q A) (L : List Q) : Q → Option A :=
  fun q => if q ∈ L then some (O q) else none

/-- The FLATTENED run: query the fixed list `L` once, then replay offline. -/
def flatRun (s : Adaptive Q A B) (O : Oracle Q A) (L : List Q) (n : Nat) : Option B :=
  (replay s (table O L) n []).map s.out

/-- The query phase asks exactly `L`. -/
theorem queryPhase_queries (O : Oracle Q A) (L : List Q) :
    (queryPhase O L).map Prod.fst = L := by
  rw [queryPhase, List.map_map]
  exact List.map_id L

/-- **NONADAPTIVITY:** the query list the phase asks does not depend on the
oracle's answers - two oracles ask the SAME queries in the same order. The
adaptivity has been moved entirely into the offline replay. -/
theorem queryPhase_nonadaptive (O O' : Oracle Q A) (L : List Q) :
    (queryPhase O L).map Prod.fst = (queryPhase O' L).map Prod.fst := by
  rw [queryPhase_queries, queryPhase_queries]

/-- **THE FLATTENED RUN DEPENDS ONLY ON THE QUERY SET:** two query lists with
the same members give the same flattened run. -/
theorem flatRun_congr (s : Adaptive Q A B) (O : Oracle Q A) (n : Nat) {L L' : List Q}
    (h : ∀ q, q ∈ L ↔ q ∈ L') : flatRun s O L n = flatRun s O L' n := by
  unfold flatRun
  have ht : table O L = table O L' := by
    funext q
    by_cases hq : q ∈ L
    · have hq' : q ∈ L' := (h q).mp hq
      simp [table, hq, hq']
    · have hq' : q ∉ L' := fun hc => hq ((h q).mpr hc)
      simp [table, hq, hq']
  rw [ht]

/-! ### 2. THE ANSWER TREE AND THE ENVELOPE

`as : List A` is the answer alphabet (a finite list covering `A`). `pathsL as i`:
the answer histories of exactly `i` steps. `treeL as n`: every reachable history
of at most `n` steps - its length is THE PATH COUNT. `envelopeL as n`: every
query asked from a history in the tree - THE ENVELOPE, with repetition. -/

/-- The query the strategy asks at `h`, as a list (empty if it stops). -/
def queryAtL (s : Adaptive Q A B) (h : List A) : List Q :=
  match s.next h with
  | none => []
  | some q => [q]

/-- The histories reachable in one more step from `h`: every answer `a ∈ as`
appended to `h`, if the strategy asks a query at `h`; nothing if it stops. (The
query VALUE is not needed to extend - every answer of the alphabet is
possible.) -/
def stepL (s : Adaptive Q A B) (as : List A) (h : List A) : List (List A) :=
  match s.next h with
  | none => []
  | some _ => as.map (fun a => h ++ [a])

/-- The answer histories of exactly `i` steps: `[]` at depth 0; one step
extended along every answer of the alphabet at depth `i + 1`. -/
def pathsL (s : Adaptive Q A B) (as : List A) : Nat → List (List A)
  | 0 => [[]]
  | i + 1 => (pathsL s as i).flatMap (stepL s as)

/-- The reachable histories of at most `n` steps. Its length is THE PATH
COUNT. -/
def treeL (s : Adaptive Q A B) (as : List A) (n : Nat) : List (List A) :=
  (List.range (n + 1)).flatMap (pathsL s as)

/-- THE ENVELOPE: every query asked from a reachable history of at most `n`
steps, with repetition. Its length is the flattened schedule's query count. -/
def envelopeL (s : Adaptive Q A B) (as : List A) (n : Nat) : List Q :=
  (treeL s as n).flatMap (queryAtL s)

/-- The one-step unfolding of `pathsL`. -/
theorem pathsL_succ (s : Adaptive Q A B) (as : List A) (i : Nat) :
    pathsL s as (Nat.succ i) = (pathsL s as i).flatMap (stepL s as) := rfl

/-- If the strategy stops at `h`, it has no successors. -/
theorem stepL_eq_nil {s : Adaptive Q A B} {as : List A} {h : List A}
    (hq : s.next h = none) : stepL s as h = [] := by
  simp [stepL, hq]

/-- If the strategy asks `q` at `h`, its successors are every answer appended. -/
theorem stepL_eq {s : Adaptive Q A B} {as : List A} {h : List A} {q : Q}
    (hq : s.next h = some q) : stepL s as h = as.map (fun a => h ++ [a]) := by
  simp [stepL, hq]

/-- The depth-`i` paths are exactly the histories of length `i`. -/
theorem mem_pathsL_length (s : Adaptive Q A B) (as : List A) :
    ∀ {i : Nat} {h : List A}, h ∈ pathsL s as i → h.length = i := by
  intro i
  induction i with
  | zero =>
    intro h hh
    simp only [pathsL, List.mem_singleton] at hh
    subst hh
    rfl
  | succ i ih =>
    intro h hh
    rw [pathsL_succ] at hh
    obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp hh
    cases hq : s.next g with
    | none =>
      rw [stepL_eq_nil hq] at hmem
      simp at hmem
    | some q =>
      rw [stepL_eq hq] at hmem
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
      simp [List.length_append, ih hg]

/-- **STAYING REACHABLE:** if the strategy asks `q` at a reachable history, then
appending ANY answer of the alphabet keeps the history reachable one depth
deeper. -/
theorem pathsL_step {s : Adaptive Q A B} {as : List A} {i : Nat} {h : List A}
    (hh : h ∈ pathsL s as i) {q : Q} (hq : s.next h = some q) {a : A} (ha : a ∈ as) :
    h ++ [a] ∈ pathsL s as (i + 1) := by
  rw [pathsL_succ]
  exact List.mem_flatMap.mpr ⟨h, hh, by
    rw [stepL_eq hq]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- Membership in the tree: reachable at some depth `i ≤ n`. -/
theorem mem_treeL {s : Adaptive Q A B} {as : List A} {n : Nat} {h : List A} :
    h ∈ treeL s as n ↔ ∃ i, i ≤ n ∧ h ∈ pathsL s as i := by
  constructor
  · intro hh
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hh
    exact ⟨i, by have := List.mem_range.mp hi; omega, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hp⟩

/-- Every reachable history has length at most `n`: THE PER-PATH QUERY BOUND -
a path of length `l` asks at most `l` queries. -/
theorem mem_treeL_length {s : Adaptive Q A B} {as : List A} {n : Nat} {h : List A}
    (hh : h ∈ treeL s as n) : h.length ≤ n := by
  obtain ⟨i, hi, hp⟩ := mem_treeL.mp hh
  rw [mem_pathsL_length s as hp]
  exact hi

/-- A reachable history is a depth-`h.length` path. -/
theorem mem_treeL_paths {s : Adaptive Q A B} {as : List A} {n : Nat} {h : List A}
    (hh : h ∈ treeL s as n) : h ∈ pathsL s as h.length := by
  obtain ⟨i, hi, hp⟩ := mem_treeL.mp hh
  have hlen : h.length = i := mem_pathsL_length s as hp
  rwa [hlen]

/-- Depths embed in the tree. -/
theorem pathsL_subset_tree {s : Adaptive Q A B} {as : List A} {i n : Nat} (hi : i ≤ n) :
    pathsL s as i ⊆ treeL s as n := fun _ hh => mem_treeL.mpr ⟨i, hi, hh⟩

/-- The empty history is in every tree. -/
theorem nil_mem_treeL (s : Adaptive Q A B) (as : List A) (n : Nat) :
    ([] : List A) ∈ treeL s as n :=
  mem_treeL.mpr ⟨0, Nat.zero_le n, by simp [pathsL]⟩

/-- Paths at distinct depths are disjoint (they have distinct lengths). -/
theorem pathsL_disjoint (s : Adaptive Q A B) (as : List A) {i j : Nat} (hij : i ≠ j) :
    List.Disjoint (pathsL s as i) (pathsL s as j) := by
  rw [List.disjoint_left]
  intro h hi hj
  exact hij ((mem_pathsL_length s as hi).symm.trans (mem_pathsL_length s as hj))

/-! ### 3. THE FLATTENING THEOREM -/

/-- **THE KEY INEQUALITY OF THE REPLAY:** if the query list `L` covers the
envelope, then replaying against the table built from `L` is the adaptive run -
for every history in the tree and every fuel that stays inside it. -/
theorem replay_table (s : Adaptive Q A B) (O : Oracle Q A) (as : List A) (L : List Q)
    (n : Nat) (hcover : ∀ h ∈ treeL s as n, ∀ q, s.next h = some q → q ∈ L)
    (has : ∀ a : A, a ∈ as) :
    ∀ (i : Nat) (h : List A), h ∈ treeL s as n → h.length + i ≤ n →
      replay s (table O L) i h = some (runFrom s O i h) := by
  intro i
  induction i with
  | zero => intro h _ _; rfl
  | succ i ih =>
    intro h hmem hlen
    simp only [replay, runFrom]
    cases hq : s.next h with
    | none => rfl
    | some q =>
      have hqL : q ∈ L := hcover h hmem q hq
      have hT : table O L q = some (O q) := by simp [table, hqL]
      simp only [hT]
      apply ih
      · have hp : h ∈ pathsL s as h.length := mem_treeL_paths hmem
        exact pathsL_subset_tree (by omega) (pathsL_step hp hq (has (O q)))
      · simp only [List.length_append, List.length_singleton]
        omega

/-- A query asked along a reachable history is in the envelope. -/
theorem mem_envelopeL_of_asked {s : Adaptive Q A B} {as : List A} {n : Nat} {h : List A}
    (hmem : h ∈ treeL s as n) {q : Q} (hq : s.next h = some q) : q ∈ envelopeL s as n :=
  List.mem_flatMap.mpr ⟨h, hmem, by rw [queryAtL, hq]; exact List.mem_singleton_self q⟩

/-- **THE FLATTENING LEMMA (covering form):** for every oracle `O`, if the fixed
query list `L` covers the envelope, then the flattened run - ask `L`
nonadaptively, replay offline - returns the adaptive output. The query list does
not depend on `O`. -/
theorem flattening_of_covers (s : Adaptive Q A B) (O : Oracle Q A) (as : List A)
    (has : ∀ a : A, a ∈ as) (n : Nat) (L : List Q)
    (hcover : ∀ q ∈ envelopeL s as n, q ∈ L) :
    flatRun s O L n = some (runOut s O n) := by
  have hcover' : ∀ h ∈ treeL s as n, ∀ q, s.next h = some q → q ∈ L :=
    fun h hmem q hq => hcover q (mem_envelopeL_of_asked hmem hq)
  have hkey := replay_table s O as L n hcover' has n [] (nil_mem_treeL s as n) (by simp)
  simp only [flatRun, runOut, run]
  rw [hkey]
  rfl

/-- **THE FLATTENING THEOREM:** with `L` the envelope itself, the flattened run
has the SAME OUTPUT as the adaptive run, for EVERY oracle `O` - every path. The
adaptivity is not load-bearing. -/
theorem flattening (s : Adaptive Q A B) (O : Oracle Q A) (as : List A)
    (has : ∀ a : A, a ∈ as) (n : Nat) :
    flatRun s O (envelopeL s as n) n = some (runOut s O n) :=
  flattening_of_covers s O as has n _ (fun _ hq => hq)

/-! ### 4. THE PATH-COUNT / ENVELOPE ARITHMETIC

The flattened query count is `|envelopeL|`. The envelope is at most the tree (one
query per history), the tree is at most the path count times the per-path bound
`n + 1`, and at most the geometric sum `sum_{i ≤ n} |as|^i`. -/

/-- A `flatMap` whose fibers have length at most `c` multiplies the length by at
most `c`. -/
theorem length_flatMap_le_mul {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A `flatMap` whose fibers have length at most `1` is no longer than the index
list. -/
theorem length_flatMap_le_one {α β : Type} (l : List α) (f : α → List β)
    (h : ∀ a ∈ l, (f a).length ≤ 1) : (l.flatMap f).length ≤ l.length :=
  calc
    (l.flatMap f).length ≤ l.length * 1 := length_flatMap_le_mul l f 1 h
    _ = l.length := Nat.mul_one _

/-- A `flatMap` is at most the sum of a pointwise bound. -/
theorem length_flatMap_le_sum {α β : Type} (l : List α) (f : α → List β) (g : α → Nat)
    (h : ∀ a ∈ l, (f a).length ≤ g a) : (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- A history asks at most one query. -/
theorem queryAtL_length_le_one (s : Adaptive Q A B) (h : List A) :
    (queryAtL s h).length ≤ 1 := by
  unfold queryAtL
  split <;> simp

/-- One step branches into at most `|as|` histories. -/
theorem stepL_length_le (s : Adaptive Q A B) (as : List A) (h : List A) :
    (stepL s as h).length ≤ as.length := by
  unfold stepL
  split
  · simp
  · simp

/-- The number of depth-`i` paths is at most `|as|^i`. -/
theorem pathsL_length_le (s : Adaptive Q A B) (as : List A) (i : Nat) :
    (pathsL s as i).length ≤ as.length ^ i := by
  induction i with
  | zero => simp [pathsL]
  | succ i ih =>
    rw [pathsL_succ]
    calc
      ((pathsL s as i).flatMap (stepL s as)).length ≤ (pathsL s as i).length * as.length :=
        length_flatMap_le_mul _ _ _ (fun h _ => stepL_length_le s as h)
      _ ≤ as.length ^ i * as.length := Nat.mul_le_mul_right _ ih
      _ = as.length ^ (i + 1) := (pow_succ _ _).symm

/-- The path count is at most the geometric sum of the per-depth bounds. -/
theorem treeL_length_le (s : Adaptive Q A B) (as : List A) (n : Nat) :
    (treeL s as n).length ≤ ((List.range (n + 1)).map (fun i => as.length ^ i)).sum :=
  length_flatMap_le_sum _ _ _ (fun i _ => pathsL_length_le s as i)

/-- **THE ENVELOPE IS AT MOST THE TREE:** one query per reachable history. -/
theorem envelopeL_length_le_tree (s : Adaptive Q A B) (as : List A) (n : Nat) :
    (envelopeL s as n).length ≤ (treeL s as n).length :=
  length_flatMap_le_one _ _ (fun h _ => queryAtL_length_le_one s h)

/-- **THE ENVELOPE BOUND:** `|envelope| ≤ sum_{i ≤ n} |as|^i`. -/
theorem envelopeL_length_le (s : Adaptive Q A B) (as : List A) (n : Nat) :
    (envelopeL s as n).length ≤ ((List.range (n + 1)).map (fun i => as.length ^ i)).sum :=
  le_trans (envelopeL_length_le_tree s as n) (treeL_length_le s as n)

/-- **THE PATH-COUNT / PER-PATH FORM:** `|envelope| ≤ P * U` with `P` the path
count `|treeL|` and `U = n + 1` the per-path query bound (every path has length
at most `n`, so asks at most `n` queries). -/
theorem envelopeL_length_le_paths_mul (s : Adaptive Q A B) (as : List A) (n : Nat) :
    (envelopeL s as n).length ≤ (treeL s as n).length * (n + 1) :=
  calc
    (envelopeL s as n).length ≤ (treeL s as n).length := envelopeL_length_le_tree s as n
    _ = (treeL s as n).length * 1 := (Nat.mul_one _).symm
    _ ≤ (treeL s as n).length * (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n))

/-- The flattened schedule asks exactly `|envelope|` queries (the query phase's
length is the envelope's length). -/
theorem flattened_query_count (O : Oracle Q A) (s : Adaptive Q A B) (as : List A)
    (n : Nat) : (queryPhase O (envelopeL s as n)).length = (envelopeL s as n).length := by
  simp [queryPhase]

/-! ### 4b. THE PATH COUNT IS A COUNT: `treeL` is duplicate-free -/

/-- `h ++ [a] = k ++ [b]` forces `h = k`. -/
theorem append_singleton_inj {α : Type} {h k : List α} {a b : α}
    (he : h ++ [a] = k ++ [b]) : h = k := by
  have hlen : h.length = k.length := by
    have := congrArg List.length he
    simpa using this
  have htake := congrArg (List.take h.length) he
  have h1 : (h ++ [a]).take h.length = h := by simp
  have h2 : (k ++ [b]).take h.length = k := by
    rw [hlen]
    simp
  rwa [h1, h2] at htake

/-- Mapping `a ↦ h ++ [a]` is injective. -/
theorem append_singleton_injective {α : Type} (h : List α) :
    Function.Injective (fun a => h ++ [a]) :=
  fun _ _ hab => by
    have := congrArg (List.drop h.length) hab
    simpa using this

/-- Mapping an injective function over a duplicate-free list stays
duplicate-free. -/
theorem nodup_map_of_injective {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hf : Function.Injective f) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hx
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hx
    exact hl.1 (hf hba ▸ hb)

/-- Successors of distinct histories are disjoint. -/
theorem disjoint_stepL (s : Adaptive Q A B) (as : List A) {h k : List A} (hhk : h ≠ k) :
    List.Disjoint (stepL s as h) (stepL s as k) := by
  rw [List.disjoint_left]
  intro x hx hy
  cases hq : s.next h with
  | none =>
    rw [stepL_eq_nil hq] at hx
    simp at hx
  | some q =>
    rw [stepL_eq hq] at hx
    cases hq' : s.next k with
    | none =>
      rw [stepL_eq_nil hq'] at hy
      simp at hy
    | some q' =>
      rw [stepL_eq hq'] at hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
      exact hhk (append_singleton_inj hb.symm)

/-- Over a duplicate-free history list, the successor fibers are pairwise
disjoint. -/
theorem pairwise_disjoint_stepL (s : Adaptive Q A B) (as : List A) :
    ∀ {l : List (List A)}, l.Nodup →
      List.Pairwise (fun x y => List.Disjoint (stepL s as x) (stepL s as y)) l := by
  intro l hl
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.nodup_cons] at hl
    rw [List.pairwise_cons]
    exact ⟨fun b hb => disjoint_stepL s as (fun he => hl.1 (he ▸ hb)), ih hl.2⟩

/-- The depth-`i` paths are duplicate-free when the alphabet is. -/
theorem pathsL_nodup (s : Adaptive Q A B) (as : List A) (has : as.Nodup) :
    ∀ i, (pathsL s as i).Nodup := by
  intro i
  induction i with
  | zero => simp [pathsL]
  | succ i ih =>
    rw [pathsL_succ, List.nodup_flatMap]
    refine ⟨?_, pairwise_disjoint_stepL s as ih⟩
    intro h _
    cases hq : s.next h with
    | none => rw [stepL_eq_nil hq]; simp
    | some q => rw [stepL_eq hq]; exact nodup_map_of_injective has (append_singleton_injective h)

/-- The path count is the number of reachable histories: `treeL` is
duplicate-free. -/
theorem treeL_nodup (s : Adaptive Q A B) (as : List A) (has : as.Nodup) (n : Nat) :
    (treeL s as n).Nodup := by
  induction n with
  | zero => simp [treeL, pathsL]
  | succ n ih =>
    have hsplit : treeL s as (n + 1) = treeL s as n ++ pathsL s as (n + 1) := by
      simp [treeL, List.range_succ, List.flatMap_append]
    rw [hsplit, List.nodup_append]
    refine ⟨ih, pathsL_nodup s as has (n + 1), ?_⟩
    intro a ha b hb hab
    subst b
    have hle := mem_treeL_length ha
    have heq := mem_pathsL_length s as hb
    omega

/-! ### 5. THE TOY: `Q = Fin 3`, `A = Bool`, an adaptive strategy whose envelope
is `[0, 1, 2]` and whose tree has seven distinct histories - the adaptive and
flattened runs exhibited, the equality checked by `decide`. -/

namespace Toy

/-- The toy query type. -/
abbrev Q3 : Type := Fin 3

/-- The toy strategy: ask `0`; then `1` if the answer was `true`, `2` if it was
`false`; stop after the second answer. -/
def toyNext : List Bool → Option Q3
  | [] => some 0
  | [true] => some 1
  | [false] => some 2
  | _ => none

/-- The toy output: "every answer was true". -/
def toyOut (h : List Bool) : Bool := h.all id

/-- The toy adaptive strategy. -/
def toyS : Adaptive Q3 Bool Bool := ⟨toyNext, toyOut⟩

/-- The answer alphabet: both Booleans. -/
def toyAs : List Bool := [true, false]

/-- An oracle answering `true` at `0` and `1`. -/
def O1 : Q3 → Bool := ![true, true, false]

/-- An oracle answering `false` at `0` and `2`. -/
def O2 : Q3 → Bool := ![false, true, false]

/-- The alphabet covers `Bool`. -/
theorem toyAs_complete : ∀ a : Bool, a ∈ toyAs := by
  intro a
  cases a <;> simp [toyAs]

/-- The toy tree: `[]`, the two length-1 paths, the four length-2 paths. -/
theorem toy_tree :
    treeL toyS toyAs 3 =
      [[], [true], [false], [true, true], [true, false], [false, true], [false, false]] := by
  decide

/-- **THE PATH COUNT IS SEVEN**, and the tree is duplicate-free: seven DISTINCT
reachable histories. -/
theorem toy_path_count : (treeL toyS toyAs 3).length = 7 := by decide

/-- The tree has no duplicates - the path count is a count. -/
theorem toy_tree_nodup : (treeL toyS toyAs 3).Nodup := by decide

/-- Four paths of length 2. -/
theorem toy_paths_two : (pathsL toyS toyAs 2).length = 4 := by decide

/-- **THE ENVELOPE IS ALL THREE QUERIES**, each asked once. -/
theorem toy_envelope : envelopeL toyS toyAs 3 = [0, 1, 2] := by decide

/-- The adaptive run on `O1` asks `0` then `1`. -/
theorem toy_adaptive_O1 : run toyS O1 3 = [true, true] := by decide

/-- The adaptive run on `O2` asks `0` then `2`. -/
theorem toy_adaptive_O2 : run toyS O2 3 = [false, false] := by decide

/-- The adaptive output on `O1`. -/
theorem toy_out_O1 : runOut toyS O1 3 = true := by decide

/-- The adaptive output on `O2`. -/
theorem toy_out_O2 : runOut toyS O2 3 = false := by decide

/-- The flattened run on `O1` - same output, from the three recorded answers. -/
theorem toy_flat_O1 : flatRun toyS O1 (envelopeL toyS toyAs 3) 3 = some true := by decide

/-- The flattened run on `O2` - same output, from the three recorded answers. -/
theorem toy_flat_O2 : flatRun toyS O2 (envelopeL toyS toyAs 3) 3 = some false := by decide

/-- **THE TOY FLATTENING, EXHIBITED:** on both oracles the flattened run and the
adaptive run return the same output. -/
theorem toy_agrees :
    flatRun toyS O1 (envelopeL toyS toyAs 3) 3 = some (runOut toyS O1 3) ∧
    flatRun toyS O2 (envelopeL toyS toyAs 3) 3 = some (runOut toyS O2 3) :=
  ⟨flattening toyS O1 toyAs toyAs_complete 3, flattening toyS O2 toyAs toyAs_complete 3⟩

/-- **EVERY ORACLE:** the flattening holds on all `2^3` oracles of the toy. -/
theorem toy_all_oracles :
    ∀ O : Q3 → Bool, flatRun toyS O (envelopeL toyS toyAs 3) 3 = some (runOut toyS O 3) :=
  fun O => flattening toyS O toyAs toyAs_complete 3

/-- **THE PRICE, EXHIBITED:** on `O1` the adaptive run asks two queries while the
flattened schedule asks three - the envelope is paid in full even on the short
path. That is the cost the lemma bounds by `P * U`. -/
theorem toy_overhead : (run toyS O1 3).length < (envelopeL toyS toyAs 3).length := by decide

end Toy

/-! ### 6. THE NAMED GAPS (remarks - never claimed)

(a) THE ASYMPTOTICS: the real lemma speaks of polynomial envelope and
    polynomial path count as functions of an input length. Here both are
    literal finite lists at a fixed fuel `n`, and the "polynomial" reading is
    the arithmetic of Section 4 (`|envelope| ≤ sum |as|^i`), not a complexity
    class.
(b) THE INFINITE ORACLE: the real reduction queries an infinite oracle; here
    the answer alphabet is the finite list `as` (assumed to cover `A`). The
    flattening identity itself is proved for an arbitrary oracle `O : Q → A`.
(c) THE ENVELOPE IS A LIST: `envelopeL` keeps repetitions (no `eraseDups`), so
    its length bounds the number of DISTINCT queries from above; `toy_envelope`
    shows the toy's envelope is exactly `[0, 1, 2]`, no repetition.
(d) THE OUTPUT IDENTITY IS NOT A COST IDENTITY: the flattened run asks every
    envelope query; the adaptive run may ask fewer. The outputs agree, the
    query counts need not (`toy_overhead`).
(e) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or
    anything about a real reduction's complexity. The formal grade stays open;
    this file certifies the SHAPE of the flattening argument.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: everything here is finite/definitional and constructive - the
corridor's clean standard [propext, Quot.sound] or cleaner, 0 sorryAx, no
Classical.choice. -/

#print axioms replay_full
#print axioms queryPhase_queries
#print axioms queryPhase_nonadaptive
#print axioms flatRun_congr
#print axioms pathsL_succ
#print axioms stepL_eq_nil
#print axioms stepL_eq
#print axioms mem_pathsL_length
#print axioms pathsL_step
#print axioms mem_treeL
#print axioms mem_treeL_length
#print axioms mem_treeL_paths
#print axioms pathsL_subset_tree
#print axioms nil_mem_treeL
#print axioms pathsL_disjoint
#print axioms replay_table
#print axioms mem_envelopeL_of_asked
#print axioms flattening_of_covers
#print axioms flattening
#print axioms length_flatMap_le_mul
#print axioms length_flatMap_le_one
#print axioms length_flatMap_le_sum
#print axioms queryAtL_length_le_one
#print axioms stepL_length_le
#print axioms pathsL_length_le
#print axioms treeL_length_le
#print axioms envelopeL_length_le_tree
#print axioms envelopeL_length_le
#print axioms envelopeL_length_le_paths_mul
#print axioms flattened_query_count
#print axioms append_singleton_inj
#print axioms append_singleton_injective
#print axioms nodup_map_of_injective
#print axioms disjoint_stepL
#print axioms pairwise_disjoint_stepL
#print axioms pathsL_nodup
#print axioms treeL_nodup
#print axioms Toy.toyAs_complete
#print axioms Toy.toy_tree
#print axioms Toy.toy_path_count
#print axioms Toy.toy_tree_nodup
#print axioms Toy.toy_paths_two
#print axioms Toy.toy_envelope
#print axioms Toy.toy_adaptive_O1
#print axioms Toy.toy_adaptive_O2
#print axioms Toy.toy_out_O1
#print axioms Toy.toy_out_O2
#print axioms Toy.toy_flat_O1
#print axioms Toy.toy_flat_O2
#print axioms Toy.toy_agrees
#print axioms Toy.toy_all_oracles
#print axioms Toy.toy_overhead

#check @Adaptive
#check @Oracle
#check @runFrom
#check @run
#check @runOut
#check @replay
#check @queryPhase
#check @table
#check @flatRun
#check @queryAtL
#check @stepL
#check @pathsL
#check @treeL
#check @envelopeL

end Flattening
