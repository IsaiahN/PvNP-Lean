import LeanReceipts.Statement
import LeanReceipts.Rung12Assembly

/-!
# ApexPacking — the general-s packing engine for the UniformLadder apex (rung 7)

The toy ladder's apex claim (Statement.lean `UniformLadder`, claimed open in
Challenge.lean): for every budget s there exist a size n and a certificate subset of
at most 2(s+1) points such that no s-term DNF is correct on it (record runs 193/194,
line 11270-11298). The certified rungs' shapes (receipt_rung2..receipt_rung5,
receipt_collapse8, receipt_scan_rung12w / no_correct_12_dnf — all landed) are the
prior cases this engine generalizes: each is a dual-certificate mass argument
(the covered weight is at most s * b, the total weight is larger).

This file stages the general-s step's PARAMETERIZED form: the packing kit of
Rung12Assembly (foldl-arithmetic, union-bound, load-bound, mass contradiction)
abstracted over the point/weight/OFF data. The per-s instances of `PackingCert`
(the strata recursions, record run 199 Move-3 obligations (i)-(iii)) are what
remains; the assembly (obligation (iv), the strata-union) is proved here.

DECIDE-COST MAP: no kernel decides. All proofs are structural inductions, omega
and simp on the landed kit. The import chain is Rung12Assembly (+ its 8 chunk
modules + Statement), all with fresh oleans - the cost is the olean load only.
No chunking required. Est. compile: minutes.

No P vs NP claim. The apex claim is STATED, reduced, and bound - not proved.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The parameterized packing objects -/

/-- The load of a single term over a weighted point set (the landed `load12`
abstracted over the data). -/
def loadG (pts : List (List Bool)) (wts : List Nat) (t : List Lit) : Nat :=
  (pts.zip wts).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0

/-- The covered weight of a term-list over a weighted point set (the landed
`coveredW12` abstracted). -/
def coveredG (pts : List (List Bool)) (wts : List Nat) (terms : List (List Lit)) : Nat :=
  (pts.zip wts).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

/-- The total weight of a weighted point set. -/
def wtSumG (pts : List (List Bool)) (wts : List Nat) : Nat :=
  ((pts.zip wts).map Prod.snd).sum

/-- The foldl with pointwise-zero increments is zero (the generic form the landed
`foldl_add_if_false` and `coveredW12_nil` used). -/
theorem foldl_zero_of_pointwise (f : List Bool × Nat → Nat) (l : List (List Bool × Nat))
    (h : ∀ pr ∈ l, f pr = 0) : l.foldl (fun a pr => a + f pr) 0 = 0 := by
  induction l with
  | nil => simp
  | cons pr rest ih =>
    have h0 : f pr = 0 := h pr (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    simp only [List.foldl_cons, h0, Nat.zero_add]
    exact hrest

/-- A wrong-length term carries zero load: it covers no point of a length-uniform set
(the landed `termSat_len_ne` route, generalized). -/
theorem loadG_zero_of_len (pts : List (List Bool)) (wts : List Nat) (n : Nat) (t : List Lit)
    (hplen : ∀ p ∈ pts, p.length = n) (htl : t.length ≠ n) :
    loadG pts wts t = 0 := by
  exact foldl_zero_of_pointwise (fun pr => if termSat t pr.1 then pr.2 else 0) (pts.zip wts)
    (by
      intro pr hpr
      have hmem : pr.1 ∈ pts := zip_mem_fst pts wts pr hpr
      have hne : t.length ≠ pr.1.length := by
        have := hplen pr.1 hmem
        omega
      simp [termSat_len_ne t pr.1 hne])

/-- The covered weight of [] is 0. -/
theorem coveredG_nil (pts : List (List Bool)) (wts : List Nat) : coveredG pts wts [] = 0 := by
  exact foldl_zero_of_pointwise
    (fun pr => if ([] : List (List Lit)).any (fun t => termSat t pr.1) then pr.2 else 0)
    (pts.zip wts) (by intro pr hpr; simp)

/-- The union-bound's step (the landed `covered_split`, abstracted). -/
theorem covered_split_gen (pts : List (List Bool)) (wts : List Nat) (t : List Lit)
    (rest : List (List Lit)) :
    coveredG pts wts (t :: rest) ≤ loadG pts wts t + coveredG pts wts rest := by
  show (pts.zip wts).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0) 0
    ≤ (pts.zip wts).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (pts.zip wts).foldl (fun acc pr => acc + if rest.any (fun x => termSat x pr.1) then pr.2 else 0) 0
  have hpoint : ∀ pr : List Bool × Nat,
      (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
        ≤ (if termSat t pr.1 then pr.2 else 0)
         + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
    intro pr
    by_cases h1 : termSat t pr.1 <;> by_cases h2 : rest.any (fun x => termSat x pr.1) <;> simp [h1, h2]
  have hfold := foldl_le_of_pointwise
    (fun pr => (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0))
    (fun pr => ((if termSat t pr.1 then pr.2 else 0)
      + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0)))
    hpoint (pts.zip wts) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun x => termSat x pr.1) then pr.2 else 0))
    (pts.zip wts)
  omega

/-- THE UNION-BOUND (the landed `covered_le_sum`, abstracted). -/
theorem coveredG_le_sum (pts : List (List Bool)) (wts : List Nat) (terms : List (List Lit)) :
    coveredG pts wts terms ≤ (terms.map (loadG pts wts)).sum := by
  induction terms with
  | nil => rw [coveredG_nil]; simp
  | cons t rest ih =>
    have hsplit := covered_split_gen pts wts t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

/-- The per-term loads are bounded by b. -/
theorem map_loadG_le (pts : List (List Bool)) (wts : List Nat) (terms : List (List Lit)) (b : Nat)
    (hb : ∀ t ∈ terms, loadG pts wts t ≤ b) :
    (terms.map (loadG pts wts)).sum ≤ b * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, loadG pts wts x ≤ b := fun x hx => hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmul : b * (rest.length + 1) = b * rest.length + b := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The covered weight equals the total weight when the DNF is correct on the weighted
points (the landed `coveredW12_eq_25`, abstracted). -/
theorem coveredG_eq_wtSum (pts : List (List Bool)) (wts : List Nat) (terms : List (List Lit))
    (hcorr : ∀ pr ∈ pts.zip wts, dnfVal terms pr.1 = true) :
    coveredG pts wts terms = wtSumG pts wts := by
  show (pts.zip wts).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0
    = ((pts.zip wts).map Prod.snd).sum
  have hfold := foldl_eq_map_sum (pts.zip wts)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

/-! ### THE GENERAL-S MASS CONTRADICTION -/

/-- THE GENERAL-S PACKING CONTRADICTION (the landed `no_correct_12_dnf`, abstracted):
a correct s-term DNF on a weighted certificate forces covered = total, covered ≤ s·b,
and total > s·b - impossible. The per-instance scan (the load bound) enters only
through the `hload` hypothesis; the OFF-exclusion through `hoff`. -/
theorem no_correctG (n : Nat) (pts : List (List Bool)) (wts : List Nat)
    (off : List (List Bool)) (hon : ∀ p ∈ pts, satOfBits p = true)
    (hoffsat : ∀ o ∈ off, satOfBits o = false)
    (hplen : ∀ p ∈ pts, p.length = n)
    (terms : List (List Lit)) (s : Nat) (b : Nat) (hcount : terms.length = s)
    (hoff : ∀ t ∈ terms, ∀ o ∈ off, termSat t o = false)
    (hload : ∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG pts wts t ≤ b)
    (hwt : s * b < wtSumG pts wts)
    (hcorr : ∀ a ∈ pts ++ off, dnfVal terms a == satOfBits a) : False := by
  have hload' : ∀ t ∈ terms, loadG pts wts t ≤ b := by
    intro t ht
    by_cases htl : t.length = n
    · exact hload t htl (hoff t ht)
    · rw [loadG_zero_of_len pts wts n t hplen htl]
      exact Nat.zero_le b
  have hzip : ∀ pr ∈ pts.zip wts, dnfVal terms pr.1 = true := by
    intro pr hpr
    have hmem : pr.1 ∈ pts := zip_mem_fst pts wts pr hpr
    have hbit := hcorr pr.1 (List.mem_append.mpr (Or.inl hmem))
    rw [hon pr.1 hmem] at hbit
    simpa using hbit
  have h1 := coveredG_eq_wtSum pts wts terms hzip
  have h2 := coveredG_le_sum pts wts terms
  have h3 := map_loadG_le pts wts terms b hload'
  rw [hcount] at h3
  have hcomm : b * s = s * b := Nat.mul_comm b s
  omega

/-- THE KILLING FORM: a packing certificate kills every s-term DNF on it. -/
theorem kills (n : Nat) (pts : List (List Bool)) (wts : List Nat) (off : List (List Bool))
    (b : Nat) (hplen : ∀ p ∈ pts, p.length = n) (hon : ∀ p ∈ pts, satOfBits p = true)
    (hoffsat : ∀ o ∈ off, satOfBits o = false)
    (hload : ∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG pts wts t ≤ b)
    (terms : List (List Lit)) (s : Nat) (hcount : terms.length = s)
    (hwt : s * b < wtSumG pts wts) :
    ¬ ∀ a ∈ pts ++ off, dnfVal terms a == satOfBits a := by
  intro hall
  have hoff : ∀ t ∈ terms, ∀ o ∈ off, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hbit := hall o (List.mem_append.mpr (Or.inr ho))
      rw [hdv, hoffsat o ho] at hbit
      simp at hbit
  exact no_correctG n pts wts off hon hoffsat hplen terms s b hcount hoff hload hwt hall

/-! ### The two certificate obligations (the strata-union's two sides) -/

/-- THE PACKING CERTIFICATE at budget s (the per-s obligation the strata recursions
must supply): a size-uniform weighted certificate meeting the 2(s+1) SIZE bound,
the per-term load bound, and the strict mass bound s·b < total. Stratum I supplies
it with 0/1 weights (the separated-packing form); Stratum II with fractional
(dydadic, scaled) weights (record run 199). -/
def PackingCert (s : Nat) : Prop :=
  ∃ (n : Nat) (pts : List (List Bool)) (wts : List Nat) (off : List (List Bool)) (b : Nat),
    (∀ p ∈ pts, p.length = n) ∧ (∀ o ∈ off, o.length = n) ∧
    (∀ p ∈ pts, satOfBits p = true) ∧ (∀ o ∈ off, satOfBits o = false) ∧
    (pts.length + off.length ≤ 2 * (s + 1)) ∧
    (∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG pts wts t ≤ b) ∧
    (s * b < wtSumG pts wts)

/-- The mass-only certificate (no size bound): what the landed n=10 s=12 datum meets
(18 weighted ON points + 33 OFF points, total 25 > 12·2). Its 51-point certificate
does NOT meet the 2(s+1) bound - that is exactly the record's residual (i), the
"full-certificate sizes at n=10 vs the 2(s+1) bound" (run 194, line 11299). Named,
not assumed empty. -/
def WCert (s : Nat) : Prop :=
  ∃ (n : Nat) (pts : List (List Bool)) (wts : List Nat) (off : List (List Bool)) (b : Nat),
    (∀ p ∈ pts, p.length = n) ∧ (∀ o ∈ off, o.length = n) ∧
    (∀ p ∈ pts, satOfBits p = true) ∧ (∀ o ∈ off, satOfBits o = false) ∧
    (∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG pts wts t ≤ b) ∧
    (s * b < wtSumG pts wts)

/-- A PackingCert yields the UniformLadder instance at s. -/
theorem packing_instance (s : Nat) (h : PackingCert s) :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (s + 1) ∧
      (∀ terms : List (List Lit), terms.length = s →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  obtain ⟨n, pts, wts, off, b, hplen, holen, hon, hoffsat, hsize, hload, hwt⟩ := h
  refine ⟨n, pts ++ off, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact hplen a hm
    · exact holen a hm
  · rw [List.length_append]
    exact hsize
  · intro terms hcount hall
    exact kills n pts wts off b hplen hon hoffsat hload terms s hcount hwt hall

/-- A WCert yields the resistance instance at s (no size bound). -/
theorem wcert_instance (s : Nat) (h : WCert s) :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = s →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  obtain ⟨n, pts, wts, off, b, hplen, holen, hon, hoffsat, hload, hwt⟩ := h
  refine ⟨n, pts ++ off, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact hplen a hm
    · exact holen a hm
  · intro terms hcount hall
    exact kills n pts wts off b hplen hon hoffsat hload terms s hcount hwt hall

/-! ### THE ASSEMBLIES (Move-3 obligation (iv), the strata-union) -/

/-- THE APEX REDUCTION (packing route): the general-s step is exactly the per-s
PackingCert family. The strata recursions' content is the remaining obligation. -/
theorem uniformladder_of_packing (h : ∀ s, PackingCert s) : UniformLadder :=
  fun s => packing_instance s (h s)

/-- THE APEX REDUCTION (mass-only route). -/
theorem uniformladder_of_wcert (h : ∀ s, WCert s) :
    ∀ s : Nat, ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = s →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  fun s => wcert_instance s (h s)
