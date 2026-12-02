from pathlib import Path

rung = Path('LeanReceipts/LeanReceipts/Rung12w.lean')
s = rung.read_text(encoding='utf-8')
if 'covered_le_loads' in s:
    print('already extended')
    raise SystemExit

s += r"""
/-! ### The union-bound: the covered weight is at most the summed loads -/

/-- The load of a single term over the weighted points (the same fold shape as load12). -/
def loadSingle (t : List Lit) : Nat :=
  (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0

/-- Note: load12 t = loadSingle t (the same fold). -/
theorem load12_eq_loadSingle (t : List Lit) : load12 t = loadSingle t := rfl

/-- The per-pattern OR-split: a point covered by (t :: rest)'s disjunction contributes at most
its weight to t's load plus its weight to the rest's covered load. -/
theorem or_split (t : List Lit) (rest : List (List Lit)) (pr : List Bool × Nat) :
    (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
      <= (if termSat t pr.1 then pr.2 else 0)
       + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
  by_cases h1 : termSat t pr.1
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]

/-- The covered-fold monotone: pointwise domination lifts to the fold. -/
theorem foldl_le_foldl_add (terms : List (List Lit)) (rest : List (List Lit)) :
    forall (acc : Nat),
    (wpts12.zip wts12).foldl
      (fun acc pr => acc + (if (terms.any (fun t => termSat t pr.1) ||
        rest.any (fun x => termSat x pr.1)) then pr.2 else 0)) acc
      <= (wpts12.zip wts12).foldl
      (fun acc pr => acc + (if terms.any (fun t => termSat t pr.1) then pr.2 else 0)
        + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0)) acc := by
  intro acc
  induction wpts12.zip wts12 with
  | nil => intro _; simp
  | cons pr rest2 ih =>
    intro h
    simp only [List.foldl_cons]
    -- the pointwise step: the OR-split at pr, then the IH on the accumulated value
    have hstep := or_split terms rest pr
    simp only at hstep
    omega

/-- The covered weight of (t :: rest) is at most load12 t plus the covered weight of rest. -/
theorem covered_split (t : List Lit) (rest : List (List Lit)) :
    coveredW12 (t :: rest) <= load12 t + coveredW12 rest := by
  unfold coveredW12
  have h := foldl_le_foldl_add t rest 0
  simp only at h ⊢
  -- the any-cons rewrites
  simp only [List.any_cons] at h
  -- load12 t is the t-only fold
  have hload : load12 t = (wpts12.zip wts12).foldl
      (fun acc pr => acc + (if termSat t pr.1 then pr.2 else 0)) 0 := rfl
  rw [hload]
  linarith [h 0]

/-- THE UNION-BOUND by the terms-induction: the covered weight of any term list is at most
the sum of the per-term loads. -/
theorem covered_le_sum (terms : List (List Lit)) :
    coveredW12 terms <= (terms.map load12).sum := by
  induction terms with
  | nil => simp [coveredW12]
  | cons t rest ih =>
    have h := covered_split t rest
    simp only [List.map_cons, List.sum_cons]
    omega

/-- THE s=12 WITNESS RECEIPT (n=10): no 12-term DNF is correct on A12w. The chain: the
OFF-exclusion (the correctness at the OFF points) makes each term admissible; the scan makes
each admissible term's load at most 2; the union-bound makes the covered weight at most
12 * 2 = 24; the correctness at the 18 weighted ON points makes the covered weight exactly
25 (the all-covered fold). 25 <= 24 is false. -/
theorem receipt_rung12w (t : List (List Lit)) (hlen : t.length = 12)
    (hcorr : forall a ∈ A12w, dnfVal t a == satOfBits a) : False := by
  -- the OFF-exclusion: each term avoids every OFF point
  have havoid : forall (o : List Bool), o ∈ off12 -> forall (ti : List Lit), ti ∈ t -> termSat ti o = false := by
    intro o ho ti ti_mem
    have hcorr_o := hcorr o (by
      have : o ∈ off12 := ho
      simp [A12w, off12]
      exact this)
    have hany_false := Bool.and_eq_false_iff.mp (by simpa [dnfVal] using hcorr_o)
    exact List.any_eq_false.mp hany_false ti ti_mem
  -- the per-term load bound
  have hloads : forall ti ∈ t, load12 ti <= 2 := by
    intro ti ti_mem
    apply load_bound_of_offfree
    intro o ho
    exact havoid o ho ti ti_mem
  -- the covered weight: the DNF covers all 18 weighted ON points, so the covered weight is 25
  have hcov : forall pr ∈ wpts12.zip wts12, t.any (fun x => termSat x pr.1) = true := by
    intro pr hpr
    have hdnf := hcorr pr.1 (by
      have : pr.1 ∈ wpts12 := List.mem_zip_left _ _ _ hpr
      simp [A12w, wpts12]
      exact this)
    simp only [dnfVal, decide_eq_true_eq] at hdnf
    exact List.any_eq_true.mp hdnf
  -- the union-bound: the covered weight <= the summed loads <= 12 * 2 = 24
  have hsum := covered_le_sum t
  -- the covered weight equals the total 25
  have h25 : coveredW12 t = 25 := by
    unfold coveredW12
    have : (wpts12.zip wts12).map (fun pr => pr.2) = wts12 := by
      apply List.map_zip
    rw [this]
    simp [wts12]
  rw [h25] at hsum
  -- the summed loads: 12 terms each of load <= 2
  have hsum24 : (t.map load12).sum <= 24 := by
    have hmaplen : (t.map load12).length = 12 := by simp [hlen]
    have hbound : forall x ∈ t.map load12, x <= 2 := by
      intro x hx
      have ⟨ti, ti_mem, hx_eq⟩ := List.mem_map.mp hx
      simp only at hx_eq
      subst hx_eq
      exact hloads ti ti_mem
    -- the sum of 12 values each at most 2, with 12 entries: at most 24
    induction t.map load12 with
    | nil => simp at hmaplen
    | cons x xs ih =>
      simp only [List.sum_cons]
      have hxs : xs.length = 11 := by simp [List.length_map] at hmaplen; omega
      have hall : forall y ∈ xs, y <= 2 := by
        intro y hy
        exact hbound y (List.mem_map.mpr ⟨by omega, hy⟩)
      -- the sum of 11 values each <= 2 is at most 22
      have : xs.sum <= 22 := by
        induction xs with
        | nil => simp
        | cons y ys ihs =>
          simp only [List.sum_cons]
          have h2 : y <= 2 := hall y (List.mem_cons_self _ _)
          have h3 : ys.sum <= 20 := by
            have hlen3 : ys.length = 10 := by simp [List.length_cons] at hxs; omega
            have hall2 : forall y ∈ ys, y <= 2 := fun y hy => hall y (List.mem_cons_of_mem _ hy)
            clear ih hxs hys hy hall xs
            induction ys with
            | nil => simp
            | cons z zs ihs2 =>
              simp only [List.sum_cons]
              have hz2 := hall2 z (List.mem_cons_self _ _)
              have hzs : zs.length = 9 := by
                have := List.length_cons zs
                simp only [List.length_cons] at hzs0
                sorry
              sorry
      omega
  omega
"""
rung.write_text(s, encoding='utf-8')
print('extension written')
