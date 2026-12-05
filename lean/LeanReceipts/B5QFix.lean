import LeanReceipts.B5QDataDefsAll
import LeanReceipts.B5QFixRestSig
import LeanReceipts.B5QFixF6s2Err
import LeanReceipts.B5QFixF6s2Snd
import LeanReceipts.B5QFixF6s3Err
import LeanReceipts.B5QFixF6s3Snd
import LeanReceipts.B5QFixF6s3Val

/- /-- B5QFix: the umbrella - the family imports + the consumers. -/
/-

namespace B5Q

open B5F B5J B5L Step

theorem headSig6_len : headSig6.length = 164 := by decide

theorem restSig6s2_len : restSig6s2.length = 6747 := by decide

theorem headSigOk6_true : headSigOk6 = true := by decide

theorem headSigOk6_extract (i : Nat) (hi : i < censusClass6.length) :
    (headSig6.getD i []).getD 0 false = midEvalR (atG censusClass6 i) (cert6s2.getD 0 []) ∧
    ((headSig6.getD i []).getD 1 false = midEvalR (atG censusClass6 i) (cert6s2.getD 1 []) ∧
    ((headSig6.getD i []).getD 2 false = midEvalR (atG censusClass6 i) (cert6s2.getD 2 []) ∧
    ((headSig6.getD i []).getD 3 false = midEvalR (atG censusClass6 i) (cert6s2.getD 3 []) ∧
    ((headSig6.getD i []).getD 4 false = midEvalR (atG censusClass6 i) (cert6s2.getD 4 []) ∧
    (headSig6.getD i []).getD 5 false = midEvalR (atG censusClass6 i) p6))))) := by
  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == midEvalR e.1 p6))))))
    (zipW censusClass6 headSig6) headSigOk6_true
    (censusClass6.getD i G0, headSig6.getD i [])
    (zipW_mem G0 [] censusClass6 headSig6 (by rw [census6_len]; exact headSig6_len.symm) i hi)
  simp only [bool_and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2⟩

theorem restSigOk6s2_extract (j : Nat) (hj : j < restIdx6s2.length) :
    (restSig6s2.getD j []).getD 0 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 0 []) ∧
    ((restSig6s2.getD j []).getD 1 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 1 []) ∧
    ((restSig6s2.getD j []).getD 2 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 2 []) ∧
    ((restSig6s2.getD j []).getD 3 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 3 []) ∧
    ((restSig6s2.getD j []).getD 4 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD 4 []) ∧
    (restSig6s2.getD j []).getD 5 false = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) p6))))) := by
  have h := B5L.all_extract
    (fun e => (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
      ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
      ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
      ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
      ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
      (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))
    (zipW restIdx6s2 restSig6s2) restSigOk6s2_true
    (restIdx6s2.getD j (0, 0), restSig6s2.getD j [])
    (zipW_mem (0, 0) [] restIdx6s2 restSig6s2 (by rw [restIdx6s2_len]; exact restSig6s2_len.symm) j hj)
  simp only [bool_and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2.1, beq_iff_eq.mp h.2.2.1,
    beq_iff_eq.mp h.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.1, beq_iff_eq.mp h.2.2.2.2.2⟩

theorem F6s2_len : F6s2idx.length = 2716 := by decide

theorem F6s2_nodup : F6s2idx.Nodup := by decide

theorem F6s2_valid : (F6s2idx.all (fun e =>
  e.1 < censusClass6.length && e.2 < restIdx6s2.length)) = true := by decide

/-- **THE PRODUCT DATUM AT n = 6 s = 2, THE SIG LEVEL (PROVEN):** the group scan
+ the coverage lift the dodge = 0 datum to the whole census product — the
kernel-checked fire-set decomposition's exact verdict. -/

theorem prodDodgeFree6s2_sig :
    ∀ i j, i < censusClass6.length → j < restIdx6s2.length →
      compat6 i j = true → pFire6 i j = true := by
  intro i j hi hj hcomp
  have hcov := all_atD (fun hs => hs ∈ headSigGrp6) headSig6 [] headCov6_true i
    (by rw [headSig6_len]; exact hi)
  have rcov := all_atD (fun rs => rs ∈ restSigGrp6s2) restSig6s2 [] restCov6s2_true j
    (by rw [restIdx6s2_len]; exact hj)
  have gs := B5L.all_extract
    (fun hs => restSigGrp6s2.all (fun rs => !(compatS hs rs) || pFireS hs rs))
    headSigGrp6 grpScan6s2_true (headSig6.getD i []) hcov
  rw [all_atD _ restSigGrp6s2 [] gs (restSig6s2.getD j []) rcov] at gs
  have hpf : pFire6 i j = true := by
    have hb : (!(compatS (headSig6.getD i []) (restSig6s2.getD j []))) = false := by
      show (!(compat6 i j)) = false
      rw [hcomp]
    rw [hb] at gs
    simp only [Bool.false_or] at gs
    unfold pFire6 pFireS
    exact gs
  exact hpf

/-- **THE SIG BRIDGE (PROVEN):** a cert-correct census-product pair is
signature-compatible (the sigs ARE the evals — the verification lemmas above). -/

theorem compat6_bridge {g : MidRich} {rest : Ac0Rich} {i j : Nat}
    (hi : i < censusClass6.length) (hj : j < restIdx6s2.length)
    (hgi : atG censusClass6 i = g) (hrj : restOf6s2 (restIdx6s2.getD j (0, 0)) = rest)
    (hF : B5F.defPairF3 cert6s2 2 g rest) : compat6 i j = true := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := headSigOk6_extract i hi
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := restSigOk6s2_extract j hj
  rw [hgi] at s0 s1 s2 s3 s4 s5
  rw [hrj] at r0 r1 r2 r3 r4 r5
  have hlab0 := certLab6_at 0 (by norm_num)
  have hlab1 := certLab6_at 1 (by norm_num)
  have hlab2 := certLab6_at 2 (by norm_num)
  have hlab3 := certLab6_at 3 (by norm_num)
  have hlab4 := certLab6_at 4 (by norm_num)
  have hp0 : (midEvalR g (cert6s2.getD 0 []) || evalRich rest (cert6s2.getD 0 []))
      = satOfBits (cert6s2.getD 0 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 0 []) = satOfBits (cert6s2.getD 0 [])
    exact hF.2 _ (pt6_mem 0 (by norm_num))
  have hp1 : (midEvalR g (cert6s2.getD 1 []) || evalRich rest (cert6s2.getD 1 []))
      = satOfBits (cert6s2.getD 1 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 1 []) = satOfBits (cert6s2.getD 1 [])
    exact hF.2 _ (pt6_mem 1 (by norm_num))
  have hp2 : (midEvalR g (cert6s2.getD 2 []) || evalRich rest (cert6s2.getD 2 []))
      = satOfBits (cert6s2.getD 2 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 2 []) = satOfBits (cert6s2.getD 2 [])
    exact hF.2 _ (pt6_mem 2 (by norm_num))
  have hp3 : (midEvalR g (cert6s2.getD 3 []) || evalRich rest (cert6s2.getD 3 []))
      = satOfBits (cert6s2.getD 3 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 3 []) = satOfBits (cert6s2.getD 3 [])
    exact hF.2 _ (pt6_mem 3 (by norm_num))
  have hp4 : (midEvalR g (cert6s2.getD 4 []) || evalRich rest (cert6s2.getD 4 []))
      = satOfBits (cert6s2.getD 4 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 4 []) = satOfBits (cert6s2.getD 4 [])
    exact hF.2 _ (pt6_mem 4 (by norm_num))
  unfold compat6 compatS
  rw [s0, r0, s1, r1, s2, r2, s3, r3, s4, r4, hp0, hp1, hp2, hp3, hp4,
    hlab0, hlab1, hlab2, hlab3, hlab4]
  simp

theorem pFire6_bridge {g : MidRich} {rest : Ac0Rich} {i j : Nat}
    (hi : i < censusClass6.length) (hj : j < restIdx6s2.length)
    (hgi : atG censusClass6 i = g) (hrj : restOf6s2 (restIdx6s2.getD j (0, 0)) = rest)
    (hcomp : compat6 i j = true) :
    evalRich (pairCirc g rest) p6 = true := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := headSigOk6_extract i hi
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := restSigOk6s2_extract j hj
  rw [hgi] at s5
  rw [hrj] at r5
  have hpf := prodDodgeFree6s2_sig i j hi hj hcomp
  unfold pFire6 pFireS at hpf
  rw [B5F.evalRich_pairCirc, ← s5, ← r5]
  exact hpf

/-- **THE PRODUCT DATUM AT n = 6 s = 2, THE EVAL LEVEL (PROVEN):** every
cert-correct census-product pair errs at the entering point — the kernel-checked
scan's lift to the actual circuits (the sigs ARE the evals). -/

theorem prodDodgeFree6s2_eval :
    ∀ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass6 → rest ∈ restClass6s2 →
      richSize rest = 2 → B5F.defeats3 cert6s2 (pairCirc g rest) →
      evalRich (pairCirc g rest) p6 ≠ satOfBits p6 := by
  intro g rest hg hrest _hsize hcorr
  obtain ⟨i, hi, hgi⟩ := mem_atG hg
  obtain ⟨j, hj, hrj⟩ := mem_restClass6s2 hrest
  have hcomp := compat6_bridge hi hj hgi hrj ⟨_hsize, hcorr⟩
  rw [pFire6_bridge hi hj hgi hrj hcomp, p6_off]
  exact fun hcon => Bool.noConfusion hcon

theorem F6s2_err_mem : ∀ pr ∈ Fpairs6s2,
    evalRich (pairCirc pr.1 pr.2) p6 ≠ satOfBits p6 := by
  intro pr hpr
  have h := B5L.all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)
    Fpairs6s2 F6s2_err_true pr hpr
  rw [p6_off]
  cases hh : evalRich (pairCirc pr.1 pr.2) p6 with
  | false => rw [hh] at h; simp at h
  | true => exact fun hcon => Bool.noConfusion hcon

theorem F6s2_defeats3 : ∀ pr ∈ Fpairs6s2,
    B5F.defeats3 cert6s2 (pairCirc pr.1 pr.2) := by
  intro pr hpr a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have h := B5L.all_extract (fun pr => (List.range 5).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))
    Fpairs6s2 F6s2_sound_true pr hpr
  have h' := B5L.all_extract
    (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)
    (List.range 5) h k (List.mem_range.mpr hk)
  rw [certLab6_at k hk] at h'
  rw [← hget]
  exact beq_iff_eq.mp h'

theorem resist6s2_l1_true : resist6s2_l1 = true := by decide

theorem F6s3_err_mem : ∀ pr ∈ Fpairs6s3,
    evalRich (pairCirc pr.1 pr.2) p6 ≠ satOfBits p6 := by
  intro pr hpr
  have h := B5L.all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)
    Fpairs6s3 F6s3_err_true pr hpr
  rw [p6_off]
  cases hh : evalRich (pairCirc pr.1 pr.2) p6 with
  | false => rw [hh] at h; simp at h
  | true => exact fun hcon => Bool.noConfusion hcon

theorem F6s3_defeats3 : ∀ pr ∈ Fpairs6s3,
    B5F.defeats3 cert6s2 (pairCirc pr.1 pr.2) := by
  intro pr hpr a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have h := B5L.all_extract (fun pr => (List.range 5).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))
    Fpairs6s3 F6s3_sound_true pr hpr
  have h' := B5L.all_extract
    (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)
    (List.range 5) h k (List.mem_range.mpr hk)
  rw [certLab6_at k hk] at h'
  rw [← hget]
  exact beq_iff_eq.mp h'

theorem F8s3_valid : (F8s3idx.all (fun e =>
  e.1 < censusClass8.length && e.2.1 < censusClass8.length &&
  e.2.2.1 < censusClass8.length && e.2.2.2 < censusClass8.length)) = true := by decide

theorem F8s3_err_mem : ∀ pr ∈ Fpairs8s3,
    evalRich (pairCirc pr.1 pr.2) p8 ≠ satOfBits p8 := by
  intro pr hpr
  have h := B5L.all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p8 == true)
    Fpairs8s3 F8s3_err_true pr hpr
  rw [p8_off]
  cases hh : evalRich (pairCirc pr.1 pr.2) p8 with
  | false => rw [hh] at h; simp at h
  | true => exact fun hcon => Bool.noConfusion hcon

theorem F8s3_defeats3 : ∀ pr ∈ Fpairs8s3,
    B5F.defeats3 cert8s3 (pairCirc pr.1 pr.2) := by
  intro pr hpr a ha
  obtain ⟨k, hk, hget⟩ := mem_getD (d := ([] : List Bool)) ha
  have h := B5L.all_extract (fun pr => (List.range 15).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert8s3.getD k []) == atB certLab8s3 k))
    Fpairs8s3 F8s3_sound_true pr hpr
  have h' := B5L.all_extract
    (fun k => evalRich (pairCirc pr.1 pr.2) (cert8s3.getD k []) == atB certLab8s3 k)
    (List.range 15) h k (List.mem_range.mpr hk)
  rw [certLab8s3_at k hk] at h'
  rw [← hget]
  exact beq_iff_eq.mp h'

theorem F8s2_err : ∀ pr ∈ Fpairs8s2,
    evalRich (pairCirc pr.1 pr.2) p8 ≠ satOfBits p8 := by
  intro pr hpr
  exact absurd hpr (by simp [Fpairs8s2])

theorem F8s2_defeats3 : ∀ pr ∈ Fpairs8s2,
    B5F.defeats3 cert8s2 (pairCirc pr.1 pr.2) := by
  intro pr hpr
  exact absurd hpr (by simp [Fpairs8s2])

/-- The resistance check at n = 8 s = 2, PROVEN by 298 SMALL kernel reductions:
one bounded index case at a time (`interval_cases`), instead of one giant nested
`decide` term over the whole census × certificate product (which ballooned the
kernel elaboration). -/

theorem resist8s2_l1_true : resist8s2_l1 = true := by
  unfold resist8s2_l1
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < censusClass8.length := List.mem_range.mp hi
  rw [census8_len] at hi'
  interval_cases i <;> decide

/-- The resistance check at n = 8 s = 3, PROVEN by 298 SMALL kernel reductions
(the same per-index bound as the n = 8 s = 2 twin). -/

theorem resist8s3_l1_true : resist8s3_l1 = true := by
  unfold resist8s3_l1
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < censusClass8.length := List.mem_range.mp hi
  rw [census8_len] at hi'
  interval_cases i <;> decide


end B5Q




end B5Q
