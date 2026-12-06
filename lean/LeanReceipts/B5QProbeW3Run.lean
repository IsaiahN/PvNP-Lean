import LeanReceipts.B5QFalsifierW3
import LeanReceipts.B5QS2Scan6s3Full
import LeanReceipts.B5QUcertLarge

/- B5QProbeW3Run: THE WIDTH-BOUNDARY FALSIFIER PROBE AT w = 3 - the explicit
witness. The probe (B5QFalsifierW3.ProbeW3 = MisclassAtPF cert6s2 2 3 6 p6)
asks whether every cert-correct support-3 width-6 fragment pair with a
richSize-2 rest errs at the entering point p6. VERDICT: NO - a counterexample
pair EXISTS, exhibited below, all kernel-checked (decide + rfl only). The
witness: ONE three-wire head gate on wires [0, 1, 2] whose truth table fires
on the three ON cert points (pt6_0, pt6_2, pt6_4) and is FALSE on every OFF
point (pt6_1, pt6_3, p6), plus two always-false rest gates padding richSize
to exactly 2. The six relevant inputs project to SIX DISTINCT rows on wires
[0, 1, 2] (000 / 010 / 011 / 100 / 101 / 110), so one gate separates all of
them - impossible at w = 2 (the kernel-checked prodDodgeFree6s2_eval shows
the census-product level dodge-free there; the head here has support 3 and
is NOT in censusClass6, banked as probeW3_g_not_census). The exhibit pair is
also OUTSIDE the 6s3 census-product rest class (richSize 2 vs 3), so the
certified 6s3 census-product scan does not see it - the probe's fragment
level is exactly where the falsifier lives. NO P VS NP CLAIM - the verdict
feeds the width-boundary map only. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The 3-wire nodup (the G3 pattern's tactic form, comma-safe). -/
theorem nodup3w (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a :: b :: c :: []).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with h | h
    · exact hab h
    · rcases List.mem_cons.mp h with h' | h'
      · exact hac h'
      · exact absurd h' List.not_mem_nil
  · refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hbc h
      · exact absurd h List.not_mem_nil
    · exact List.nodup_singleton c

/-- The always-false rest gate (empty support, constant false). -/
def probeW3_d : MidRich := G0c false

/-- THE HEAD GATE: the 3-wire gate on wires [0, 1, 2] firing on rows 2, 3, 4
(the projections of pt6_0 = 010, pt6_4 = 011, pt6_2 = 100) and silent on rows
0, 1, 5, 6, 7 (pt6_1 = 000, pt6_3 = 101, p6 = 110 among them). MSB-first over
[0, 1, 2] per patIdx's row convention (the G2/G3 pattern, tt length 8). -/
def probeW3_g : MidRich :=
  MidRich.mk [0, 1, 2] [false, false, true, true, true, false, false, false] rfl
    (nodup3w 0 1 2 (by decide) (by decide) (by decide))

/-- THE REST: two always-false gates - richSize exactly 2 (the probe's rung). -/
def probeW3_rest : Ac0Rich := Ac0Rich.mk [probeW3_d, probeW3_d]

/-- The exhibit's head has support EXACTLY 3 (it uses the widening). -/
theorem probeW3_g_supp_len : probeW3_g.wires.length = 3 := rfl

/-- The exhibit's gates as a literal 3-gate list. -/
theorem probeW3_pair_gates :
    (pairCirc probeW3_g probeW3_rest).gates
      = [probeW3_g, probeW3_d, probeW3_d] := rfl

/-- The exhibit's check: cert-correct on ALL of cert6s2 AND silent at p6. -/
def probeW3_check : Bool :=
  cert6s2.all (fun a => evalRich (pairCirc probeW3_g probeW3_rest) a == satOfBits a) &&
  (evalRich (pairCirc probeW3_g probeW3_rest) p6 == satOfBits p6)

theorem probeW3_check_true : probeW3_check = true := by decide

/-- The exhibit is CERT-CORRECT on cert6s2 (defeats3's form). -/
theorem probeW3_defeats :
    B5F.defeats3 cert6s2 (pairCirc probeW3_g probeW3_rest) := by
  intro a ha
  have h := B5L.all_extract
    (fun a => evalRich (pairCirc probeW3_g probeW3_rest) a == satOfBits a)
    cert6s2 (Bool.and_eq_true_iff.mp probeW3_check_true).1 a ha
  exact beqTrue_eq h

/-- The exhibit is SILENT at the entering point p6 (the dodge's other half). -/
theorem probeW3_silent :
    evalRich (pairCirc probeW3_g probeW3_rest) p6 = satOfBits p6 :=
  beqTrue_eq (Bool.and_eq_true_iff.mp probeW3_check_true).2

/-- The exhibit is in the support-w = 3 fragment (every gate at most 3 wires). -/
theorem probeW3_support3 :
    richSupportW (pairCirc probeW3_g probeW3_rest) 3 := by
  intro g' hg'
  rw [probeW3_pair_gates] at hg'
  rcases List.mem_cons.mp hg' with he | hmem
  · rw [he]
    rw [probeW3_g_supp_len]
  · rcases List.mem_cons.mp hmem with he | he
    · rw [he]
      have h : probeW3_d.wires.length = 0 := rfl
      rw [h]
      exact Nat.zero_le 3
    · rcases List.mem_singleton.mp he with he
      rw [he]
      have h : probeW3_d.wires.length = 0 := rfl
      rw [h]
      exact Nat.zero_le 3

/-- The exhibit is full-width at n = 6 (every wire below 6). -/
theorem probeW3_width6 :
    richWidth 6 (pairCirc probeW3_g probeW3_rest) := by
  intro g' hg' i hi
  rw [probeW3_pair_gates] at hg'
  rcases List.mem_cons.mp hg' with he | hmem
  · rw [he] at hi
    have hw : probeW3_g.wires = [0, 1, 2] := rfl
    rw [hw] at hi
    rcases List.mem_cons.mp hi with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · rcases List.mem_singleton.mp h with h
        omega
  · rcases List.mem_cons.mp hmem with he | he
    · rw [he] at hi
      have hw : probeW3_d.wires = ([] : List Nat) := rfl
      rw [hw] at hi
      exact absurd hi List.not_mem_nil
    · rcases List.mem_singleton.mp he with he
      rw [he] at hi
      have hw : probeW3_d.wires = ([] : List Nat) := rfl
      rw [hw] at hi
      exact absurd hi List.not_mem_nil

/-- **THE COUNTEREXHIBIT (the probe's verdict, outcome (a) BANKED):** the
falsifier's condition HOLDS at w = 3 - the witness pair is cert-correct on
cert6s2, support-3, width-6, richSize-2 rest, and SILENT at p6. -/
theorem falsifierW3_exhibited : FalsifierW3 :=
  ⟨probeW3_g, probeW3_rest, rfl, probeW3_support3, probeW3_width6,
    ⟨rfl, probeW3_defeats⟩, probeW3_silent⟩

/-- **THE PROBE'S VERDICT (PROVEN):** ProbeW3 = MisclassAtPF cert6s2 2 3 6 p6
is REFUTED - the kernel-checked exhibit plugs into the misclassification
obligation's own universal quantifier and kills it. -/
theorem probeW3_refuted : ¬ ProbeW3 :=
  falsifierW3_refutes falsifierW3_exhibited

/-- The exhibit sits EXACTLY at the boundary: its head has support 3, so the
pair is NOT in the w = 2 fragment - it is no counterexample to the w = 2
datum's statement, and the widening 2 -> 3 is what admits it. -/
theorem probeW3_exhibit_not_supp2 :
    ¬ richSupportW (pairCirc probeW3_g probeW3_rest) 2 := by
  intro h
  have h2 := h probeW3_g (List.mem_cons.mpr (Or.inl rfl))
  rw [probeW3_g_supp_len] at h2
  omega

/-- The exhibit's head is OUTSIDE the census class (every census gate has
support at most 2 - kernel-checked census6_support_true). -/
theorem probeW3_g_not_census : probeW3_g ∉ censusClass6 := by
  intro hmem
  have hall := List.all_eq_true.mp census6_support_true probeW3_g hmem
  obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hall
  have h2 : probeW3_g.wires.length ≤ 2 := of_decide_eq_true h1
  rw [probeW3_g_supp_len] at h2
  omega

/-- The exhibit's rest is OUTSIDE the 6s3 census-product rest class (richSize
2 vs 3) - the certified 6s3 census-product scan does not see the witness. -/
theorem probeW3_rest_not_restClass6s3 : probeW3_rest ∉ restClass6s3 := by
  intro hmem
  obtain ⟨i, j, k, _, _, _, hrst⟩ := mem_restClass6s3 hmem
  have h2 : richSize probeW3_rest = 2 := rfl
  rw [← hrst] at h2
  have h3 : richSize (restOf6s3 (i, j, k)) = 3 := by
    simp [restOf6s3, richSize, Ac0Rich.gates]
  omega

end B5Q
