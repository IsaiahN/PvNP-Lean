#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE FIRST PER-S SCAN RECEIPT (s=2, n=8, A5) - the Rung12w chunked pattern.

Emits the five Lean modules (UTF-8, no BOM, LF):
  Rung2wDefs      - the data (the ON/OFF split of the landed A5, load2, wCheck2, allW2)
  Rung2wChunks    - the 4 heavy kernel-decides (allW2 11 (2048*k), k<4; 6561 patterns,
                    4 chunks of 2^11 cover [0,8192) >= 3^8)
  Rung2wScan      - the conjunction receipt + the And-intro chain (zero kernel-evals)
  Rung2Assembly   - patOf_8_bounded + allW2_cover + load2_le_1 + no_correct_2_dnf
  ApexInstances2  - the ledger binding: wcert2/wcert_instance_s2/packingcert_s2/
                    apex_family_s2 - the ApexRemaining family's first PackingCert member

Ground truth (gen_scan_s2_map.py): scan_fails=0 over all 6561 patterns,
max admissible load = 1, total 3 > 2*1, size 5 <= 6. NO P=NP CLAIM.
"""
import os

ROOT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'

HDR = '/-! ### The first per-s scan receipt (s=2): the chunked route (Rung12w pattern). -/'

DEFS = r'''import LeanReceipts.Statement

/-!
# Rung2wDefs — the s=2 stratum's scan data (n=8, the landed A5 certificate)

The APEX LEDGER's first per-s scan receipt: the s=2 stratum's cert-correct emptiness
over its DNF enumeration. The certificate is the landed A5 (Statement.lean, run 186's
extraction) split into its 3 weighted ON points (uniform weight 1) and its 2 OFF
points — the same five points, in ON-then-OFF order (the kills-shape needs the split).

GROUND TRUTH (gen_scan_s2_map.py, the complete 6,561-pattern scan): every pattern
either errs on an OFF point or carries load at most 1; total 3 > 2 * 1; the 5-point
certificate is within the 2*(2+1) = 6 size bound.

DECIDE-COST MAP: the only kernel decides are the 4 chunk-rfl's (Rung2wChunks) —
each expands 2^11 = 2048 leaf checks, each leaf ~42 litSat evals = 0.08x the landed
s=12 chunk leaf. No other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The data (the A5 split: ON-then-OFF) -/

/-- The 3 weighted ON points of A5 (a = '01000000', NOT-FALSE = '10000000',
a2 = '10100100' — the landed A5's ON members, in A5 order). -/
def onPts2 : List (List Bool) :=
  [false :: true :: List.replicate 6 false,
   true :: List.replicate 7 false,
   true :: false :: true :: false :: false :: true :: List.replicate 2 false]

/-- The uniform weights (the Stratum-I regime: every admissible subcube covers at
most one ON point, so M = 1 — the rung-two dual certificate's measure, scaled to
integers by 1). -/
def onWts2 : List Nat := [1, 1, 1]

/-- The 2 OFF points of A5 (FALSE = '00000000', OFF2 = '10100000'). -/
def offPts2 : List (List Bool) :=
  [List.replicate 8 false,
   true :: false :: true :: List.replicate 5 false]

/-- The 5-point s=2 certificate: the A5 points in ON-then-OFF order. -/
def A5w : List (List Bool) := onPts2 ++ offPts2

/-- The load of a pattern over the weighted ON points (the landed load12 at s=2). -/
def load2 (p : List Lit) : Nat :=
  (onPts2.zip onWts2).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such a
term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck2 (j : Nat) : Bool :=
  let p := patOf 8 j
  (offPts2.any (fun o => termSat p o)) || decide (load2 p ≤ 1)

/-- The chunked 3-ary scan over all 3^8 patterns (the landed allW12's shape). -/
def allW2 : Nat → Nat → Bool
  | 0, lo => wCheck2 lo
  | fuel + 1, lo => allW2 fuel lo && allW2 fuel (lo + 2 ^ fuel)
'''

CHUNKS = r'''import LeanReceipts.Rung2wDefs

-- THE CHUNK FILE (the Rung12wC pattern, 4 heavy kernel-decides): each theorem is one
-- rfl that expands 2^11 = 2048 leaf checks; 4 chunks cover [0, 8192) >= 3^8 = 6561.
-- Each leaf is ~42 litSat evals (0.08x the landed s=12 chunk leaf).

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk2_0 : allW2 11 0 = true := rfl
theorem wchunk2_1 : allW2 11 2048 = true := rfl
theorem wchunk2_2 : allW2 11 4096 = true := rfl
theorem wchunk2_3 : allW2 11 6144 = true := rfl
'''

SCAN = r'''import LeanReceipts.Rung2wChunks

/-!
# Rung2wScan — the s=2 scan receipt's conjunction form (zero kernel-evals)

The 4 chunk-theorems AND-composed (the landed ReceiptRung12wFull's shape): the proof
is the right-nested And-intro chain — a tiny proof term, no evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=2 SCAN RECEIPT (the conjunction form): the full scan over all 3^8 patterns
stated as the 4 chunk-theorems AND-composed. -/
def ReceiptRung2wFull : Prop :=
  (allW2 11 0 = true)
    ∧ (allW2 11 2048 = true)
    ∧ (allW2 11 4096 = true)
    ∧ (allW2 11 6144 = true)

theorem receipt_scan_rung2w_full : ReceiptRung2wFull :=
  ⟨wchunk2_0, ⟨wchunk2_1, ⟨wchunk2_2, wchunk2_3⟩⟩⟩

/-- THE s=2 SCAN RECEIPT (the def-upgrade alias, the landed receipt_scan_rung12w's
shape). -/
def ReceiptRung2w : Prop := ReceiptRung2wFull

theorem receipt_scan_rung2w : ReceiptRung2w := receipt_scan_rung2w_full
'''

ASM = r'''import LeanReceipts.Rung2wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung2Assembly — the s=2 receipt: no 2-term DNF is correct on A5w

THE FIRST PER-S SCAN RECEIPT (`no_correct_2_dnf`, the landed `no_correct_12_dnf`'s
s=2 mirror): the scan (Rung2wScan) supplies the load bound; the foldl kit
(Rung12Assembly, landed) supplies the union-bound; the mass contradiction
3 > 2 * 1 closes. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The scan-bridging (the landed allW12_cover route, at w=8) -/

theorem allW2_cover (fuel lo : Nat) (h : allW2 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck2 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW2] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk2_key (k : Nat) (hk : k < 4) : allW2 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk2_0
  | 1 => exact wchunk2_1
  | 2 => exact wchunk2_2
  | 3 => exact wchunk2_3
  | (k' + 4) => omega

theorem wcheck2_of_lt (j : Nat) (hj : j < 8192) : wCheck2 j = true := by
  have hk : j / 2048 < 4 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW2_cover 11 (2048 * (j / 2048)) (wchunk2_key (j / 2048) hk) j (by omega) (by omega)

/-- Every length-8 pattern is enumerated: patOf 8 hits j < 3^8. -/
theorem patOf_8_bounded (t : List Lit) (hlen : t.length = 8) :
    ∃ j, j < 3 ^ 8 ∧ patOf 8 j = t := by
  have gen : ∀ (w : Nat) (t : List Lit), t.length = w → ∃ m, m < 3 ^ w ∧ patOf w m = t := by
    intro w
    induction w with
    | zero =>
      intro t hlen
      cases t with
      | nil => exact ⟨0, by omega, rfl⟩
      | cons a as => simp only [List.length_cons] at hlen; omega
    | succ w ih =>
      intro t hlen
      cases t with
      | nil => rw [List.length_nil] at hlen; omega
      | cons lit rest =>
        have hlen2 : rest.length = w := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨m2, hm2b, hm2⟩ := ih rest hlen2
        have hp : 3 ^ (w + 1) = 3 ^ w * 3 := by rw [Nat.pow_succ]
        cases lit with
        | zero =>
          refine ⟨3 * m2, by omega, ?_⟩
          have hdm : (3 * m2) % 3 = 0 := digit_mod m2 0 (by omega)
          have hdv : (3 * m2) / 3 = m2 := digit_div m2 0 (by omega)
          rw [patOf, hdm, hdv, hm2]
          rfl
        | one =>
          refine ⟨3 * m2 + 1, by omega, ?_⟩
          simp only [patOf, hm2, digit_mod m2 1 (by omega), digit_div m2 1 (by omega), litOf]
        | any =>
          refine ⟨3 * m2 + 2, by omega, ?_⟩
          simp only [patOf, hm2, digit_mod m2 2 (by omega), digit_div m2 2 (by omega), litOf]
  obtain ⟨j, hjb, hj⟩ := gen 8 t hlen
  exact ⟨j, by omega, hj⟩

/-! ### THE LOAD-BOUND (the landed load12_le_2's s=2 mirror): a length-8 term that
errs on no OFF point carries load at most 1. -/

theorem load2_le_1 (t : List Lit) (hlen : t.length = 8)
    (hoff : ∀ o ∈ offPts2, termSat t o = false) : load2 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_8_bounded t hlen
  have hwt := wcheck2_of_lt j (by omega)
  simp only [wCheck2, hj] at hwt
  have hany : offPts2.any (fun o => termSat t o) = false := by
    cases h : offPts2.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=2 mass chain (the landed coveredW12 route, at total 3) -/

/-- The covered weight of a term-list over the weighted ON points (the landed
coveredW12 at s=2). -/
def covered2 (terms : List (List Lit)) : Nat :=
  (onPts2.zip onWts2).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered2_split (t : List Lit) (rest : List (List Lit)) :
    covered2 (t :: rest) ≤ load2 t + covered2 rest := by
  unfold covered2
  show (onPts2.zip onWts2).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts2.zip onWts2).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts2.zip onWts2).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
  have hpoint : ∀ pr : List Bool × Nat,
      (if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0)
        ≤ (if termSat t pr.1 then pr.2 else 0)
         + (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) := by
    intro pr
    by_cases h1 : termSat t pr.1 <;> by_cases h2 : rest.any (fun t' => termSat t' pr.1) <;> simp [h1, h2]
  have hfold := foldl_le_of_pointwise
    (fun pr => (if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0))
    (fun pr => ((if termSat t pr.1 then pr.2 else 0)
      + (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0)))
    hpoint (onPts2.zip onWts2) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts2.zip onWts2)
  omega

theorem covered2_nil : covered2 [] = 0 := by
  unfold covered2
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts2.zip onWts2)
  intro pr
  simp

/-- THE UNION-BOUND at s=2 (the landed covered_le_sum's mirror). -/
theorem covered2_le_sum (terms : List (List Lit)) :
    covered2 terms ≤ (terms.map load2).sum := by
  induction terms with
  | nil => rw [covered2_nil]; simp
  | cons t rest ih =>
    have hsplit := covered2_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered2_eq_3 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts2.zip onWts2, dnfVal terms pr.1 = true) :
    covered2 terms = 3 := by
  show (onPts2.zip onWts2).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 3
  have hfold := foldl_eq_map_sum (onPts2.zip onWts2)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts2.zip onWts2).map Prod.snd = onWts2 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load2_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load2 t ≤ 1) :
    (terms.map load2).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load2 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on2_sat : ∀ wp ∈ onPts2, satOfBits wp = true := by
  have hall : onPts2.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off2_unsat : ∀ o ∈ offPts2, satOfBits o = false := by
  have hall : offPts2.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=2 CONTRADICTION (the landed no_correct_12_dnf's s=2 mirror):
no 2-term DNF of length-8 terms is correct on A5w. -/

theorem no_correct_2_dnf (terms : List (List Lit))
    (hcount : terms.length = 2) (hlen : ∀ t ∈ terms, t.length = 8)
    (hcorr : ∀ a ∈ A5w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts2, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts2 ⊆ A5w := by decide
      have hmem : o ∈ A5w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off2_unsat o ho] at hbit
      simp at hbit
  have hsum := covered2_le_sum terms
  have hle1 : ∀ t ∈ terms, load2 t ≤ 1 := fun t ht =>
    load2_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load2_le terms hle1
  have h2 : (terms.map load2).sum ≤ 2 := by omega
  have hon : ∀ wp ∈ onPts2, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts2 ⊆ A5w := by decide
    have hmem : wp ∈ A5w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on2_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have h3 : covered2 terms = 3 := covered2_eq_3 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts2 onWts2 pr hpr))
  omega
'''

BIND = r'''import LeanReceipts.ApexInstances
import LeanReceipts.Rung2Assembly

/-!
# ApexInstances2 — the ledger binding: the first per-s scan receipt enters ApexRemaining

The s=2 stratum's scan receipt (Rung2Assembly.no_correct_2_dnf, the first of the
per-s family) bound into the apex reduction's ledger (ApexInstances.ApexRemaining):

- `wcert2`: the s=2 WCert (the mass-only member).
- `wcert_instance_s2`: the instance in wcert_instance_s12's exact shape.
- `packingcert_s2`: THE FIRST PACKINGCERT MEMBER — the 5-point certificate meets the
  2*(2+1) = 6 size bound, so the s=2 stratum closes on the PackingCert side
  (the Stratum-I-form side of the strata-union).
- `apex_family_s2`: TrackInvB 2 ∨ PackingCert 2 — ApexRemaining holds at s=2.

The remaining strata (the decide-cost map, gen_scan_s2_map.py): s=3, 4, 5 at n=8
(the same 4-chunk shape, leaf weight 0.10-0.16x the s=12 chunk); s=6..11 at n=10
(the 59,049-pattern scans, 29 chunks of 2048 each, ~8 files each); s=13+ is the
strata recursions' open content. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=2 WCERT (the mass-only member, the landed s=12 datum's s=2 mirror). -/
theorem wcert2 : WCert 2 := by
  refine ⟨8, onPts2, onWts2, offPts2, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on2_sat
  · exact off2_unsat
  · intro t htl hoff
    have hrfl : loadG onPts2 onWts2 t = load2 t := rfl
    rw [hrfl]
    exact load2_le_1 t htl hoff
  · have hsum : wtSumG onPts2 onWts2 = 3 := rfl
    rw [hsum]
    omega

/-- THE s=2 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s2 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 2 → (∀ t ∈ terms, t.length = 8) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨8, A5w, ?_, ?_⟩
  · intro a ha
    have hall : A5w.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_2_dnf terms hcount hlen hall

/-- THE FIRST PACKINGCERT MEMBER: the s=2 stratum closes on the PackingCert side —
the 5-point certificate is within the 2*(2+1) = 6 size bound, the per-term load
bound comes from the scan, and the strict mass bound 2 * 1 < 3 holds. -/
theorem packingcert_s2 : PackingCert 2 := by
  refine ⟨8, onPts2, onWts2, offPts2, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on2_sat
  · exact off2_unsat
  · have hl3 : onPts2.length = 3 := rfl
    have hl2 : offPts2.length = 2 := rfl
    omega
  · intro t htl hoff
    have hrfl : loadG onPts2 onWts2 t = load2 t := rfl
    rw [hrfl]
    exact load2_le_1 t htl hoff
  · have hsum : wtSumG onPts2 onWts2 = 3 := rfl
    rw [hsum]
    omega

/-- THE APEX FAMILY AT s=2: ApexRemaining's per-s disjunction holds at the first
stratum (the PackingCert side). -/
theorem apex_family_s2 : TrackInvB 2 ∨ PackingCert 2 := Or.inr packingcert_s2

/-- The s=2 UniformLadder instance (packing_instance 2, the landed kit): a NEW
stratum closure for the ledger — n = 8, 5 points <= 6, every 2-term DNF killed. -/
theorem uniformladder_instance_s2 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (2 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 2 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  packing_instance 2 packingcert_s2
'''

FILES = {
    'Rung2wDefs.lean': DEFS,
    'Rung2wChunks.lean': CHUNKS,
    'Rung2wScan.lean': SCAN,
    'Rung2Assembly.lean': ASM,
    'ApexInstances2.lean': BIND,
}

def main():
    for name, text in FILES.items():
        path = os.path.join(ROOT, name)
        data = text.replace('\r\n', '\n').encode('utf-8')  # LF, no BOM
        with open(path, 'wb') as f:
            f.write(data)
        print(f'wrote {path} ({len(data)} bytes)')

if __name__ == '__main__':
    main()
