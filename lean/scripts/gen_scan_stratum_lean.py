#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE PER-S SCAN RECEIPT GENERATOR (the gen_scan_s2_lean.py clone, parameterized).
Usage: python gen_scan_stratum_lean.py <s>   (s in {3,4,5})

Emits the five Lean modules for stratum s (UTF-8, no BOM, LF), cloning the LANDED
s=2 shapes verbatim (Rung2w* -> Rung<S>w*, ApexInstances2 -> ApexInstances<S>):
  Rung<S>wDefs      - the data (the certificate split, load/wCheck/allW)
  Rung<S>wChunks    - the 4 heavy kernel-decides (allW<S> 11 (2048*k), k<4)
  Rung<S>wScan      - the conjunction receipt + the And-intro chain
  Rung<S>Assembly   - allW<S>_cover + load<S>_le_1 + the mass argument
                      (imports the LANDED Rung2Assembly for the shared kit:
                      patOf_8_bounded, digit_mod/div, the foldl lemmas)
  ApexInstances<S>  - the bindings: wcert<S>, wcert_instance_s<S>, packingcert_s<S>,
                      apex_family_s<S>, uniformladder_instance_s<S>

Ground truth per stratum (gen_scan_stratum_map.py): scan_fails = 0 over all 6561
patterns, max admissible load 1, total S+1 > S, size within 2(S+1).
NO P=NP CLAIM.
"""
import os, sys

ROOT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'

# per-stratum data (the landed Statement.lean DEFINITIONS at n=8) + naming
CERTW = {3: 'A6w', 4: 'A7w', 5: 'Cert5w'}
CERTBASE = {3: 'A6', 4: 'A7', 5: 'Cert5'}
RUN = {3: '189', 4: '190', 5: '191'}
ON = {
    3: ['01000000', '10000000', '10100100', '10101000'],
    4: ['01000000', '10000001', '10100100', '10101000', '11100010'],
    5: ['01100000', '10000001', '10100100', '10101000', '11100010', '11101100'],
}
OFF = {
    3: ['00000000', '10100000'],
    4: ['00000000', '10100000', '00010000', '00001000', '11000000'],
    5: ['00000000', '10100000', '11100000', '10101100'],
}

def emit_bits(s):
    """'01000000' -> 'false :: true :: List.replicate 6 false' (the landed visual form).
    All-zero -> 'List.replicate 8 false' (the landed FALSE form)."""
    toks = ['false' if c == '0' else 'true' for c in s]
    k = len(s) - len(s.rstrip('0'))
    if k == len(s):
        return f'List.replicate {k} false'
    head = ' :: '.join(toks[:len(s) - k])
    if k > 0:
        return f'{head} :: List.replicate {k} false'
    return head + ' :: []'

def gen(s):
    on, off = ON[s], OFF[s]
    non, noff = len(on), len(off)
    total = non          # uniform weight 1 -> total = s + 1
    certw = CERTW[s]
    R = str(s)
    TOT = str(total)
    leaf_cost = len(off) * 8 + len(on) * 8 + 2

    defs_points = ',\n'.join('   ' + emit_bits(p) for p in on)
    off_points = ',\n'.join('   ' + emit_bits(p) for p in off)

    DEFS = f'''import LeanReceipts.Statement

/-!
# Rung{R}wDefs — the s={R} stratum's scan data (n=8, the landed {CERTBASE[s]} certificate)

The APEX LEDGER's per-s scan receipt #{R} (the landed s=2 receipt's mechanical
clone, Run 798's pattern): the s={R} stratum's cert-correct emptiness over its DNF
enumeration. The certificate is the landed {CERTBASE[s]} (Statement.lean, run {RUN}'s
extraction) split into its {non} weighted ON points (uniform weight 1) and its
{noff} OFF points — the same {non + noff} points, in ON-then-OFF order.

GROUND TRUTH (gen_scan_stratum_map.py {R}, the complete 6,561-pattern scan): every
pattern either errs on an OFF point or carries load at most 1; total {total} > {R} * 1;
the {non + noff}-point certificate is within the 2*({R}+1) = {2 * (s + 1)} size bound.

DECIDE-COST MAP: the only kernel decides are the 4 chunk-rfl's (Rung{R}wChunks) —
each expands 2^11 = 2048 leaf checks, each leaf ~{leaf_cost} litSat evals
({leaf_cost / 510.0:.2f}x the landed s=12 chunk leaf). No other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The data (the {CERTBASE[s]} split: ON-then-OFF) -/

/-- The {non} weighted ON points of {CERTBASE[s]} (the landed {CERTBASE[s]}'s ON members,
in {CERTBASE[s]} order). -/
def onPts{R} : List (List Bool) :=
  [{defs_points}]

/-- The uniform weights (the Stratum-I regime: every admissible subcube covers at
most one ON point, so M = 1 — the dual certificate's measure, scaled to integers
by 1). -/
def onWts{R} : List Nat := {repr([1] * non).replace("'", '')}

/-- The {noff} OFF points of {CERTBASE[s]}. -/
def offPts{R} : List (List Bool) :=
  [{off_points}]

/-- The {non + noff}-point s={R} certificate: the {CERTBASE[s]} points in ON-then-OFF
order. -/
def {certw} : List (List Bool) := onPts{R} ++ offPts{R}

/-- The load of a pattern over the weighted ON points (the landed load12 at
s={R}). -/
def load{R} (p : List Lit) : Nat :=
  (onPts{R}.zip onWts{R}).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such
a term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck{R} (j : Nat) : Bool :=
  let p := patOf 8 j
  (offPts{R}.any (fun o => termSat p o)) || decide (load{R} p ≤ 1)

/-- The chunked 3-ary scan over all 3^8 patterns (the landed allW12's shape). -/
def allW{R} : Nat → Nat → Bool
  | 0, lo => wCheck{R} lo
  | fuel + 1, lo => allW{R} fuel lo && allW{R} fuel (lo + 2 ^ fuel)
'''

    CHUNKS = f'''import LeanReceipts.Rung{R}wDefs

-- THE CHUNK FILE (the landed Rung2wChunks pattern, 4 heavy kernel-decides): each
-- theorem is one rfl that expands 2^11 = 2048 leaf checks; 4 chunks cover
-- [0, 8192) >= 3^8 = 6561.

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem wchunk{R}_0 : allW{R} 11 0 = true := rfl
theorem wchunk{R}_1 : allW{R} 11 2048 = true := rfl
theorem wchunk{R}_2 : allW{R} 11 4096 = true := rfl
theorem wchunk{R}_3 : allW{R} 11 6144 = true := rfl
'''

    SCAN = f'''import LeanReceipts.Rung{R}wChunks

/-!
# Rung{R}wScan — the s={R} scan receipt's conjunction form (zero kernel-evals)

The 4 chunk-theorems AND-composed (the landed ReceiptRung2wFull's shape): the
proof is the right-nested And-intro chain — a tiny proof term, no evaluation, no
simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s={R} SCAN RECEIPT (the conjunction form): the full scan over all 3^8
patterns stated as the 4 chunk-theorems AND-composed. -/
def ReceiptRung{R}wFull : Prop :=
  (allW{R} 11 0 = true)
    ∧ (allW{R} 11 2048 = true)
    ∧ (allW{R} 11 4096 = true)
    ∧ (allW{R} 11 6144 = true)

theorem receipt_scan_rung{R}w_full : ReceiptRung{R}wFull :=
  ⟨wchunk{R}_0, ⟨wchunk{R}_1, ⟨wchunk{R}_2, wchunk{R}_3⟩⟩⟩

/-- THE s={R} SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung2w's shape). -/
def ReceiptRung{R}w : Prop := ReceiptRung{R}wFull

theorem receipt_scan_rung{R}w : ReceiptRung{R}w := receipt_scan_rung{R}w_full
'''

    ASM = f'''import LeanReceipts.Rung{R}wScan
import LeanReceipts.Rung2Assembly

/-!
# Rung{R}Assembly — the s={R} receipt: no {R}-term DNF is correct on {certw}

THE PER-S SCAN RECEIPT #{R} (`no_correct_{R}_dnf`, the landed `no_correct_2_dnf`'s
mechanical clone): the scan (Rung{R}wScan) supplies the load bound; the shared kit
(Rung2Assembly — patOf_8_bounded, digit_mod/div, the foldl lemmas — landed)
supplies the union-bound and the pattern enumeration; the mass contradiction
{total} > {R} * 1 closes. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The scan-bridging (the landed allW2_cover route, at s={R}) -/

theorem allW{R}_cover (fuel lo : Nat) (h : allW{R} fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck{R} j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW{R}] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk{R}_key (k : Nat) (hk : k < 4) : allW{R} 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk{R}_0
  | 1 => exact wchunk{R}_1
  | 2 => exact wchunk{R}_2
  | 3 => exact wchunk{R}_3
  | (k' + 4) => omega

theorem wcheck{R}_of_lt (j : Nat) (hj : j < 8192) : wCheck{R} j = true := by
  have hk : j / 2048 < 4 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW{R}_cover 11 (2048 * (j / 2048)) (wchunk{R}_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND (the landed load2_le_1's s={R} mirror): a length-8 term that
errs on no OFF point carries load at most 1. -/

theorem load{R}_le_1 (t : List Lit) (hlen : t.length = 8)
    (hoff : ∀ o ∈ offPts{R}, termSat t o = false) : load{R} t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_8_bounded t hlen
  have hwt := wcheck{R}_of_lt j (by omega)
  simp only [wCheck{R}, hj] at hwt
  have hany : offPts{R}.any (fun o => termSat t o) = false := by
    cases h : offPts{R}.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s={R} mass chain (the landed covered2 route, at total {total}) -/

/-- The covered weight of a term-list over the weighted ON points (the landed
covered2 at s={R}). -/
def covered{R} (terms : List (List Lit)) : Nat :=
  (onPts{R}.zip onWts{R}).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered{R}_split (t : List Lit) (rest : List (List Lit)) :
    covered{R} (t :: rest) ≤ load{R} t + covered{R} rest := by
  unfold covered{R}
  show (onPts{R}.zip onWts{R}).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts{R}.zip onWts{R}).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts{R}.zip onWts{R}).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts{R}.zip onWts{R}) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts{R}.zip onWts{R})
  omega

theorem covered{R}_nil : covered{R} [] = 0 := by
  unfold covered{R}
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts{R}.zip onWts{R})
  intro pr
  simp

/-- THE UNION-BOUND at s={R} (the landed covered2_le_sum's mirror). -/
theorem covered{R}_le_sum (terms : List (List Lit)) :
    covered{R} terms ≤ (terms.map load{R}).sum := by
  induction terms with
  | nil => rw [covered{R}_nil]; simp
  | cons t rest ih =>
    have hsplit := covered{R}_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered{R}_eq_{TOT} (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts{R}.zip onWts{R}, dnfVal terms pr.1 = true) :
    covered{R} terms = {TOT} := by
  show (onPts{R}.zip onWts{R}).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = {TOT}
  have hfold := foldl_eq_map_sum (onPts{R}.zip onWts{R})
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts{R}.zip onWts{R}).map Prod.snd = onWts{R} := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load{R}_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load{R} t ≤ 1) :
    (terms.map load{R}).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load{R} x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on{R}_sat : ∀ wp ∈ onPts{R}, satOfBits wp = true := by
  have hall : onPts{R}.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off{R}_unsat : ∀ o ∈ offPts{R}, satOfBits o = false := by
  have hall : offPts{R}.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S={R} CONTRADICTION (the landed no_correct_2_dnf's s={R} mirror):
no {R}-term DNF of length-8 terms is correct on {certw}. -/

theorem no_correct_{R}_dnf (terms : List (List Lit))
    (hcount : terms.length = {R}) (hlen : ∀ t ∈ terms, t.length = 8)
    (hcorr : ∀ a ∈ {certw}, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts{R}, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts{R} ⊆ {certw} := by decide
      have hmem : o ∈ {certw} := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off{R}_unsat o ho] at hbit
      simp at hbit
  have hsum := covered{R}_le_sum terms
  have hle1 : ∀ t ∈ terms, load{R} t ≤ 1 := fun t ht =>
    load{R}_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load{R}_le terms hle1
  have hle{R} : (terms.map load{R}).sum ≤ {R} := by omega
  have hon : ∀ wp ∈ onPts{R}, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts{R} ⊆ {certw} := by decide
    have hmem : wp ∈ {certw} := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on{R}_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq{TOT} : covered{R} terms = {TOT} := covered{R}_eq_{TOT} terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts{R} onWts{R} pr hpr))
  omega
'''

    BIND = f'''import LeanReceipts.ApexInstances2
import LeanReceipts.Rung{R}Assembly

/-!
# ApexInstances{R} — the ledger binding: the s={R} scan receipt enters ApexRemaining

The s={R} stratum's scan receipt (Rung{R}Assembly.no_correct_{R}_dnf — the family's
second per-s member) bound into the apex reduction's ledger:

- `wcert{R}`: the s={R} WCert (the mass-only member).
- `wcert_instance_s{R}`: the instance in wcert_instance_s12's exact shape.
- `packingcert_s{R}`: the {non + noff}-point certificate meets the 2*({R}+1) = {2 * (s + 1)}
  size bound, so the s={R} stratum closes on the PackingCert side.
- `apex_family_s{R}`: TrackInvB {R} ∨ PackingCert {R} — ApexRemaining holds at s={R}.

Ground truth (gen_scan_stratum_map.py {R}): scan_fails = 0 over all 6,561 patterns,
max admissible load 1, total {total} > {R} * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s={R} WCERT (the mass-only member, the landed s=2 receipt's mirror). -/
theorem wcert{R} : WCert {R} := by
  refine ⟨8, onPts{R}, onWts{R}, offPts{R}, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts{R}.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts{R}.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on{R}_sat
  · exact off{R}_unsat
  · intro t htl hoff
    have hrfl : loadG onPts{R} onWts{R} t = load{R} t := rfl
    rw [hrfl]
    exact load{R}_le_1 t htl hoff
  · have hsum : wtSumG onPts{R} onWts{R} = {TOT} := rfl
    rw [hsum]
    omega

/-- THE s={R} INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s{R} :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = {R} → (∀ t ∈ terms, t.length = 8) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨8, {certw}, ?_, ?_⟩
  · intro a ha
    have hall : {certw}.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_{R}_dnf terms hcount hlen hall

/-- THE PACKINGCERT MEMBER AT s={R}: the {non + noff}-point certificate is within the
2*({R}+1) = {2 * (s + 1)} size bound, the per-term load bound comes from the scan, and
the strict mass bound {R} * 1 < {total} holds. -/
theorem packingcert_s{R} : PackingCert {R} := by
  refine ⟨8, onPts{R}, onWts{R}, offPts{R}, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts{R}.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts{R}.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on{R}_sat
  · exact off{R}_unsat
  · have hlon : onPts{R}.length = {non} := rfl
    have hloff : offPts{R}.length = {noff} := rfl
    omega
  · intro t htl hoff
    have hrfl : loadG onPts{R} onWts{R} t = load{R} t := rfl
    rw [hrfl]
    exact load{R}_le_1 t htl hoff
  · have hsum : wtSumG onPts{R} onWts{R} = {TOT} := rfl
    rw [hsum]
    omega

/-- THE APEX FAMILY AT s={R}: ApexRemaining's per-s disjunction holds at the s={R}
stratum (the PackingCert side). -/
theorem apex_family_s{R} : TrackInvB {R} ∨ PackingCert {R} := Or.inr packingcert_s{R}

/-- The s={R} UniformLadder instance (packing_instance {R}, the landed kit): the
family's second full stratum closure — n = 8, {non + noff} points ≤ {2 * (s + 1)}, every
{R}-term DNF killed. -/
theorem uniformladder_instance_s{R} :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * ({R} + 1) ∧
      (∀ terms : List (List Lit), terms.length = {R} →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  packing_instance {R} packingcert_s{R}
'''

    return {
        f'Rung{R}wDefs.lean': DEFS,
        f'Rung{R}wChunks.lean': CHUNKS,
        f'Rung{R}wScan.lean': SCAN,
        f'Rung{R}Assembly.lean': ASM,
        f'ApexInstances{R}.lean': BIND,
    }

def main():
    s = int(sys.argv[1])
    for name, text in gen(s).items():
        path = os.path.join(ROOT, name)
        data = text.replace('\r\n', '\n').encode('utf-8')  # LF, no BOM
        with open(path, 'wb') as f:
            f.write(data)
        print(f'wrote {path} ({len(data)} bytes)')

if __name__ == '__main__':
    main()
