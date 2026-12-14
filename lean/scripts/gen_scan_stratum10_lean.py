#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE n=10 STRATA LEAN EMITTER (TASK D step 2; the gen_scan_stratum_lean.py clone,
adapted: n=10, 29 chunks of 2048 leaves each of 3^10 = 59,049, the WCERT MASS-ONLY
binding — the s=12 shape, the landed gen_rung12w pattern).

Usage: python gen_scan_stratum10_lean.py   (emits all six strata s = 6..11)

Per stratum s (UTF-8, no BOM, LF; imports FIRST; the name-collision guard: Rung6.lean
is the LANDED run-6 receipt — the s=6..11 files use the Rung<s>w* prefixes):
  Rung<s>wDefs      - the data (the certificate split sep++off, load/wCheck/allW)
  Rung<s>wChunksK   - the chunk kernel-decides (allW<s> 11 (2048*k), k<29; 8 files)
  Rung<s>wScan      - the 29-chunk conjunction receipt + the And-intro chain
  Rung<s>wAsm       - allW<s>_cover + wcheck<s>_of_lt + load<s>_le_1 (via the LANDED
                      Rung12Assembly's patOf_10_bounded + the foldl kit) + the covered
                      kit + the mass contradiction no_correct_<s>_dnf (the s=12 shape)
  Rung<s>wBind      - the MASS-ONLY bindings: wcert<s> : WCert s + wcert_instance_s<s>
                      (wcert_instance_s12's exact shape) — NO packingcert/apex_family
                      bindings: the size bound FAILS (the record's residual (i), run
                      194: the receipt certificates 20/23/30/34/38/43 points vs the
                      2(s+1) = 14/16/18/20/22/24 bounds — the strata are WCert
                      MASS-ONLY members, NOT PackingCert members)

Ground truth: n10_strata10_maps.json (the BOOL-semantics re-verification — the Run
804b caveat: the string-literal maps are VOID; this emitter asserts every stratum's
wcert_status = True before emitting).

DECIDE-COST MAP (per chunk): 2048 leaves x (|off|+|sep|) termSat evals x 10 lit-evals
(the per-stratum leaf_evals field). NO OTHER DECIDES. The mass argument is the union
bound (the foldl kit), not an enumeration. NO P=NP CLAIM: toy stratum content, the
filters are never verdicts.
"""
import json, os, sys

ROOT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'
MAPS = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata10_maps.json'
STRATA = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata.json'
N = 10
CHUNKS = 29
CHUNK_PER_FILE = 4

def emit_bits(s):
    """'0100100000' -> the landed visual form (the trailing zeros as the replicate)."""
    toks = ['false' if c == '0' else 'true' for c in s]
    k = len(s) - len(s.rstrip('0'))
    if k == len(s):
        return f'List.replicate {k} false'
    head = ' :: '.join(toks[:len(s) - k])
    if k > 0:
        return f'{head} :: List.replicate {k} false'
    return head + ' :: []'

def gen(s, rep, d):
    sep, off = d['sep'], d['off']
    non, noff = len(sep), len(off)
    total = non          # uniform weight 1 -> total = s + 1
    R = str(s)
    TOT = str(total)
    leaf = rep['leaf_evals']
    assert rep['wcert_status'], (s, 'the bool-semantics ground truth must pass first')
    assert not rep['size_ok'], (s, 'the stratum unexpectedly meets the size bound — '
                                  're-examine the WCert-vs-PackingCert classification')

    defs_points = ',\n'.join('   ' + emit_bits(p) for p in sep)
    off_points = ',\n'.join('   ' + emit_bits(p) for p in off)

    DEFS = f'''import LeanReceipts.Statement

/-!
# Rung{R}wDefs — the s={R} stratum's scan data (n=10, the run-194 pipeline's certificate)

The s={R} stratum's per-s scan receipt's data layer (the landed s=12 receipt's
mechanical shape): the certificate is the run-194 greedy's separated set (the LP's
weight-1 support, {non} points, uniform weight 1) plus its {noff} OFF points — the
{non + noff}-point receipt certificate in ON-then-OFF order.

GROUND TRUTH (n10_strata10_maps.json, the BOOL-semantics re-verification — the Run
804b caveat: the string-literal maps are VOID): the complete 3^{N} = 59,049-pattern
scan has scan_fails = 0, max admissible load {rep['max_admissible_load']}, total
{total} > {R} * 1 (the mass-only WCert route). THE SIZE BOUND FAILS: the
{non + noff}-point certificate exceeds 2*({R}+1) = {2 * (s + 1)} — the record's own
residual (i), run 194: this stratum is a WCert MASS-ONLY member (the s=12 shape), NOT
a PackingCert member.

DECIDE-COST MAP: the only kernel decides live in the chunk files (Rung{R}wChunks*) —
each chunk-rfl expands 2^11 = 2048 leaf checks, each leaf ~{leaf} litSat evals. No
other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The data (the certificate split: ON-then-OFF) -/

/-- The {non} weighted ON points (the separated set, uniform weight 1). -/
def onPts{R} : List (List Bool) :=
  [{defs_points}]

/-- The uniform weights (the Stratum-I regime: the dual weights are integral, all 1). -/
def onWts{R} : List Nat := {repr([1] * non).replace("'", '')}

/-- The {noff} OFF points. -/
def offPts{R} : List (List Bool) :=
  [{off_points}]

/-- The {non + noff}-point s={R} receipt certificate (ON-then-OFF). -/
def Cert{R}w : List (List Bool) := onPts{R} ++ offPts{R}

/-- The load of a pattern over the weighted ON points (the landed load12's shape). -/
def load{R} (p : List Lit) : Nat :=
  (onPts{R}.zip onWts{R}).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such a
term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck{R} (j : Nat) : Bool :=
  let p := patOf 10 j
  (offPts{R}.any (fun o => termSat p o)) || decide (load{R} p ≤ 1)

/-- The chunked 3-ary scan over all 3^10 patterns (the landed allW12's shape). -/
def allW{R} : Nat → Nat → Bool
  | 0, lo => wCheck{R} lo
  | fuel + 1, lo => allW{R} fuel lo && allW{R} fuel (lo + 2 ^ fuel)
'''

    chunk_files = {}
    for fi in range(8):
        ks = list(range(fi * CHUNK_PER_FILE, min((fi + 1) * CHUNK_PER_FILE, CHUNKS)))
        if not ks:
            continue
        thms = '\n'.join(f'theorem wchunk{R}_{k} : allW{R} 11 {2048 * k} = true := rfl'
                         for k in ks)
        CHUNKS_TXT = f'''import LeanReceipts.Rung{R}wDefs

-- THE CHUNK FILE {fi} ({len(ks)} heavy kernel-decides, the landed Rung12wC* pattern):
-- each theorem is one rfl that expands 2^11 = 2048 leaf checks, each leaf ~{leaf}
-- litSat evals; {CHUNKS} chunks cover [0, {CHUNKS * 2048}) >= 3^{N} = {3 ** N}.

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

{thms}
'''
        chunk_files[f'Rung{R}wChunks{fi}.lean'] = CHUNKS_TXT

    imports = '\n'.join(f'import LeanReceipts.Rung{R}wChunks{fi}' for fi in range(8))
    conj = []
    close = ''
    for k in range(CHUNKS):
        conj.append(f'(allW{R} 11 {2048 * k} = true)')
        close += '\u27e9'
    # right-nested And-intro: the Prop is right-associative, so the proof term
    # must be too: <w0, <w1, <w2, ... <w27, w28>...>>>
    andchain = 'wchunk{R}_{k}'.format(R=R, k=CHUNKS - 1)
    for k in range(CHUNKS - 2, -1, -1):
        andchain = '\u27e8wchunk{R}_{k}, '.format(R=R, k=k) + andchain + '\u27e9'
    SCAN = f'''{imports}

/-!
# Rung{R}wScan — the s={R} scan receipt's conjunction form (zero kernel-evals)

The {CHUNKS} chunk-theorems AND-composed (the landed receipt_scan_rung12w_full's
shape): the proof is the right-nested And-intro chain — a tiny proof term, no
evaluation, no simp.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s={R} SCAN RECEIPT (the conjunction form): the full scan over all 3^{N}
patterns stated as the {CHUNKS} chunk-theorems AND-composed. -/
def ReceiptRung{R}wFull : Prop :=
  {'\n    ∧ '.join(conj)}

theorem receipt_scan_rung{R}w_full : ReceiptRung{R}wFull :=
  {andchain}

/-- THE s={R} SCAN RECEIPT (the def-upgrade alias, the landed
receipt_scan_rung12w's shape). -/
def ReceiptRung{R}w : Prop := ReceiptRung{R}wFull

theorem receipt_scan_rung{R}w : ReceiptRung{R}w := receipt_scan_rung{R}w_full
'''

    keyarms = '\n'.join(f'  | {k} => exact wchunk{R}_{k}' for k in range(CHUNKS))
    ASM = f'''import LeanReceipts.Rung{R}wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung{R}wAsm — the s={R} receipt: no {R}-term DNF is correct on Cert{R}w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_{R}_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung{R}wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction {total} > {R} * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s={R}) -/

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

theorem wchunk{R}_key (k : Nat) (hk : k < {CHUNKS}) : allW{R} 11 (2048 * k) = true := by
  match k with
{keyarms}
  | (k' + {CHUNKS}) => omega

theorem wcheck{R}_of_lt (j : Nat) (hj : j < {CHUNKS * 2048}) : wCheck{R} j = true := by
  have hk : j / 2048 < {CHUNKS} := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW{R}_cover 11 (2048 * (j / 2048)) (wchunk{R}_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load{R}_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts{R}, termSat t o = false) : load{R} t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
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

/-! ### The s={R} mass chain (the landed coveredW12 route, at total {total}) -/

/-- The covered weight of a term-list over the weighted ON points. -/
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

/-- THE UNION-BOUND at s={R} (the landed covered_le_sum's mirror). -/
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

/-! ### THE S={R} CONTRADICTION (the landed no_correct_12_dnf's mirror):
no {R}-term DNF of length-10 terms is correct on Cert{R}w. -/

theorem no_correct_{R}_dnf (terms : List (List Lit))
    (hcount : terms.length = {R}) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert{R}w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts{R}, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts{R} ⊆ Cert{R}w := by decide
      have hmem : o ∈ Cert{R}w := hsub ho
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
    have hsubw : onPts{R} ⊆ Cert{R}w := by decide
    have hmem : wp ∈ Cert{R}w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on{R}_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq{TOT} : covered{R} terms = {TOT} := covered{R}_eq_{TOT} terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts{R} onWts{R} pr hpr))
  omega
'''

    BIND = f'''import LeanReceipts.ApexPacking
import LeanReceipts.Rung{R}wAsm

/-!
# Rung{R}wBind — the s={R} stratum's MASS-ONLY bindings (the s=12 shape)

The s={R} stratum's scan receipt bound into the WCert layer (ApexPacking's mass-only
members — the landed wcert_instance_s12's exact shape):

- `wcert{R}`: the s={R} WCert (the mass-only member: the {non}-point separated set,
  uniform weight 1, total {total} > {R} * 1).
- `wcert_instance_s{R}`: the instance in wcert_instance_s12's exact shape.

THE HONEST STATUS (the record's residual (i), run 194): the {non + noff}-point
receipt certificate EXCEEDS the 2*({R}+1) = {2 * (s + 1)} size bound — the stratum is
a WCert MASS-ONLY member, NOT a PackingCert member — so NO packingcert_s{R} /
apex_family_s{R} bindings are emitted (the s=12 shape; the size residual is the
apex's own named gap, not this receipt's).

Ground truth (n10_strata10_maps.json, the BOOL-semantics re-verification):
scan_fails = 0 over all 3^{N} = 59,049 patterns, max admissible load
{rep['max_admissible_load']}, total {total} > {R} * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s={R} WCERT (the mass-only member, the landed wcert_instance_s12's layer). -/
theorem wcert{R} : WCert {R} := by
  refine ⟨10, onPts{R}, onWts{R}, offPts{R}, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts{R}.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts{R}.all (fun a => a.length == 10) = true := rfl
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
      (∀ terms : List (List Lit), terms.length = {R} → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, Cert{R}w, ?_, ?_⟩
  · intro a ha
    have hall : Cert{R}w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_{R}_dnf terms hcount hlen hall
'''

    out = {f'Rung{R}wDefs.lean': DEFS}
    out.update(chunk_files)
    out[f'Rung{R}wScan.lean'] = SCAN
    out[f'Rung{R}wAsm.lean'] = ASM
    out[f'Rung{R}wBind.lean'] = BIND
    return out

def main():
    maps = json.load(open(MAPS))
    strata = json.load(open(STRATA))
    for s in range(6, 12):
        rep = maps[str(s)]
        d = strata[str(s)]
        for name, text in gen(s, rep, d).items():
            path = os.path.join(ROOT, name)
            data = text.replace('\r\n', '\n').encode('utf-8')  # LF, no BOM
            with open(path, 'wb') as f:
                f.write(data)
            print(f'wrote {name} ({len(data)} bytes)', flush=True)

if __name__ == '__main__':
    main()
