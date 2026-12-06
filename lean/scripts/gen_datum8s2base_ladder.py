import re, sys, os
sys.stdout.reconfigure(encoding='utf-8')

DUMP = r'C:\Users\Admin\Desktop\decode\LeanReceipts\orPairs8s2Full.txt'
OUTDIR = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'

rows = []
with open(DUMP, encoding='utf-8') as f:
    for line in f:
        line = line.strip()
        if line:
            rows.append(tuple(x == 'true' for x in line.split()))
N = len(rows)
assert N == 88804

# the rung boundaries: a_n = min(2000n, 88804), n = 0..45
ABOUNDS = [min(2000 * n, N) for n in range(46)]
assert ABOUNDS[45] == 88804 and ABOUNDS[44] == 88000

# j_n = the count of global first-occurrences among rows[0:a_n)
seen = set()
firsts = []
for idx, r in enumerate(rows):
    if r not in seen:
        seen.add(r)
        firsts.append(idx)
J = [sum(1 for fidx in firsts if fidx < a) for a in ABOUNDS]
assert J[0] == 0 and J[45] == 1720 and all(J[i] <= J[i + 1] for i in range(45))
print('a bounds:', ABOUNDS[:5], '...', ABOUNDS[-3:])
print('j bounds:', J[:5], '...', J[-3:])

HDR = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseCR1: the LADDER's rung decides 1-40 (the chunked
recovery's dedup layer, wave R). Each rung decides ONE 2000-row slice of
the OR-closure (the definition, direct - no whole-list decide): the
slice with the globally-duplicate rows removed
(the removal list is the DEDUPED bank prefix - bounded, unlike the
killed whole-dedup decide) deduplicates to the corresponding slice of
the banked 1720-row bank (the first-occurrence arithmetic's
python-computed indices). NO decide touches the whole 88804-row dedup.
NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

'''

def rung_theorem(n):
    A = ABOUNDS[n - 1]
    B = ABOUNDS[n] - ABOUNDS[n - 1]
    C = J[n - 1]
    D = J[n]
    return ('theorem baseRung_%d : (((orPairs8s2.drop %d).take %d).removeAll '
            '(restRows8s2D.take %d)).eraseDups = (restRows8s2D.drop %d).take %d := by decide\n'
            % (n, A, B, C, C, D - C))

# BaseCR1 split into four bounded-churn files (12 rungs each; the 40-decide
# single file was floor-killed at 24 GB after 97 min - the decide churn
# accumulates per process, so the per-file rung count is now churn-bounded)
SPLITS = [('1', range(1, 13)), ('1b', range(13, 25)), ('1c', range(25, 37)), ('1d', range(37, 41))]
for tag, rng in SPLITS:
    with open(os.path.join(OUTDIR, 'B5QS2Datum8s2BaseCR%s.lean' % tag), 'w', encoding='utf-8', newline='\n') as f:
        f.write(HDR.replace('rung decides 1-40', 'rung decides %s (the churn-bounded split)' % tag)
                + '\n'.join(rung_theorem(n) for n in rng) + '\n\nend B5Q\n')

# ---------------- BaseCC: the hand lemmas + the takeEq chain ----------------
chain = []
chain.append('''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QS2Datum8s2BaseC0
import LeanReceipts.B5QS2Datum8s2BaseCR1
import LeanReceipts.B5QS2Datum8s2BaseCR1b
import LeanReceipts.B5QS2Datum8s2BaseCR1c
import LeanReceipts.B5QS2Datum8s2BaseCR1d
import LeanReceipts.B5QS2Datum8s2BaseCR2

/- B5QS2Datum8s2BaseCC: the LADDER's chain (the chunked recovery's
dedup layer, the structural glue). The two hand lemmas (the bounded
take-decomposition and the removal-list congruence), then the takeEq
chain: (orPairs8s2.take a_n).eraseDups = the banked bank's first j_n
rows, each step composed STRUCTURALLY from the previous chain theorem
and the rung decide (NO decide in the chain itself), landing the bank's
kernel check restRows8s2D_eq with the killed statement's exact form.
NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The element shift under drop: (l.drop m)[n] = l[m + n]. -/
theorem b5q_getElem_drop {alpha : Type} {l : List alpha} {m n : Nat}
    (h : n < (l.drop m).length) : (l.drop m)[n] = l[m + n] := by
  induction m generalizing l n with
  | zero => simp
  | succ m ih =>
    match l with
    | [] => simp at h
    | a :: t =>
      rw [List.drop_cons, List.getElem_cons_succ]
      exact ih (by simpa using h)

/-- The bounded take-decomposition: l.take (m + n) = l.take m ++ (l.drop m).take n. -/
theorem b5q_take_add {alpha : Type} {l : List alpha} {m n : Nat}
    (h : m + n <= l.length) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : m + n <= l.length := by omega
    rw [show m + (n + 1) = (m + n) + 1 from by omega,
        List.take_succ_eq_append_getElem (by omega : m + n < l.length), ih h']
    rw [List.take_succ_eq_append_getElem (a := (l.drop m)) (by
      rw [List.length_drop]
      omega)]
    rw [List.append_assoc]
    congr 1
    exact b5q_getElem_drop (by
      rw [List.length_drop]
      omega)

/-- The removal-list congruence: removeAll only sees the removal list's
membership, so same-membership removal lists act identically. -/
theorem b5q_removeAll_congr {alpha : Type} [BEq alpha] [LawfulBEq alpha]
    (l l1 l2 : List alpha) (h : forall x, x ∈ l1 ↔ x ∈ l2) :
    l.removeAll l1 = l.removeAll l2 := by
  simp only [removeAll]
  refine List.filter_congr (fun x _ => ?_)
  have hq : l1.elem x = l2.elem x := by
    cases hb : l1.elem x with
    | true =>
      rw [hb, show l2.elem x = true from (List.elem_iff).mpr (h x ((List.elem_iff).mp hb))]
    | false =>
      have hnl : ¬ (x ∈ l1) := by
        intro hm
        rw [(List.elem_iff).mpr hm] at hb
        exact Bool.noConfusion hb
      cases hb2 : l2.elem x with
      | true => exact absurd ((h x).mpr ((List.elem_iff).mp hb2)) hnl
      | false => rw [hb2]
  rw [hq]
''')

chain.append('''
/-- The chain's base: the empty prefix. -/
theorem baseTakeEq_0 : (orPairs8s2.take 0).eraseDups = restRows8s2D.take 0 := by simp
''')

for n in range(1, 46):
    A_N = ABOUNDS[n]
    C_N = J[n]
    A_P = ABOUNDS[n - 1]
    B_N = ABOUNDS[n] - ABOUNDS[n - 1]
    C_P = J[n - 1]
    chain.append('''
/-- The chain's step %d: the first %d literal rows dedup to the bank's first %d rows. -/
theorem baseTakeEq_%d : (orPairs8s2.take %d).eraseDups = restRows8s2D.take %d := by
  have hdec : orPairs8s2.take %d = orPairs8s2.take %d ++ (orPairs8s2.drop %d).take %d :=
    b5q_take_add (l := orPairs8s2) (m := %d) (n := %d) (by rw [orPairs8s2_length]; omega)
  rw [hdec, List.eraseDups_append, baseTakeEq_%d]
  have hmem : forall x, x ∈ orPairs8s2.take %d ↔ x ∈ restRows8s2D.take %d := by
    intro x
    constructor
    · intro hx
      rw [← baseTakeEq_%d]
      exact List.mem_eraseDups.mpr hx
    · intro hx
      rw [baseTakeEq_%d]
      exact List.mem_eraseDups.mp hx
  rw [b5q_removeAll_congr _ _ _ hmem]
  rw [baseRung_%d]
  exact (b5q_take_add (l := restRows8s2D) (m := %d) (n := %d - %d)
    (by rw [restRows8s2D_len]; omega)).symm
''' % (n, A_N, C_N, n, A_N, C_N, A_N, A_P, A_P, B_N, A_P, B_N, n - 1, A_P, C_P, n - 1, n - 1, n, C_P, C_N, C_P))

chain.append('''
/-- THE BANK'S KERNEL CHECK (the LADDER's landing - no whole-dedup
decide anywhere: 45 bounded rung decides + this structural chain). -/
theorem restRows8s2D_eq : orPairs8s2.eraseDups = restRows8s2D := by
  have htake : orPairs8s2.take 88804 = orPairs8s2 := by
    rw [show 88804 = orPairs8s2.length from orPairs8s2_length.symm]
    exact List.take_length
  have htake2 : restRows8s2D.take 1720 = restRows8s2D := by
    rw [show 1720 = restRows8s2D.length from restRows8s2D_len.symm]
    exact List.take_length
  rw [← htake, ← htake2]
  exact baseTakeEq_45

end B5Q
''')

with open(os.path.join(OUTDIR, 'B5QS2Datum8s2BaseCC.lean'), 'w', encoding='utf-8', newline='\n') as f:
    f.write('\n'.join(chain))

for fn in ('B5QS2Datum8s2BaseCR1.lean', 'B5QS2Datum8s2BaseCR2.lean', 'B5QS2Datum8s2BaseCC.lean'):
    p = os.path.join(OUTDIR, fn)
    raw = open(p, 'rb').read()
    print(fn, os.path.getsize(p), 'BOM:', raw[:3] == b'\xef\xbb\xbf')
