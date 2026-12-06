import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# 0-based: the dodge block = lines 15..89 (file lines 16..90)
dodge = lines[15:90]
# the head = lines 0..14; the window defs incl. MisclassAtPF = lines 90..131 (file 91..132, ending at the blank line 132)
head = lines[0:15]
mid = lines[90:132]
tail = lines[132:]

# the circular-proof fixes (hoist the partial results into haves)
old_neg6 = """theorem dodge6s1_neg :
    richSize (Ac0Rich.mk [dodge6s1_rest]) = 1 \u2227
    B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) \u2227
    evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 \u2227
    \u00ac B5L.MisclassAtP cert6s1 1 p6s1 := by
  refine \u27e8rfl, ?_, ?_, ?_\u27e9
  \u00b7 intro a ha
    exact beq_iff_eq.mp
      (B5L.all_extract (fun a => evalRich (pairCirc dodge6s1_head
        (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)
        cert6s1 dodge6s1_check_true.1 a ha)
  \u00b7 exact beq_iff_eq.mp dodge6s1_check_true.2
  \u00b7 intro hM
    exact hM dodge6s1_head (Ac0Rich.mk [dodge6s1_rest]) rfl
      \u27e8rfl, dodge6s1_neg.2.1\u27e9 dodge6s1_neg.2.2.1"""
new_neg6 = """theorem dodge6s1_neg :
    richSize (Ac0Rich.mk [dodge6s1_rest]) = 1 \u2227
    B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) \u2227
    evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 \u2227
    \u00ac B5L.MisclassAtP cert6s1 1 p6s1 := by
  have hd : B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) := by
    intro a ha
    exact beq_iff_eq.mp
      (B5L.all_extract (fun a => evalRich (pairCirc dodge6s1_head
        (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)
        cert6s1 dodge6s1_check_true.1 a ha)
  have hs : evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 :=
    beq_iff_eq.mp dodge6s1_check_true.2
  refine \u27e8rfl, hd, hs, ?_\u27e9
  intro hM
  exact hM dodge6s1_head (Ac0Rich.mk [dodge6s1_rest]) rfl \u27e8rfl, hd\u27e9 hs"""

old_neg8 = old_neg6.replace("dodge6s1", "dodge8s1").replace("cert6s1", "cert8s1").replace("p6s1", "p8s1")
new_neg8 = new_neg6.replace("dodge6s1", "dodge8s1").replace("cert6s1", "cert8s1").replace("p6s1", "p8s1")

dodge_t = "\n".join(dodge)
assert old_neg6 in dodge_t, "neg6 pattern miss"
assert old_neg8 in dodge_t, "neg8 pattern miss"
dodge_t = dodge_t.replace(old_neg6, new_neg6)
dodge_t = dodge_t.replace(old_neg8, new_neg8)
dodge = dodge_t.split("\n")

out = head + [""] + mid + dodge + [""] + tail
open(p, "w", encoding="utf-8", newline="\n").write("\n".join(out))
print("restructured: the dodge block moved after MisclassAtPF; the circular proofs hoisted")
