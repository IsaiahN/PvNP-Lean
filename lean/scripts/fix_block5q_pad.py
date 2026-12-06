import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. dodge8s1_wid: the width literal 6 -> 8 (the misclassPF application needs n = 8)
old_w = """theorem dodge8s1_wid :
    richWidth 6 (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) := by"""
new_w = """theorem dodge8s1_wid :
    richWidth 8 (pairCirc dodge8s1_head (Ac0Rich.mk [dodge8s1_rest])) := by"""
assert old_w in t, "wid8 miss"
t = t.replace(old_w, new_w, 1)

# 2. the replicate branches: rw [he] -> subst he (the destructuring shape was misread)
old_s = """  \u00b7 rcases List.mem_replicate.mp hgg with \u27e8he, _\u27e9
    rw [he]
    exact hc0w"""
new_s = """  \u00b7 rcases List.mem_replicate.mp hgg with \u27e8he, _\u27e9
    subst he
    exact hc0w"""
assert old_s in t, "suppPad branch miss"
t = t.replace(old_s, new_s, 1)

old_wd = """  \u00b7 rcases List.mem_replicate.mp hgg with \u27e8he, _\u27e9
    rw [he] at hi
    exact hc0width i hi"""
new_wd = """  \u00b7 rcases List.mem_replicate.mp hgg with \u27e8he, _\u27e9
    subst he
    exact hc0width i hi"""
assert old_wd in t, "widthPad branch miss"
t = t.replace(old_wd, new_wd, 1)

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("patched: wid8 literal, the replicate branches subst")
