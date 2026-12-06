import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. remove the duplicate WinComplete def (ProbeMach supplies it)
wc = """def WinComplete (cert : List (List Bool)) (s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (pairs : List (MidRich \u00d7 Ac0Rich)) : Prop :=
  \u2200 (g : MidRich) (rest : Ac0Rich), g \u2208 heads \u2192 rest \u2208 restClass \u2192 richSize rest = s \u2192
    B5F.defPairF3 cert s g rest \u2192 (g, rest) \u2208 pairs
"""
assert wc in t, "WinComplete block miss"
t = t.replace(wc, "-- WinComplete is supplied by ProbeMach (extracted there).\n", 1)

# 2. the dodge6s1_neg: the check_true projections -> the and_eq_true split
old6 = """  have hd : B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) := by
    intro a ha
    exact beq_iff_eq.mp
      (B5L.all_extract (fun a => evalRich (pairCirc dodge6s1_head
        (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)
        cert6s1 dodge6s1_check_true.1 a ha)
  have hs : evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 :=
    beq_iff_eq.mp dodge6s1_check_true.2"""
new6 = """  have hsplit : (cert6s1.all (fun a => evalRich (pairCirc dodge6s1_head
      (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)) = true \u2227
    (evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 == satOfBits p6s1) = true :=
    Bool.and_eq_true.mp dodge6s1_check_true
  have hd : B5F.defeats3 cert6s1 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) := by
    intro a ha
    exact beq_iff_eq.mp
      (B5L.all_extract (fun a => evalRich (pairCirc dodge6s1_head
        (Ac0Rich.mk [dodge6s1_rest])) a == satOfBits a)
        cert6s1 hsplit.1 a ha)
  have hs : evalRich (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) p6s1 = satOfBits p6s1 :=
    beq_iff_eq.mp hsplit.2"""
assert old6 in t, "neg6 miss"
t = t.replace(old6, new6, 1)

# 3. the dodge8s1_neg mirror
old8 = old6.replace("dodge6s1", "dodge8s1").replace("cert6s1", "cert8s1").replace("p6s1", "p8s1")
new8 = new6.replace("dodge6s1", "dodge8s1").replace("cert6s1", "cert8s1").replace("p6s1", "p8s1")
assert old8 in t, "neg8 miss"
t = t.replace(old8, new8, 1)

# 4. the four (by simp) -> (by decide) in the neg_frag theorems
for frag in ["dodge6s1", "dodge8s1"]:
    cert = "cert6s1" if frag == "dodge6s1" else "cert8s1"
    pt = "p6s1" if frag == "dodge6s1" else "p8s1"
    old_f = f"""    (h {frag}_head (Ac0Rich.mk [{frag}_rest]) rfl (by simp) (by simp)
      \u27e8rfl, {frag}_neg.2.1\u27e9)"""
    new_f = f"""    (h {frag}_head (Ac0Rich.mk [{frag}_rest]) rfl (by decide) (by decide)
      \u27e8rfl, {frag}_neg.2.1\u27e9)"""
    assert old_f in t, f"frag miss {frag}"
    t = t.replace(old_f, new_f, 1)

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("patched: the dup WinComplete removed, the and_eq_true splits, the decide args")
