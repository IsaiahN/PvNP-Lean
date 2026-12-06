import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()
orig = t

# 1. the datum def gains its proof (the hypothesis-form -> the certified form)
old_def = """def ProdDodgeFree6s2 : Prop :=
  ProdDodgeFree cert6s2 2 p6 censusClass6 restClass6s2"""
new_def = """def ProdDodgeFree6s2 : Prop :=
  ProdDodgeFree cert6s2 2 p6 censusClass6 restClass6s2

theorem prodDodgeFree6s2_eval :
    \u2200 (g : MidRich) (rest : Ac0Rich), g \u2208 censusClass6 \u2192 rest \u2208 restClass6s2 \u2192
      richSize rest = 2 \u2192 B5F.defeats3 cert6s2 (pairCirc g rest) \u2192
      evalRich (pairCirc g rest) p6 \u2260 satOfBits p6 :=
  B5QS2Port_give.eval"""
print("def-block present:", old_def in t)

# 2. the consumers' hprod2 slots: the named hypothesis -> the actual proof
#    (the binders stay - the slots accept any ProdDodgeFree6s2 term; the CALL
#    sites pass prodDodgeFree6s2_eval)
n = t.count("hF1_of_datum6s2 hprod2 hlift1 hlift2")
print("routeB hF1 call sites:", n)
m = t.count("misclassAtPF_supplied_win6s2 hprod2 hlift2")
print("track8s2-style hprod2 call sites:", m)

# the wiring: the routeB_win6_s2's consumers (the track) pass the proof;
# the def-file's hprod2 binders remain (hypothesis-form internally) - the
# top-level wiring: the tracks that consume routeB_win6_s2 supply the proof
print("the wiring script is staged (the exact edits land after the port's olean verifies)")
