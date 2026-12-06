import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. the coverage args: the beq_iff_eq bridge (4 sites)
old = "hcert1 (List.all_eq_true.mp cover6s2_ok.1) cover6s2_ok.2"
new = "hcert1 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover6s2_ok.left a ha)) cover6s2_ok.2"
n = t.count(old)
t = t.replace(old, new)
print("coverage bridges:", n)
old8 = "hcert2 (List.all_eq_true.mp cover8s2_ok.1) cover8s2_ok.2"
new8 = "hcert2 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover8s2_ok.left a ha)) cover8s2_ok.2"
n8 = t.count(old8)
t = t.replace(old8, new8)
print("coverage bridges 8s2:", n8)

# 2. trackInvAC0_win6_s2: thread hprod2
old = """theorem trackInvAC0_win6_s2 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) : TrackInvAC0 2 :=
  \u27e82, 6, cert6s2 ++ [p6], routeB_win6_s2 hcert1 hlift1 hlift2\u27e9"""
new = """theorem trackInvAC0_win6_s2 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hprod2 : ProdDodgeFree6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) : TrackInvAC0 2 :=
  \u27e82, 6, cert6s2 ++ [p6], routeB_win6_s2 hcert1 hprod2 hlift1 hlift2\u27e9"""
assert old in t, "track6s2 miss"
t = t.replace(old, new, 1)

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("patched")
