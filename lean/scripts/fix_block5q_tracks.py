import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. the track witnesses: TrackInvAC0 s := EXISTS w n cert, CertInvAC0 s w n cert
#    - the first component is the WIDTH (2 for all these windows), not the rung
n1 = t.count("\u27e82, 6, cert6s2 ++ [p6]")
n2 = t.count("\u27e83, 6, cert6s2 ++ [p6]")
n3 = t.count("\u27e83, 8, cert8s2 ++ [p8]")
n4 = t.count("\u27e83, 8, cert8s3 ++ [p8]")
n5 = t.count("\u27e84, 8, cert8s3 ++ [p8]")
print("witness forms before:", n1, n2, n3, n4, n5)
t = t.replace("\u27e83, 6, cert6s2 ++ [p6]", "\u27e82, 6, cert6s2 ++ [p6]")
t = t.replace("\u27e83, 8, cert8s2 ++ [p8]", "\u27e82, 8, cert8s2 ++ [p8]")
t = t.replace("\u27e83, 8, cert8s3 ++ [p8]", "\u27e82, 8, cert8s3 ++ [p8]")
t = t.replace("\u27e84, 8, cert8s3 ++ [p8]", "\u27e22, 8, cert8s3 ++ [p8]")

# 2. the 8s2/8s3 coverage bridges (the actual .left form)
old8 = "hcert2 cover8s2_ok.left cover8s2_ok.right"
new8 = "hcert2 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover8s2_ok.left a ha)) cover8s2_ok.right"
n8 = t.count(old8)
t = t.replace(old8, new8)
print("8s2 coverage bridges:", n8)
old83 = "hcert3 cover8s3_ok.left cover8s3_ok.right"
new83 = "hcert3 (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp cover8s3_ok.left a ha)) cover8s3_ok.right"
n83 = t.count(old83)
t = t.replace(old83, new83)
print("8s3 coverage bridges:", n83)

# 3. delete the dead tail audit block (the audit lives in ProbeAxioms.lean;
#    its docstring cannot precede #print, and one target theorem is not in
#    this module)
i = t.find("/-- THE AXIOM AUDIT")
if i >= 0:
    j = t.find("end B5Q", i)
    assert j >= 0
    t = t[:i] + t[j:]
    print("the tail audit block deleted")

open(p, "w", encoding="utf-8", newline="\n").write(t)
