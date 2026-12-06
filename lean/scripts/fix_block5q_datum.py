import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. the 6s2 datum def (the sibling form of ProdDodgeFree6s3/8s2/8s3),
#    inserted before hF1_of_datum6s2
anchor = "theorem hF1_of_datum6s2"
assert anchor in t
t = t.replace(anchor, """def ProdDodgeFree6s2 : Prop :=
  ProdDodgeFree cert6s2 2 p6 censusClass6 restClass6s2

""" + anchor, 1)

# 2. hF1_of_datum6s2: the datum as a named hypothesis
old = """theorem hF1_of_datum6s2
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 1 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 2 2 6 p6 censusClass6 restClass6s2
    c0gate6 c0gate6_false (by decide) (by simp) p6_len cert6s2_len p6_off
    prodDodgeFree6s2_eval hlift2) 1 (by omega)"""
new = """theorem hF1_of_datum6s2
    (hprod2 : ProdDodgeFree6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 1 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 2 2 6 p6 censusClass6 restClass6s2
    c0gate6 c0gate6_false (by decide) (by simp) cert6s2_len cert6s2_len p6_off
    hprod2 hlift2) 1 (by omega)"""
assert old in t, "hF1 miss"
t = t.replace(old, new, 1)

# 3. misclassAtPF_supplied_win6s2: hypothesis-form like its siblings
old = """theorem misclassAtPF_supplied_win6s2
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 2 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 2 2 6 p6 censusClass6 restClass6s2
    c0gate6 c0gate6_false (by decide) (by simp) p6_len cert6s2_len p6_off
    prodDodgeFree6s2_eval hlift2) 2 (Nat.le_refl 2)"""
new = """theorem misclassAtPF_supplied_win6s2
    (hprod2 : ProdDodgeFree6s2)
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    MisclassAtPF cert6s2 2 2 6 p6 :=
  (misclassPF_of_padded_datum cert6s2 2 2 6 p6 censusClass6 restClass6s2
    c0gate6 c0gate6_false (by decide) (by simp) cert6s2_len cert6s2_len p6_off
    hprod2 hlift2) 2 (Nat.le_refl 2)"""
assert old in t, "supplied6s2 miss"
t = t.replace(old, new, 1)

# 4. routeB_win6_s2: thread the datum hypothesis
old = """theorem routeB_win6_s2 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    B5F.CertInvAC0 2 2 6 (cert6s2 ++ [p6]) :=
      routeB_window_step cert6s2 1 2 6 cover6s2 p6 hcert1 cover6s2_ok.1 cover6s2_ok.2
        \u27e8p6_off, p6_len, cert6s2_len, hF1_of_datum6s2 hlift1 hlift2\u27e9"""
new = """theorem routeB_win6_s2 (hcert1 : B5F.CertInvAC0 1 2 6 cert6s2)
    (hprod2 : ProdDodgeFree6s2)
    (hlift1 : WindowLift cert6s2 1 2 6 censusClass6 (gatesAsRests censusClass6))
    (hlift2 : WindowLift cert6s2 2 2 6 censusClass6 restClass6s2) :
    B5F.CertInvAC0 2 2 6 (cert6s2 ++ [p6]) :=
      routeB_window_step cert6s2 1 2 6 cover6s2 p6 hcert1 cover6s2_ok.1 cover6s2_ok.2
        \u27e8p6_off, p6_len, cert6s2_len, hF1_of_datum6s2 hprod2 hlift1 hlift2\u27e9"""
assert old in t, "routeB6s2 miss"
t = t.replace(old, new, 1)

# 5. line 374: hdatum.2.2.2.1 -> hdatum.2.2.2 (the extra .1 dipped into the
#    MisclassAtPF forall - MisclassAtPF IS the datum's tail component)
old = "(B5J.errs_not_in_cert hcorrect hperr) hdatum.2.1 hdatum.2.2.2.1"
new = "(B5J.errs_not_in_cert hcorrect hperr) hdatum.2.1 hdatum.2.2.2"
assert old in t, "374 miss"
t = t.replace(old, new, 1)

# 6. F6s2_all_bne: the all_congr argument binds the Bool explicitly
old = "  rw [List.all_congr (fun _ _ => bne_false_iff)]"
new = "  rw [List.all_congr (fun pr _ => bne_false_iff (evalRich (pairCirc pr.1 pr.2) p6))]"
assert old in t, "400 miss"
t = t.replace(old, new, 1)

# 7. the orphaned docstring at 408-413 -> line comments (a doc-comment cannot
#    precede another doc-comment)
i = t.find("/-- **THE MISCLASSIFICATION BRIDGE AT n = 6 s = 2**")
if i < 0:
    i = t.find("NOT claimed \u2014 out of window, exactly as the bank states. -/")
    assert i >= 0, "413 docstring miss"
    j = t.rfind("/--", 0, i)
    doc = t[j:j + (t.find("-/", i) + 2 - j)]
    lc = "\n".join("--" + ln[3:] if ln.startswith("/-- ") else ("--" + ln[3:] if ln.startswith("-- ") or ln.startswith("-/") else "-- " + ln) for ln in doc.split("\n"))
    lc = lc.replace("-- -/", "").rstrip()
    t = t.replace(doc, lc, 1)
    print("docstring converted to line comments")

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("the 6s2 datum made hypothesis-form + the slot fixes applied")
