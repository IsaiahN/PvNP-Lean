p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5qData_fixed.lean"
t = open(p, encoding="utf-8").read()

# the two extract statements' trailing runs: remove one close each
for name in ["headSigOk6_extract", "restSigOk6s2_extract"]:
    i0 = t.index("theorem " + name)
    j0 = t.index(":= by", i0)
    seg = t[i0:j0]
    fixed = seg.replace("p6)))))", "p6))))", 1)  # drop one close
    assert fixed != seg, name + " pattern missing"
    t = t[:i0] + fixed + t[j0:]
    print(name, "paren-fixed")

open(p, "w", encoding="utf-8").write(t)
print("done")
