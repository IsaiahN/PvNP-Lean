import os
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
for fn in ["B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean", "B5QFixRestSig.lean",
           "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean"]:
    path = os.path.join(outdir, fn)
    if not os.path.exists(path):
        print(fn, ": MISSING"); continue
    lines = open(path, encoding="utf-8").read().split("\n")
    clean = [ln for ln in lines if not (ln.strip().startswith("/- /--") or ln.strip() == "/-")]
    open(path, "w", encoding="utf-8").write("\n".join(clean))
    print(fn, ": cleaned (the corrupted comment openers removed)")
