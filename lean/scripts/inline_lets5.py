import os

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

# the inline-lets fix for all 5 remaining family files
# the pattern: `let e := EXPR; ` -> remove the let, substitute e with EXPR
families = ["B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean",
            "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean"]

for fn in families:
    path = os.path.join(outdir, fn)
    t = open(path, encoding="utf-8").read()
    fixed = t
    # the F6s2 lets: `let e := F6s2idx.getD j (0, 0);`
    fixed = fixed.replace("let e := F6s2idx.getD j (0, 0); ", "")
    # the F6s3 lets: `let e := F6s3idx.getD j (0, 0, 0, 0);`
    fixed = fixed.replace("let e := F6s3idx.getD j (0, 0, 0, 0); ", "")
    # substitute the `e` references in the bodies
    # F6s2: `e.1` -> `F6s2idx.getD j (0, 0).1`, `e.2` -> `F6s2idx.getD j (0, 0).2`
    # but actually the body already has the direct forms after the e-substitution
    # in the emit templates - the issue is the `let` keyword itself
    # F6s2_err body: evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2))) p6
    # after removing the let, e.1 -> F6s2idx.getD j (0, 0) |>.1
    # actually the simplest fix: keep the let but use `show` to match types
    # OR: use the getD directly in the body
    fixed = fixed.replace(
        "evalRich (pairCirc (atG censusClass6 e.1) (restOf6s2 (atP restIdx6s2 e.2)))",
        "evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2)))")
    fixed = fixed.replace(
        "evalRich (pairCirc (Fhead6s3 e) (Frest6s3 e))",
        "evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0))))")
    fixed = fixed.replace(
        "e.1 < censusClass6.length && e.2.1 < censusClass6.length && "
        "e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length",
        "(F6s3idx.getD j (0, 0, 0, 0)).1 < censusClass6.length && "
        "(F6s3idx.getD j (0, 0, 0, 0)).2.1 < censusClass6.length && "
        "(F6s3idx.getD j (0, 0, 0, 0)).2.2.1 < censusClass6.length && "
        "(F6s3idx.getD j (0, 0, 0, 0)).2.2.2 < censusClass6.length")
    if fixed != t:
        open(path, "w", encoding="utf-8").write(fixed)
        print(fn, ": lets inlined (the getD substitutions)")
    else:
        print(fn, ": no changes")

print("\nALL 6 FAMILY FILES READY - compiling...")
