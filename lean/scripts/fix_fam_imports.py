import os
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
for fn in ["B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean", "B5QFixF6s3Err.lean",
           "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean", "B5QFix.lean"]:
    path = os.path.join(outdir, fn)
    t = open(path, encoding="utf-8").read()
    # fix the imports
    t = t.replace("import LeanReceipts.Block5qDataDefs\n", "import LeanReceipts.B5QDataDefsAll\n")
    # strip any BOM
    raw = open(path, "rb").read()
    if raw[:3] == b'\xef\xbb\xbf':
        open(path, "wb").write(raw[3:])
        print(fn, ": BOM stripped")
    open(path, "w", encoding="utf-8").write(t)
    print(fn, ": imports fixed")
