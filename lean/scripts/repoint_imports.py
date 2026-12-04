import os, re

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
files = ["B5QFixRestSig.lean", "B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean",
         "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean",
         "B5QFix.lean", "Block5q.lean"]
for fn in files:
    path = os.path.join(outdir, fn)
    if not os.path.exists(path):
        print(fn, ": MISSING"); continue
    t = open(path, encoding="utf-8").read()
    orig = t
    t = t.replace("import LeanReceipts.Block5qData\n", 
                  "import LeanReceipts.B5QDataDefsAll\n"
                  "import LeanReceipts.B5QFixRestSig\nimport LeanReceipts.B5QFixF6s2Err\n"
                  "import LeanReceipts.B5QFixF6s2Snd\nimport LeanReceipts.B5QFixF6s3Err\n"
                  "import LeanReceipts.B5QFixF6s3Snd\nimport LeanReceipts.B5QFixF6s3Val\n")
    t = t.replace("import LeanReceipts.Block5qDataDefs\n",
                  "import LeanReceipts.B5QDataDefsAll\n")
    if t != orig:
        open(path, "w", encoding="utf-8").write(t)
        print(fn, ": imports re-pointed")
    else:
        print(fn, ": no Block5qData import found (check)")
