import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()
t = t.replace("import LeanReceipts.B5QFixF6s3Err\n", "import LeanReceipts.B5QFixF6s3ErrLF\n")
t = t.replace("import LeanReceipts.B5QFixF6s3Snd\n", "import LeanReceipts.B5QFixF6s3SndLF\n")
open(p, "w", encoding="utf-8").write(t)
for l in open(p, encoding="utf-8").read().split("\n"):
    if l.startswith("import"):
        print(l)
