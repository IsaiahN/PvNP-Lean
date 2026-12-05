import os

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
for fn in ["B5QFixRestSig.lean", "B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean",
           "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean",
           "B5QFix.lean"]:
    path = os.path.join(outdir, fn)
    lines = open(path, encoding="utf-8").read().split("\n")
    # find the first import line
    imp = next((i for i, l in enumerate(lines) if l.startswith("import")), None)
    if imp is None or imp == 0:
        print(fn, ": imports already first or missing"); continue
    # move any lines before the imports to AFTER the last import
    pre = lines[:imp]
    post = lines[imp:]
    # find the last import
    last_imp = max(i for i, l in enumerate(post) if l.startswith("import"))
    # the imports + everything after them, with the pre-lines as a comment after
    new = post[:last_imp + 1]
    comment_block = [""] + ["/- " + l.strip() for l in pre if l.strip()] + ["/-"] if any(l.strip() for l in pre) else []
    new += comment_block + post[last_imp + 1:]
    open(path, "w", encoding="utf-8").write("\n".join(new))
    print(fn, ": the imports moved to the top")
