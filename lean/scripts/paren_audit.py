import re, os, sys
sys.stdout.reconfigure(encoding="utf-8")

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
files = ["B5QDataDefs.lean", "B5QFixRestSig.lean", "B5QFixF6s2Err.lean",
         "B5QFixF6s2Snd.lean", "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean",
         "B5QFixF6s3Val.lean", "B5QFix.lean"]

for fn in files:
    path = os.path.join(outdir, fn)
    if not os.path.exists(path):
        print(fn, ": MISSING"); continue
    lines = open(path, encoding="utf-8").read().split("\n")
    # the declaration spans: from 'theorem/def NAME' to the ':= by' or ':= <term>' end
    i = 0
    issues = []
    while i < len(lines):
        m = re.match(r"^(theorem|def|example) (\w+)", lines[i])
        if m:
            name = m.group(2)
            j = i
            # find the statement end: the line containing ':= by' or ':= ' term end
            end = None
            k = i
            while k < len(lines):
                if re.search(r":= by\b", lines[k]) or re.search(r":=\s*$", lines[k]):
                    end = k; break
                k += 1
            if end is None:
                end = min(i + 12, len(lines) - 1)
            stmt = "\n".join(lines[i:end + 1])
            opens = stmt.count("("); closes = stmt.count(")")
            if closes > opens:
                issues.append((i + 1, name, opens, closes, lines[end][-60:]))
            i = end + 1
        else:
            i += 1
    if issues:
        print(f"== {fn}: {len(issues)} paren-mismatched declarations ==")
        for (ln, nm, o, c, tail) in issues:
            print(f"   line {ln}: {nm} opens={o} closes={c} tail={tail!r}")
    else:
        print(f"== {fn}: clean ==")
