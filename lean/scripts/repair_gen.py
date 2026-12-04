import os, re
sys_ok = True
try:
    import sys
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"

# ---------- 1. THE PAREN REPAIR (the trailing-run close removal) ----------
def repair_file(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    fixed = 0
    i = 0
    while i < len(lines):
        m = re.match(r"^(theorem|def|example) (\w+)", lines[i])
        if m:
            name = m.group(2)
            # find the statement end (the ':= by' line or the ':= <term>' line)
            end = None; k = i
            while k < len(lines):
                if re.search(r":= by\b", lines[k]) or (k > i and re.search(r":=\s*\S", lines[k])):
                    end = k; break
                k += 1
            if end is None: end = min(i + 12, len(lines) - 1)
            stmt = "\n".join(lines[i:end + 1])
            opens = stmt.count("("); closes = stmt.count(")")
            if closes == opens + 1 and lines[end].rstrip().endswith(":= by"):
                # remove ONE close from the trailing run on the end line
                tail = lines[end]
                mm = re.search(r"\)+\s*:= by$", tail.rstrip())
                if mm:
                    run = mm.group(0)
                    newrun = run[1:]  # drop one close from the run's head
                    lines[end] = tail.replace(run, newrun, 1)
                    fixed += 1
                    print(f"  {os.path.basename(path)}: {name} paren-fixed (line {end + 1})")
            i = end + 1
        else:
            i += 1
    open(path, "w", encoding="utf-8").write("\n".join(lines))
    return fixed

for fn in ["B5QDataDefs.lean", "B5QFix.lean", "B5QFixRestSig.lean",
           "B5QFixF6s2Err.lean", "B5QFixF6s2Snd.lean",
           "B5QFixF6s3Err.lean", "B5QFixF6s3Snd.lean", "B5QFixF6s3Val.lean"]:
    path = os.path.join(outdir, fn)
    if os.path.exists(path):
        n = repair_file(path)
        if n == 0: print(f"  {fn}: no paren fixes needed")

# ---------- 2. THE B5QDATADEFS HEADER (the set_options + the docstring placement) ----------
p = os.path.join(outdir, "B5QDataDefs.lean")
t = open(p, encoding="utf-8").read()
if "set_option maxHeartbeats" not in t:
    # the header: the imports (1-2), then the docstring (the misplaced), then the namespace
    t = t.replace(
        "import LeanReceipts.ProbeMach\n",
        "import LeanReceipts.ProbeMach\n\n"
        "set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n", 1)
    # move the module docstring AFTER the namespace/open lines: relocate it as a comment
    m = re.search(r"^(/-- B5QDataDefs:[\s\S]*?^-/)\n", t, flags=re.M)
    if m:
        doc = m.group(1)
        t = t.replace(doc + "\n", "")
        t = t.replace("open B5F B5J B5L Step\n",
                      "open B5F B5J B5L Step\n\n" + doc.replace("/--", "/-").replace("-/", "-/") + "\n", 1)
    open(p, "w", encoding="utf-8").write(t)
    print("  B5QDataDefs.lean: the header repaired (the set_options + the docstring)")
else:
    print("  B5QDataDefs.lean: the header already has the set_options")
