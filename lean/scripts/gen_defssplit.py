import re, os

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QDataDefs.lean"
outdir = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts"
lines = open(src, encoding="utf-8").read().split("\n")

# ---------- split into declaration blocks (the same parser as the family split) ----------
blocks = []
cur_pending = []
i = 0
while i < len(lines):
    ln = lines[i]
    if re.match(r"^/-", ln):
        cur_pending = [ln]; i += 1
        while i < len(lines) and not re.search(r"-/\s*$", lines[i]):
            cur_pending.append(lines[i]); i += 1
        if i < len(lines): cur_pending.append(lines[i]); i += 1
        continue
    m = re.match(r"^(theorem|def|example) (\w+)", ln)
    if m:
        blk = cur_pending + [ln]; cur_pending = []
        i += 1
        while i < len(lines):
            nxt = lines[i]
            if nxt.strip() == "":
                k = i
                while k < len(lines) and lines[k].strip() == "": k += 1
                if k >= len(lines) or re.match(r"^(theorem|def|example|/-|end |import )", lines[k]):
                    break
                blk.append(nxt); i += 1; continue
            if re.match(r"^(theorem|def|example) \w", nxt) or re.match(r"^/-", nxt) or re.match(r"^end ", nxt):
                break
            blk.append(nxt); i += 1
        while blk and blk[-1].strip() == "": blk.pop()
        blocks.append((m.group(2), blk))
        continue
    if ln.strip():
        cur_pending.append(ln)
    i += 1

print("blocks:", len(blocks))

# ---------- the section files: ~15 blocks each (bounded arenas) ----------
CHUNK = 15
sections = []
for i in range(0, len(blocks), CHUNK):
    sections.append(blocks[i:i + CHUNK])
print("sections:", len(sections))

names = []
for si, sec in enumerate(sections):
    fname = f"B5QDefsPart{si}.lean"
    path = os.path.join(outdir, fname)
    with open(path, "w", encoding="utf-8") as f:
        f.write("import LeanReceipts.Statement\nimport LeanReceipts.BridgeAc0\n"
               "import LeanReceipts.BridgeAc0R\nimport LeanReceipts.Block5c\n"
               "import LeanReceipts.Block5f\nimport LeanReceipts.Block5j\n"
               "import LeanReceipts.Block5l\nimport LeanReceipts.Block5qBase\n"
               "import LeanReceipts.ProbeMach\n")
        for prev_name in names:
            f.write(f"import LeanReceipts.{prev_name[:-5]}\n")
        f.write("\nnamespace B5Q\n\nopen B5F B5J B5L Step\n\n")
        f.write("set_option maxHeartbeats 100000000\nset_option maxRecDepth 100000\n\n")
        for name, blk in sec:
            f.write("\n".join(blk) + "\n\n")
        f.write("\nend B5Q\n")
    names.append(fname)
    print(fname, "written:", len(sec), "blocks,", sum(len(b) for _, b in sec), "lines")

# ---------- the umbrella: re-export everything ----------
with open(os.path.join(outdir, "B5QDataDefsAll.lean"), "w", encoding="utf-8") as f:
    f.write("/-- B5QDataDefsAll: the section re-exports (the arena-bounded split). -/\n")
    for n in names:
        f.write(f"import LeanReceipts.{n[:-5]}\n")
    f.write("\nnamespace B5Q\n\nend B5Q\n")
print("B5QDataDefsAll written (the umbrella)")
