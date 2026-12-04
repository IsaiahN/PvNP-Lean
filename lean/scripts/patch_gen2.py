p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()

t = t.replace('''    if block_refs_heavy(blk) and kind == "theorem":
        umbrella_blocks.append(blk); continue
    defs_blocks.append(blk)''', '''    if block_refs_heavy(blk) and kind == "theorem":
        umbrella_blocks.append((kind, name, blk, 0)); continue
    defs_blocks.append((kind, name, blk, 0))''')

open(p, "w", encoding="utf-8").write(t)
print("append-tuples fixed")
