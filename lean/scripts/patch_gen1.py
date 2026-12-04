p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()

# normalize every block tuple to 4 fields (kind, name, blk, flag)
t = t.replace('blocks.append((kind, name, blk))', 'blocks.append((kind, name, blk, 0))')
t = t.replace('blocks.append(("tail", "", cur))', 'blocks.append(("tail", "", cur, 0))')
t = t.replace('for kind, name, blk in blocks[:8]:', 'for kind, name, blk, _f in blocks[:8]:')
t = t.replace('for kind, name, blk in blocks:', 'for kind, name, blk, _f in blocks:')
t = t.replace('for kind, name, blk in defs_blocks:', 'for kind, name, blk, _f in defs_blocks:')
t = t.replace('for kind, name, blk in umbrella_blocks:', 'for kind, name, blk, _f in umbrella_blocks:')

open(p, "w", encoding="utf-8").write(t)
print("generator fixed (the tuple arity)")
