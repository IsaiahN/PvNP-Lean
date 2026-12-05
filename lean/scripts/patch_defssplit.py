p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_defssplit.py"
t = open(p, encoding="utf-8").read()

# 1. the part headers: the full ladder import set
old1 = '        f.write("import LeanReceipts.Block5qBase\\nimport LeanReceipts.ProbeMach\\n")'
new1 = ('        f.write("import LeanReceipts.Statement\\nimport LeanReceipts.BridgeAc0\\n"\n'
        '               "import LeanReceipts.BridgeAc0R\\nimport LeanReceipts.Block5c\\n"\n'
        '               "import LeanReceipts.Block5f\\nimport LeanReceipts.Block5j\\n"\n'
        '               "import LeanReceipts.Block5l\\nimport LeanReceipts.Block5qBase\\n"\n'
        '               "import LeanReceipts.ProbeMach\\n")')
assert old1 in t, "site1 missing"
t = t.replace(old1, new1)

# 2. the prev-part imports: strip the .lean suffix
old2 = '            f.write(f"import LeanReceipts.{prev_name}\\n")'
new2 = '            f.write(f"import LeanReceipts.{prev_name[:-5]}\\n")'
assert old2 in t, "site2 missing"
t = t.replace(old2, new2)

# 3. the umbrella: strip the .lean suffix too
old3 = '        f.write(f"import LeanReceipts.{n}\\n")'
new3 = '        f.write(f"import LeanReceipts.{n[:-5]}\\n")'
assert old3 in t, "site3 missing"
t = t.replace(old3, new3)

open(p, "w", encoding="utf-8").write(t)
print("gen_defssplit fixed (the ladder imports + the suffix strips)")
