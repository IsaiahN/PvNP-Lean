import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\split_port3.py"
t = open(p, encoding="utf-8").read()

# 1. E_IMP: all imports first, then the namespace block
old = 'E_IMP = A_IMP + "\\nimport LeanReceipts.B5QS2PortA\\n\\n"'
new = ('E_IMP = ("import LeanReceipts.Block5qBase\\nimport LeanReceipts.B5QDataDefsAll\\n"\n'
       '        "import LeanReceipts.ProbeMach\\nimport LeanReceipts.B5QS2PortA\\n\\n"\n'
       '        "namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n"\n'
       '        "set_option maxHeartbeats 100000000\\nset_option maxRecDepth 100000\\n\\n")')
assert old in t, "E_IMP miss"
t = t.replace(old, new, 1)

# 2. the strip rule: the def-block ends at the next decl/comment/blank
old2 = '''    if skip:
        if s == "":
            skip = False
        continue'''
new2 = '''    if skip:
        if s == "" or s.startswith("theorem") or s.startswith("--") or s.startswith("def "):
            skip = False
        else:
            continue'''
assert old2 in t, "strip rule miss"
t = t.replace(old2, new2, 1)

open(p, "w", encoding="utf-8").write(t)
print("split_port3 fixed")
