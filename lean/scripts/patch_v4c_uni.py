import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_v4c.py"
t = open(p, encoding="utf-8").read()

# 1. ALL families drop-form
for tag in ["v4rs", "v4e2", "v4s2", "v4e3", "v4s3"]:
    old = f'"{tag}", False)],'
    if old in t:
        t = t.replace(old, f'"{tag}", True)],')
# (the ones already True stay True)

# 2. the shared instance module: the per-file INST becomes empty and the
#    header imports B5QInsts
t = t.replace('''INST = ("-- the Inhabited instances (the getD fallback element)\\n"
        "instance : Inhabited MidRich := \\u27e8[], [false], by simp, by simp\\u27e9\\n"
        "instance : Inhabited Ac0Rich := \\u27e8Ac0Rich.mk []\\u27e9\\n\\n")''',
'''INST = ""  # the instances live in B5QInsts (ONE copy in the whole closure)''')

t = t.replace('''HDR = ("import LeanReceipts.B5QDataDefsAll\\n"
       "import LeanReceipts.ProbeMach\\n\\n")''',
'''HDR = ("import LeanReceipts.B5QDataDefsAll\\n"
       "import LeanReceipts.ProbeMach\\n"
       "import LeanReceipts.B5QInsts\\n\\n")''')

open(p, "w", encoding="utf-8").write(t)
print("dropform all:", t.count('True)],'), "specs")
print("INST emptied:", 'INST = ""' in t)
print("B5QInsts import:", t.count("import LeanReceipts.B5QInsts"))
