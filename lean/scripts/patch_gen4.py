p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_split.py"
t = open(p, encoding="utf-8").read()

old = '''with open(os.path.join(outdir, "B5QDataDefs.lean"), "w", encoding="utf-8") as f:
    f.write("/-- B5QDataDefs: the data definitions + the light theorems (the heavy\\n"
            "by-decides live in the family files; the consumers in B5QFix). -/\\n")
    f.write("import LeanReceipts.Block5qBase\\nimport LeanReceipts.ProbeMach\\n\\n"
            "namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")'''
new = '''with open(os.path.join(outdir, "B5QDataDefs.lean"), "w", encoding="utf-8") as f:
    f.write("import LeanReceipts.Block5qBase\\nimport LeanReceipts.ProbeMach\\n\\n"
            "/-- B5QDataDefs: the data definitions + the light theorems (the heavy\\n"
            "by-decides live in the family files; the consumers in B5QFix). -/\\n"
            "namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")'''

assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (the imports first, the docstring after)")
