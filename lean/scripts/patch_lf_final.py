import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_lit_chains.py"
t = open(p, encoding="utf-8").read()
old = 'f.write(f"theorem {final_name}lf : {def_name} = true := {tag}lf_0\\n\\n")'
new = 'f.write(f"theorem {final_name} : {def_name} = true := {tag}lf_0\\n\\n")'
assert old in t, "pattern miss"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("LF final carries the canonical name")

# re-point the umbrella to the LF finals
p2 = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QFix.lean"
t2 = open(p2, encoding="utf-8").read()
t2 = t2.replace("import LeanReceipts.B5QFixF6s3Err\n", "import LeanReceipts.B5QFixF6s3ErrLF\n")
t2 = t2.replace("import LeanReceipts.B5QFixF6s3Snd\n", "import LeanReceipts.B5QFixF6s3SndLF\n")
open(p2, "w", encoding="utf-8").write(t2)
print("umbrella re-pointed to the LF finals")
